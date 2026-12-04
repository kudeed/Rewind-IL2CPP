using System.Buffers.Binary;
using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using FieldAttributes = Mono.Cecil.FieldAttributes;
using MethodAttributes = Mono.Cecil.MethodAttributes;
using TypeAttributes = Mono.Cecil.TypeAttributes;

int positives = 0, negatives = 0, runtime = 0;
void Check(bool condition, string message) { if (!condition) throw new InvalidOperationException(message); }
foreach (Il2CppTypeEnum scalar in new[] { Il2CppTypeEnum.I4, Il2CppTypeEnum.U4, Il2CppTypeEnum.I8, Il2CppTypeEnum.U8 })
{
    using var f = new Fixture(scalar);
    HMethod h = f.Recover();
    Check(h.Problems.Count == 0 && h.Locals.Count == 0 &&
        h.Blocks[0].Statements is [HReturn { Value: HSelect { WhenTrue: HField left, WhenFalse: HField right } }] &&
        ReferenceEquals(left.Field, f.Left) && ReferenceEquals(right.Field, f.Right),
        "real LoadSem and Compute.Select preserve original field identity and conditional order");
    Check(f.Model.ResolveUsageSlot(0x4000) is { Kind: UsageKind.TypeInfo } usage &&
        ReferenceEquals(usage.Type!.Definition, f.Owner), "original encoded metadata slot, no seeded metadata cache");
    Check(f.Emit(h) == null, "production BodyEmitter must emit the conditional field read");
    var il = f.Run.Body.Instructions;
    Check(il.Count(i => i.OpCode.Code is Code.Ldsfld) == 2 &&
        il.Count(i => i.OpCode.FlowControl == FlowControl.Cond_Branch) == 1 &&
        !il.Any(i => i.OpCode.Code is Code.Ldsflda or Code.Ldind_I4 or Code.Ldind_I8 or Code.Cpblk or Code.Box),
        "two exclusive IL arms, no pointer dereference or speculative HIR reads");
    Check(!il.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
        "no opaque native fallback");

    using var bytes = new MemoryStream(); f.Assembly.Write(bytes);
    Type host = System.Reflection.Assembly.Load(bytes.ToArray()).GetType("Fixture.Cache", true)!;
    MethodInfo run = host.GetMethod("Read")!;
    FieldInfo a = host.GetField("A", BindingFlags.Static | BindingFlags.NonPublic)!;
    FieldInfo b = host.GetField("B", BindingFlags.Static | BindingFlags.NonPublic)!;
    foreach (ulong bits in new[] { 0UL, 1UL, 0x80000000UL, 0xFFFFFFFFUL, 0x8000000000000000UL, ulong.MaxValue })
    {
        object Value(ulong value) => scalar switch
        {
            Il2CppTypeEnum.I4 => unchecked((int)value),
            Il2CppTypeEnum.U4 => unchecked((uint)value),
            Il2CppTypeEnum.I8 => unchecked((long)value),
            _ => value
        };
        object first = Value(bits), second = Value(~bits);
        a.SetValue(null, first); b.SetValue(null, second);
        Check(Equals(run.Invoke(null, [true]), first), "true reads exact first scalar");
        Check(Equals(run.Invoke(null, [false]), second), "false reads exact second scalar");
        runtime += 2;
        // The read must observe live static fields, not a captured scalar snapshot.
        a.SetValue(null, second); b.SetValue(null, first);
        Check(Equals(run.Invoke(null, [true]), second) && Equals(run.Invoke(null, [false]), first),
            "subsequent writes remain visible to each chosen load");
        runtime += 2;
    }
    positives++;
}

foreach (string mutation in new[]
{
    "x64", "wrong-registers", "dead-select", "select32", "condition32", "arm32", "select-aux",
    "dead-load", "load16", "load-aux", "load-other-block", "eh-scope", "duplicate-use",
    "zero-select-address", "zero-load-address", "materialized-select", "storage-other-block",
    "storage-after-select", "call-before-select", "read-before-select", "call-after-select", "store-after-select",
    "wrong-slot-kind", "unmapped-slot", "wrong-owner", "generic-owner", "interface-owner", "value-owner",
    "literal-field", "thread-static-field", "instance-field", "overlap", "different-field-type",
    "foreign-field-owner", "partial-field", "duplicate-field", "wrong-field-width", "pointer-field",
    "different-root", "same-offset", "dead-storage", "wrong-static-offset", "load-before-select"
})
{
    using var f = new Fixture(Il2CppTypeEnum.I4, mutation);
    Check(!f.Accepts(), mutation + ": malformed or unproved static address must fail closed");
    negatives++;
}
foreach (string mutation in new[] { "wrong-owner", "overlap", "different-field-type" })
{
    using var f = new Fixture(Il2CppTypeEnum.I4, mutation);
    HMethod h = f.Recover();
    Check(h.Problems.Count != 0, mutation + ": real LoadSem retains diagnostics after rejected proof");
}
Console.WriteLine($"SELECTED_STATIC_FIELD_PASS positive={positives} negative={negatives} runtime={runtime}");

sealed class Fixture : IDisposable
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal readonly Il2CppModel Model;
    internal readonly TypeDef Owner;
    internal readonly FieldDef Left, Right;
    internal readonly MethodDef Caller;
    internal readonly Node Choice, Read;
    internal readonly HMethod Hir;
    internal readonly HirBuilder Builder;
    internal readonly AssemblyDefinition Assembly;
    internal readonly MethodDefinition Run;
    private readonly BodyEmitter _emitter;

    internal Fixture(Il2CppTypeEnum kind, string? mutation = null)
    {
        var image = new FixtureImage();
        if (mutation == "x64") image.MakeX64();
        if (mutation == "wrong-slot-kind") image.Token(0xA0000001);
        var md = (MetadataFile)typeof(MetadataFile).GetConstructor(Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Private, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, MetaVersion.V31_1]);
        Model = new Il2CppModel(image, md, binary);
        string name = "SelectedStatic_" + Guid.NewGuid().ToString("N");
        var assembly = new AssemblyModel { Name = name };
        TypeSig scalar = Model.Sigs.Primitive(kind), boolean = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        int size = kind is Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 ? 8 : 4;
        Owner = new TypeDef { Index = 0, Name = "Cache", Namespace = "Fixture", Assembly = assembly, Flags = 1,
            Sizes = new RawTypeSizes(16, 16, (uint)(2 * size), 0) };
        Owner.Sig = Model.Sigs.TypeDef(Owner);
        var other = new TypeDef { Index = 1, Name = "Other", Namespace = "Fixture", Assembly = assembly, Flags = 1 };
        other.Sig = Model.Sigs.TypeDef(other);
        Left = new FieldDef { Index = 0, Name = "A", DeclaringType = Owner, Type = scalar, Offset = 0, Attrs = FieldDef.Static | 1 };
        Right = new FieldDef { Index = 1, Name = "B", DeclaringType = Owner, Type = scalar, Offset = size, Attrs = FieldDef.Static | 1 };
        Owner.Fields = [Left, Right];
        Caller = new MethodDef { Index = 0, Name = "Read", DeclaringType = Owner, Flags = MethodDef.Static | 6,
            ReturnType = scalar, Parameters = [new ParamDef { Position = 0, Name = "chooseFirst", Type = boolean }] };
        Owner.Methods = [Caller]; Model.Types = [Owner, other]; Model.Methods = [Caller]; Model.Fields = [Left, Right];
        // Populate the raw type table after the empty model has been constructed.
        // ResolveUsageSlot decodes image bytes and resolves this table normally.
        binary.Types.Add(new RawType { Type = Il2CppTypeEnum.Class, DefinitionIndex = 0 });
        binary.Types.Add(new RawType { Type = Il2CppTypeEnum.Class, DefinitionIndex = 1 });
        switch (mutation)
        {
            case "wrong-owner": Caller.DeclaringType = other; break;
            case "generic-owner": Owner.GenericParameters = [new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Owner }]; break;
            case "interface-owner": Owner.Flags |= TypeDef.Interface; break;
            case "value-owner": Owner.IsValueType = true; break;
            case "literal-field": Left.Attrs |= FieldDef.Literal; break;
            case "thread-static-field": Left.Offset = -1; break;
            case "instance-field": Left.Attrs = 1; break;
            case "overlap": Right.Offset = 0; break;
            case "different-field-type": Right.Type = Model.Sigs.Primitive(Il2CppTypeEnum.U4); break;
            case "foreign-field-owner": Left.DeclaringType = other; break;
            case "partial-field": Left.Offset = 1; break;
            case "duplicate-field": Owner.Fields = [Left, Left, Right]; break;
            case "wrong-field-width": Left.Type = Model.Sigs.Primitive(Il2CppTypeEnum.I8); break;
            case "pointer-field": Left.Type = Model.Sigs.Pointer(scalar); break;
        }

        var program = new ProgramAnalysis(Model, new RuntimeHelpers());
        var block = new Block();
        Node Add(Node n) { n.Id = block.Nodes.Count + 1; n.Block = block; block.Nodes.Add(n); return n; }
        var root = Add(new Node { Op = Op.SlotValue, Type = VT.I64, Imm = mutation == "unmapped-slot" ? 0x9000 : 0x4000, Addr = 0x2000 });
        var staticOffset = new Node { Op = Op.Const, Type = VT.I64,
            Imm = program.Klass.StaticFields + (mutation == "wrong-static-offset" ? 8 : 0) };
        var storageAddress = Add(new Node { Op = Op.Add, Type = VT.I64, In = [root, staticOffset], Addr = 0x2004 });
        var storage = Add(new Node { Op = Op.Load, Type = VT.I64, In = [storageAddress], Addr = 0x2008 });
        var flag = Add(new Node { Op = Op.Param, Type = mutation == "condition32" ? VT.I32 : VT.I1, Imm = 0, Addr = 0x200C });
        var offset = new Node { Op = Op.Const, Type = VT.I64, Imm = mutation == "same-offset" ? 0 : size };
        var second = Add(new Node { Op = Op.Add, Type = mutation == "arm32" ? VT.I32 : VT.I64,
            In = [storage, offset], Addr = 0x2010 });
        if (mutation == "different-root")
        {
            var root2 = Add(new Node { Op = Op.SlotValue, Type = VT.I64, Imm = 0x4008, Addr = 0x2011 });
            var address2 = Add(new Node { Op = Op.Add, Type = VT.I64, In = [root2, staticOffset], Addr = 0x2012 });
            var storage2 = Add(new Node { Op = Op.Load, Type = VT.I64, In = [address2], Addr = 0x2013 });
            second.In[0] = storage2;
        }
        Choice = Add(new Node { Op = Op.Select, Type = mutation == "select32" ? VT.I32 : VT.I64,
            In = [flag, storage, second], Addr = mutation == "zero-select-address" ? 0UL : 0x2014UL,
            Dead = mutation == "dead-select", Aux = mutation == "select-aux" ? new object() : null });
        Read = Add(new Node { Op = Op.Load, Type = mutation == "load16" ? VT.I16 : size == 4 ? VT.I32 : VT.I64,
            In = [Choice], Addr = mutation == "zero-load-address" ? 0UL : 0x2018UL,
            Dead = mutation == "dead-load", Aux = mutation == "load-aux" ? new object() : null });
        void Between(Node at, Op operation)
        {
            var node = new Node { Op = operation, Type = VT.None, Block = block, Addr = 0x2012 };
            block.Nodes.Insert(block.Nodes.IndexOf(at), node);
        }
        switch (mutation)
        {
            case "load-other-block": Read.Block = new Block(); break;
            case "eh-scope": block.Scope = 0; break;
            case "duplicate-use": Add(new Node { Op = Op.Load, Type = VT.I32, In = [Choice], Addr = 0x201C }); break;
            case "storage-other-block": storage.Block = new Block(); break;
            case "storage-after-select": block.Nodes.Remove(storage); block.Nodes.Insert(block.Nodes.IndexOf(Choice) + 1, storage); break;
            case "call-before-select": Between(Choice, Op.Call); break;
            case "read-before-select": Between(Choice, Op.Load); break;
            case "call-after-select": Between(Read, Op.Call); break;
            case "store-after-select": Between(Read, Op.Store); break;
            case "dead-storage": storage.Dead = true; break;
            case "load-before-select": block.Nodes.Remove(Read); block.Nodes.Insert(block.Nodes.IndexOf(Choice), Read); break;
        }
        var function = new Function { Regs = mutation == "wrong-registers" ? RegisterModel.Win64 : RegisterModel.Arm64, Blocks = [block] };
        Builder = new HirBuilder(program, new LiftedMethod { Method = Caller, Abi = program.Abi.For(Caller, [], []), Function = function });
        var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Private)!.GetValue(Builder)!;
        semantics.Add(flag, new SVal(new HArg(0) { Type = boolean }));
        if (mutation == "materialized-select")
            ((HashSet<Node>)typeof(HirBuilder).GetField("_materialize", Private)!.GetValue(Builder)!).Add(Choice);
        Hir = (HMethod)typeof(HirBuilder).GetField("_h", Private)!.GetValue(Builder)!;
        Hir.Blocks.Add(new HBlock());
        typeof(HirBuilder).GetField("_cur", Private)!.SetValue(Builder, Hir.Blocks[0]);

        Assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = Assembly.MainModule;
        var host = new TypeDefinition("Fixture", "Cache", TypeAttributes.Public, module.TypeSystem.Object); module.Types.Add(host);
        TypeReference emittedScalar = kind switch
        {
            Il2CppTypeEnum.I4 => module.TypeSystem.Int32, Il2CppTypeEnum.U4 => module.TypeSystem.UInt32,
            Il2CppTypeEnum.I8 => module.TypeSystem.Int64, _ => module.TypeSystem.UInt64
        };
        var a = new FieldDefinition("A", FieldAttributes.Private | FieldAttributes.Static, emittedScalar);
        var b = new FieldDefinition("B", FieldAttributes.Private | FieldAttributes.Static, emittedScalar);
        host.Fields.Add(a); host.Fields.Add(b);
        Run = new MethodDefinition("Read", MethodAttributes.Public | MethodAttributes.Static, emittedScalar);
        Run.Parameters.Add(new ParameterDefinition("chooseFirst", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Boolean));
        host.Methods.Add(Run);
        var emitter = new AssemblyEmitter(Model);
        void Map(string field, object value) => typeof(AssemblyEmitter).GetField(field, Private)!.SetValue(emitter, value);
        Map("_types", new Dictionary<TypeDef, TypeDefinition> { [Owner] = host });
        Map("_methods", new Dictionary<MethodDef, MethodDefinition> { [Caller] = Run });
        Map("_fields", new Dictionary<FieldDef, FieldDefinition> { [Left] = a, [Right] = b });
        _emitter = new BodyEmitter(emitter, Model);
    }
    internal bool Accepts() => typeof(HirBuilder).GetMethod("SelectedStaticFieldAddress", Private)!.Invoke(Builder, [Choice]) != null;
    internal HMethod Recover()
    {
        Sem semantic = (Sem)typeof(HirBuilder).GetMethod("LoadSem", Private)!.Invoke(Builder, [Read])!;
        if (semantic is not SVal value) throw new InvalidOperationException("native load did not produce a value");
        Hir.Blocks[0].Statements.Add(new HReturn(value.Expr) { Address = Read.Addr });
        return Hir;
    }
    internal string? Emit(HMethod h) => _emitter.Emit(Caller, h);
    public void Dispose() => Assembly.Dispose();
}

sealed class FixtureImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal FixtureImage()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = 0x4000; Memory = new byte[16];
        Token(0x20000001); BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan(8), 0x20000003);
    }
    internal void Token(uint token) => BinaryPrimitives.WriteUInt64LittleEndian(Memory, token);
    internal void MakeX64() => Arch = CpuArch.X64;
}
