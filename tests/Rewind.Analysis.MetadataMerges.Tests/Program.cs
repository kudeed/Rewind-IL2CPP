using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static void Check(bool value, string why) { assertions++; if (!value) throw new InvalidOperationException(why); }
    private static object Get(object target, string field) => target.GetType().GetField(field, All)!.GetValue(target)!;
    private static void Set(object target, string field, object value) => target.GetType().GetField(field, All)!.SetValue(target, value);
    private static object? Invoke(object target, string name, params object?[] values) =>
        target.GetType().GetMethods(All).Single(m => m.Name == name && m.GetParameters().Length == values.Length).Invoke(target, values);
    private static object Sem(string name, params object?[] args) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name)!, All & ~BindingFlags.Static, null, args, null)!;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Instruction(ulong address, uint word) => BitConverter.GetBytes(word).CopyTo(Memory, (int)(address - MemoryBase));
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner;
        public readonly MethodDef Method, Other;
        public readonly TypeSig Own;
        public readonly ProgramAnalysis Analysis;
        public readonly RgctxItem[] Items;
        public Fixture(int version = 3900)
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], version / 100, version]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, version]);
            Model = new Il2CppModel(Image, metadata, binary);
            string name = "MetadataMergeFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
            Owner = new TypeDef { Index = 0, Token = 0x02000001, Assembly = Assembly,
                Namespace = "Fixture", Name = "Reader\u00601", Flags = 1 | TypeDef.Sealed };
            Owner.Sig = Model.Sigs.TypeDef(Owner);
            var generic = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Owner };
            Owner.GenericParameters = [generic]; Own = Model.Sigs.GenericParam(generic);
            MethodDef Define(int index, string methodName) => new() { Index = index, Token = 0x06000001U + (uint)index,
                DeclaringType = Owner, Name = methodName, Address = 0x1000U + (uint)index * 0x400,
                ReturnType = P(Il2CppTypeEnum.U4), Flags = 6 | MethodDef.Static, ImplFlags = 8,
                Slot = MethodDef.InvalidSlot,
                Parameters = [new ParamDef { Index = index, Position = 0, Name = "way", Type = P(Il2CppTypeEnum.Boolean) }] };
            Method = Define(0, "Read"); Other = Define(1, "Other"); Owner.Methods = [Method, Other];
            Assembly.Types.Add(Owner); Model.Assemblies = [Assembly]; Model.Types = [Owner]; Model.Methods = [Method, Other];
            Items = [new RgctxItem(RgctxKind.Class, Own, null), new RgctxItem(RgctxKind.Method, null,
                new MethodInst { Method = Other, ClassArguments = [Own], MethodArguments = [] })];
            Set(Model, "_rgctx", new Dictionary<(string Image, uint Token), RgctxItem[]>
                { [(Assembly.ImageName, Owner.Token)] = Items });
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        }
        public TypeSig P(Il2CppTypeEnum kind) => Model.Sigs.Primitive(kind);
        public object MethodSem(TypeSig? argument = null, MethodDef? method = null) =>
            Sem("SMethod", method ?? Method, new MethodInst { Method = method ?? Method,
                ClassArguments = [argument ?? Own], MethodArguments = [] });
        public object Klass(TypeSig? argument = null) => Sem("SKlass", Model.Sigs.GenericInst(Owner, [argument ?? Own]));
        public object Context(TypeSig? argument = null, RgctxItem[]? items = null) =>
            Sem("SRgctx", items ?? Items, new TypeSig[] { argument ?? Own }, Array.Empty<TypeSig>());
        public Type Emit(HMethod hir)
        {
            var emitter = new AssemblyEmitter(Model);
            using var coreLibrary = EmissionCoreLibrary.Attach(Model, emitter);
            void Stage(string name, params object[] args) => typeof(AssemblyEmitter).GetMethod(name, All)!.Invoke(emitter, args);
            Stage("CreateAssemblies"); Stage("CreateTypeShells"); Stage("MarkPrimitives");
            foreach (TypeDef definition in Model.Types)
                emitter[definition].BaseType = emitter[definition].Module.ImportReference(
                    definition.IsValueType ? typeof(ValueType) : typeof(object));
            foreach (TypeDef definition in Model.Types) Stage("DefineHierarchy", definition);
            foreach (TypeDef definition in Model.Types) Stage("DefineMembers", definition);
            foreach (TypeDef definition in Model.Types) Stage("DefineOverrides", definition);
            Stage("DefineAttributes");
            string? error = new BodyEmitter(emitter, Model).Emit(Method, hir);
            Check(error == null, "Production BodyEmitter failed for " + Method.FullName + ": " + error);
            using var stream = new MemoryStream(); emitter.Assemblies[Assembly].Write(stream);
            return System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Reader\u00601", true)!;
        }
    }

    private sealed class Scene
    {
        public readonly Fixture Fixture;
        public readonly Function Function = new() { Address = 0x1000, End = 0x1300, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0 }, Left = new() { Id = 1 }, Right = new() { Id = 2 }, Join = new() { Id = 3 };
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        private ulong instruction = 0x1010;
        public Scene(Fixture fixture)
        {
            Fixture = fixture;
            Function.Blocks.AddRange([Entry, Left, Right, Join]);
            Edge(Entry, Left); Edge(Entry, Right); Edge(Left, Join); Edge(Right, Join);
            Builder = new HirBuilder(fixture.Analysis, new LiftedMethod { Function = Function, Method = fixture.Method,
                ClassArguments = [fixture.Own], MethodArguments = [], Normalization = new NormalizeResult(),
                Abi = fixture.Analysis.Abi.For(fixture.Method, [fixture.Own], []) });
            Hir = (HMethod)Get(Builder, "_h");
        }
        public static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        public Node Node(Block? block, Op op, VT type, params Node[] inputs)
        {
            Node n = Function.NewNode(op, type, block, inputs);
            if (block != null) { if (op == Op.Phi) block.Phis.Add(n); else block.Nodes.Add(n); }
            return n;
        }
        public Node Constant(long value, VT type = VT.I64) { Node n = Node(null, Op.Const, type); n.Imm = value; return n; }
        public Node Root(object meaning)
        {
            Node n = Node(null, Op.Param, VT.I64);
            ((IDictionary)Get(Builder, "_sem"))[n] = meaning; return n;
        }
        public Node Read(Block block, Node basis, long offset)
        {
            Node address = offset == 0 ? basis : Node(block, Op.Add, VT.I64, basis, Constant(offset));
            Node n = Node(block, Op.Load, VT.I64, address); n.Addr = instruction; instruction += 4;
            Fixture.Image.Instruction(n.Addr, 0xF9400000u | ((uint)offset / 8 << 10)); return n;
        }
        public Node Phi(params Node[] inputs) => Node(Join, Op.Phi, VT.I64, inputs);
        public object? Proof(Node phi) => typeof(HirBuilder).GetMethod("MergedMetadata", All)?.Invoke(Builder, [phi]);
        public void Declare() => Invoke(Builder, "DeclarePhis", Join);
        public object Meaning(Node n) => Invoke(Builder, "Eval", n)!;
        public object? Bound(Node n) => ((IDictionary)Get(Builder, "_sem"))[n];
    }

    private static void Clr()
    {
        var f = new Fixture(); var s = new Scene(f);
        Node way = s.Node(null, Op.Param, VT.I64); way.Imm = 0; s.Function.Params[0] = way;
        Node method = s.Node(null, Op.Param, VT.I64); method.Imm = 1; s.Function.Params[1] = method;
        s.Node(s.Entry, Op.Branch, VT.None, way);
        Node a = s.Read(s.Left, method, 32); s.Node(s.Left, Op.Jump, VT.None);
        Node b = s.Read(s.Right, method, 32); s.Node(s.Right, Op.Jump, VT.None);
        Node klass = s.Phi(a, b);
        Node table = s.Read(s.Join, klass, f.Analysis.Klass.RgctxData);
        Node parameterClass = s.Read(s.Join, table, 0);
        int sizeOffset = f.Analysis.Klass.StackSlotSize;
        Node sizeAddress = s.Node(s.Join, Op.Add, VT.I64, parameterClass, s.Constant(sizeOffset));
        Node size = s.Node(s.Join, Op.Load, VT.I32, sizeAddress); size.Addr = 0x1100;
        f.Image.Instruction(size.Addr, 0xB9400000u | ((uint)sizeOffset / 4 << 10)); s.Node(s.Join, Op.Return, VT.None, size);
        // Build after the complete IR exists so the production use map includes both incoming loads.
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Function = s.Function, Method = f.Method,
            ClassArguments = [f.Own], MethodArguments = [], Normalization = new NormalizeResult(),
            Abi = f.Analysis.Abi.For(f.Method, [f.Own], []) });
        FieldInfo own = typeof(HirBuilder).GetField("OwnParameters", All)!;
        object? previous = own.GetValue(null); HMethod hir;
        try { own.SetValue(null, new HashSet<GenericParam>(f.Owner.GenericParameters)); hir = builder.Build(); }
        finally { own.SetValue(null, previous); }
        Check(hir.Problems.Count == 0, "Identical MethodInfo.klass diamond retains RGCTX and sizeof instead of opaque data");
        Check(((IDictionary)Get(builder, "_sem"))[klass]?.GetType().Name == "SKlass", "DeclarePhis retains exact class identity");
        Check(!((IDictionary)Get(builder, "_phiVar")).Contains(klass), "The metadata pointer is not emitted as an integer local");
        Type type = f.Emit(hir);
        foreach (var (argument, expected) in new (Type, uint)[]
            { (typeof(int), 4), (typeof(long), 8), (typeof(decimal), 16), (typeof(object), (uint)IntPtr.Size) })
            foreach (bool wayIn in new[] { false, true })
                Check((uint)type.MakeGenericType(argument).GetMethod("Read")!.Invoke(null, [wayIn])! == expected,
                    "Each executed branch uses its exact generic descriptor in actual CLR sizeof: " + argument);
    }

    private static void Boundaries()
    {
        foreach (string kind in new[] { "class", "method", "context", "type", "field", "code" })
        {
            var f = new Fixture(); var s = new Scene(f);
            var field = new FieldDef { DeclaringType = f.Owner, Name = "Value", Type = f.Own };
            object Value() => kind switch
            {
                "class" => f.Klass(), "method" => f.MethodSem(), "context" => f.Context(),
                "type" => Sem("SType", f.Own),
                "field" => Sem("SFieldInfo", field, f.Model.Sigs.GenericInst(f.Owner, [f.Own])),
                "code" => Sem("SMethodCode", f.Method, new MethodInst { Method = f.Method, ClassArguments = [f.Own] }),
                _ => throw new InvalidOperationException("Unexpected metadata fixture kind " + kind),
            };
            Node phi = s.Phi(s.Root(Value()), s.Root(Value()));
            s.Declare(); Check(s.Bound(phi)?.GetType().Name == Value().GetType().Name, "Exact identity survives: " + kind);
        }
        foreach (string kind in new[] { "class-argument", "method-definition", "method-argument", "table-identity",
            "context-argument", "unknown", "numeric", "code-vs-record", "object-runtime-class" })
        {
            var f = new Fixture(); var s = new Scene(f);
            object a = kind.StartsWith("context") || kind == "table-identity" ? f.Context() :
                kind.StartsWith("method") || kind == "code-vs-record" ? f.MethodSem() : f.Klass();
            object b = kind switch
            {
                "class-argument" => f.Klass(f.P(Il2CppTypeEnum.I4)),
                "method-definition" => f.MethodSem(method: f.Other),
                "method-argument" => f.MethodSem(f.P(Il2CppTypeEnum.I4)),
                "table-identity" => f.Context(items: f.Items.ToArray()),
                "context-argument" => f.Context(f.P(Il2CppTypeEnum.I4)),
                "numeric" => Sem("SVal", new HConst(1L, f.P(Il2CppTypeEnum.I8))),
                "code-vs-record" => Sem("SMethodCode", f.Method, null),
                "object-runtime-class" => Sem("SObjKlass", s.Constant(1)),
                _ => Sem("SJunk"),
            };
            Check(s.Proof(s.Phi(s.Root(a), s.Root(b))) == null, "No identity invented across " + kind);
        }
        foreach (string kind in new[] { "ordinary", "nested-address", "ordinary-pair", "non-temporal-pair", "writeback-pair", "partial", "acquire", "invoker", "negative",
            "indexed", "overflow", "unknown-address", "dead-load", "missing-address", "cached-acquire", "narrow-address" })
        {
            var f = new Fixture(); var s = new Scene(f); Node basis = s.Root(f.MethodSem());
            Node a = s.Read(s.Left, basis, 32), b = s.Read(s.Right, basis, 32);
            switch (kind)
            {
                case "nested-address": b.In[0] = s.Node(s.Right, Op.Add, VT.I64,
                    s.Node(s.Right, Op.Add, VT.I64, basis, s.Constant(8)), s.Constant(24)); break;
                case "ordinary-pair": f.Image.Instruction(b.Addr, 0xA9400400u); break;
                case "non-temporal-pair": f.Image.Instruction(b.Addr, 0xA8400400u); break;
                case "writeback-pair": f.Image.Instruction(b.Addr, 0xA9C00400u); break;
                case "partial": b.Type = VT.I32; break;
                case "acquire": f.Image.Instruction(b.Addr, 0xC8DFFC00u); break;
                case "cached-acquire":
                    ((IDictionary)Get(s.Builder, "_sem"))[b] = f.Klass();
                    f.Image.Instruction(b.Addr, 0xC8DFFC00u); break;
                case "narrow-address": b.In[0].Type = VT.I32; break;
                case "invoker": b.In[0] = s.Node(s.Right, Op.Add, VT.I64, basis, s.Constant(16)); break;
                case "negative": b.In[0] = s.Node(s.Right, Op.Add, VT.I64, basis, s.Constant(-32)); break;
                case "indexed": b.In[0] = s.Node(s.Right, Op.Add, VT.I64, basis, s.Root(f.MethodSem())); break;
                case "overflow": b.In[0] = s.Node(s.Right, Op.Add, VT.I64, basis,
                    s.Node(s.Right, Op.Add, VT.I64, s.Constant(long.MaxValue), s.Constant(33))); break;
                case "unknown-address": b.In[0] = s.Node(s.Right, Op.Add, VT.I64, s.Constant(32),
                    s.Node(s.Right, Op.Mul, VT.I64, s.Constant(7), s.Constant(9))); break;
                case "dead-load": b.Dead = true; break;
                case "missing-address": b.Addr = 0; break;
            }
            Node phi = s.Phi(a, b);
            int semantics = ((IDictionary)Get(s.Builder, "_sem")).Count;
            int nodes = s.Function.Blocks.Sum(x => x.Nodes.Count), problems = s.Hir.Problems.Count;
            Check((s.Proof(phi) != null) == (kind is "ordinary" or "nested-address" or "ordinary-pair"), "Only a full ordinary proved metadata member is merged: " + kind);
            Check(((IDictionary)Get(s.Builder, "_sem")).Count == semantics && s.Hir.Problems.Count == problems &&
                s.Function.Blocks.Sum(x => x.Nodes.Count) == nodes && s.Hir.Blocks.Count == 0,
                "Proof does not evaluate ordinary data, emit, remove loads, or add diagnostics: " + kind);
        }
        foreach (int version in new[] { 2700, 2900, 3900 })
        foreach (int offset in new[] { 0, 8, 16 })
        {
            var f = new Fixture(version); var s = new Scene(f); Node method = s.Root(f.MethodSem());
            Node phi = s.Phi(s.Read(s.Left, method, offset), s.Read(s.Right, method, offset));
            object? meaning = s.Proof(phi);
            Check((meaning?.GetType().Name == "SMethodCode") == (offset == 0 || version >= 2900 && offset == 8),
                "Only methodPointer and virtualMethodPointer project to method code");
            if (meaning != null)
            {
                Check(ReferenceEquals(Get(meaning, "Method"), f.Method) &&
                    ReferenceEquals(((MethodInst)Get(meaning, "Inst")).ClassArguments[0], f.Own),
                    "Code projection preserves the exact target and its generic arguments");
                s.Declare();
                Check(!((IDictionary)Get(s.Builder, "_phiVar")).Contains(phi),
                    "The method code descriptor is not replaced by an integer local");
            }
        }
        {
            var f = new Fixture(); var s = new Scene(f);
            TypeSig argument = f.P(Il2CppTypeEnum.I4);
            var open = new MethodInst { Method = f.Method, ClassArguments = [f.Own] };
            RgctxItem[] items = [new(RgctxKind.Constrained, f.Own, open),
                new(RgctxKind.Method, null, open), new(RgctxKind.Constrained, f.Own, null)];
            object context = Sem("SRgctx", items, new[] { argument }, Array.Empty<TypeSig>());
            object descriptor = Invoke(s.Builder, "RgctxValue", context, 0)!;
            Check(descriptor.GetType().Name == "SConstrained" && ReferenceEquals(Get(descriptor, "On"), argument),
                "The constrained type is substituted from its RGCTX context");
            object target = Get(descriptor, "Target");
            Check(ReferenceEquals(Get(target, "Method"), f.Method) &&
                ReferenceEquals(((MethodInst)Get(target, "Inst")).ClassArguments[0], argument),
                "The original constrained target is retained with substituted generic arguments");
            object ordinary = Invoke(s.Builder, "RgctxValue", context, 1)!;
            Check(ordinary.GetType().Name == "SMethod" &&
                ReferenceEquals(((MethodInst)Get(ordinary, "Inst")).ClassArguments[0], argument),
                "Ordinary method entries use the same target inflation");
            object missing = Invoke(s.Builder, "RgctxValue", context, 2)!;
            Check(Get(missing, "Target") == null, "A missing target is not invented");
            Check(s.Proof(s.Phi(s.Root(descriptor), s.Root(descriptor))) != null &&
                s.Proof(s.Phi(s.Root(missing), s.Root(missing))) == null,
                "Only constrained entries with a proved method identity participate in joins");
        }
        foreach (int count in new[] { 0, 2 })
        {
            var f = new Fixture(); var s = new Scene(f);
            var instance = new MethodInst { Method = f.Method,
                ClassArguments = Enumerable.Repeat(f.Own, count).ToArray() };
            Node basis = s.Root(Sem("SMethod", f.Method, instance));
            Check(s.Proof(s.Phi(s.Read(s.Left, basis, 32), s.Read(s.Right, basis, 32))) == null,
                "MethodInfo class projection rejects missing/extra generic arguments");
            Node klass = s.Root(Sem("SKlass", f.Model.Sigs.GenericInst(f.Owner, instance.ClassArguments)));
            Check(s.Proof(s.Phi(s.Read(s.Left, klass, f.Analysis.Klass.RgctxData),
                s.Read(s.Right, klass, f.Analysis.Klass.RgctxData))) == null,
                "Class context projection rejects malformed generic instantiations");
        }
        foreach (string shape in new[] { "self-grounded", "two-grounded", "self-only", "ungrounded-arm", "empty", "wrong-arity" })
        {
            var f = new Fixture(); var s = new Scene(f); Node seed = s.Root(f.Klass()); Node phi = s.Phi(seed, seed);
            if (shape == "self-grounded") phi.In = [seed, phi];
            if (shape == "self-only") phi.In = [phi, phi];
            if (shape == "empty") phi.In = [];
            if (shape == "wrong-arity") phi.In = [seed];
            if (shape is "two-grounded" or "ungrounded-arm")
            {
                Node other = s.Phi(seed, phi);
                other.In = shape == "two-grounded" ? [seed, phi] : [other, other];
                phi.In = [seed, other];
            }
            Check((s.Proof(phi) != null) == (shape is "self-grounded" or "two-grounded"),
                "Every phi component must be grounded in the same proved descriptor: " + shape);
        }
    }

    private static void RuntimeFields()
    {
        foreach (int width in new[] { 4, 8 })
            foreach (int version in new[] { 2700, 2900, 3900 })
            {
                var layout = Rewind.Analysis.Runtime.KlassLayout.For(version, width);
                Check(layout.FieldInfoSize == 3 * width + 8, "FieldInfo record stride follows pointer width");
                Check(layout.Fields > layout.GenericClass && layout.Fields < layout.StaticFields,
                    "The field table remains in the class metadata prefix");
            }
        var f = new Fixture(); var scene = new Scene(f);
        var first = new FieldDef { Index = 0, DeclaringType = f.Owner, Name = "First", Type = f.Own };
        var second = new FieldDef { Index = 1, DeclaringType = f.Owner, Name = "Second", Type = f.P(Il2CppTypeEnum.I4) };
        f.Owner.Fields = [first, second];
        TypeSig owner = f.Model.Sigs.GenericInst(f.Owner, [f.P(Il2CppTypeEnum.R8)]);
        int stride = f.Analysis.Klass.FieldInfoSize;
        object? At(long offset) => Invoke(scene.Builder, "RuntimeFieldInfo", owner, offset);
        Check(At(0) is { } a && ReferenceEquals(Get(a, "Field"), first) &&
            ReferenceEquals(Get(a, "DeclaringType"), owner), "First field keeps its inflated owner");
        Check(At(stride) is { } b && ReferenceEquals(Get(b, "Field"), second), "Definition order selects the second field");
        foreach (long offset in new long[] { -stride, 1, stride - 1, 2L * stride, long.MaxValue })
            Check(At(offset) == null, "Invalid FieldInfo offset is rejected: " + offset);
        second.DeclaringType = new TypeDef();
        Check(At(stride) == null, "A mismatched field owner cannot be projected");
        second.DeclaringType = f.Owner;
        Check(Invoke(scene.Builder, "RuntimeFieldInfo", new GenericInstSig(f.Owner, []), 0L) == null,
            "Incomplete generic arguments cannot identify the runtime field table");
        Check(Invoke(scene.Builder, "RuntimeFieldInfo", f.P(Il2CppTypeEnum.I4), 0L) == null,
            "A primitive is not a class field-table owner");
        Node klass = scene.Root(Sem("SKlass", owner));
        Node load = scene.Read(scene.Entry, klass, f.Analysis.Klass.Fields);
        object? loaded = Invoke(scene.Builder, "ClassDataLoad", load);
        Check(loaded != null && ReferenceEquals(Get(loaded, "Field"), first), "An ordinary class field-table read identifies the first field");
        f.Image.Instruction(load.Addr, 0xc8dffc00); // ldar x0,[x0]
        Check(Invoke(scene.Builder, "ClassDataLoad", load) == null, "Acquire metadata reads cannot be erased");
        f.Image.Instruction(load.Addr, 0xb9400000); // ldr w0,[x0]
        Check(Invoke(scene.Builder, "ClassDataLoad", load) == null, "Partial pointer reads cannot identify a field table");
        Node basis = scene.Root(At(0)!);
        Node add = scene.Node(scene.Entry, Op.Add, VT.I64, basis, scene.Constant(stride));
        object address = Invoke(scene.Builder, "Decompose", add)!;
        object? indexed = Invoke(scene.Builder, "AddedRuntimeFieldInfo", add, address);
        Check(indexed != null && ReferenceEquals(Get(indexed, "Field"), second), "Constant pointer indexing retains the exact field identity");
        object evaluated = scene.Meaning(add);
        Check(evaluated.GetType().Name == "SFieldInfo" && ReferenceEquals(Get(evaluated, "Field"), second),
            "Production Eval/AddSem retains indexed field metadata");
        Node backwards = scene.Node(scene.Entry, Op.Add, VT.I64, scene.Root(At(stride)!), scene.Constant(-stride));
        object back = scene.Meaning(backwards);
        Check(back.GetType().Name == "SFieldInfo" && ReferenceEquals(Get(back, "Field"), first),
            "Signed indexing retains the first field identity");
        add.Type = VT.I32;
        Check(Invoke(scene.Builder, "AddedRuntimeFieldInfo", add, address) == null, "Truncated field-table arithmetic is rejected");
        add.Type = VT.I64;
        add.In[1].Dead = true;
        Check(Invoke(scene.Builder, "AddedRuntimeFieldInfo", add, address) == null, "Dead arithmetic cannot prove a field address");
    }

    private delegate bool StaticFieldMatch(ReadOnlySpan<byte> body, int staticFields);

    private static void RuntimeStaticFields()
    {
        var match = typeof(Rewind.Analysis.Runtime.Arm64RuntimeFields).GetMethod("StaticFieldAddress", All)!
            .CreateDelegate<StaticFieldMatch>();
        const int staticOffset = 0xc0;
        uint[] words = [0xf9400801, 0xb9801802, 0xf9406021, 0x8b020020, 0xd65f03c0];
        byte[] Bytes(uint[] instructions)
        {
            var bytes = new byte[instructions.Length * 4];
            for (int i = 0; i < instructions.Length; i++)
                System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), instructions[i]);
            return bytes;
        }
        Check(match(Bytes(words), staticOffset), "Exact parent/offset/static-fields leaf");
        var swapped = words.ToArray(); swapped[3] = 0x8b010040;
        Check(match(Bytes(swapped), staticOffset), "Commuted address sum preserves the leaf contract");
        foreach (var (index, word) in new (int, uint)[]
        {
            (0, 0xf9400401), // wrong parent offset
            (0, 0xf9400800), // overwrite descriptor before offset read
            (1, 0xb9401802), // zero-extended offset
            (1, 0xb9801801), // overwrite parent before static fields read
            (2, 0xf9406421), // wrong static-fields offset
            (2, 0xf9406022), // overwrite signed field offset
            (3, 0x8b020420), // shifted address sum
            (3, 0x8b030020), // extra incoming register
            (4, 0xd65f0000), // non-LR return
            (2, 0xc8dffc21), // acquire load
            (2, 0xf9006021), // store instead of load
        })
        {
            var changed = words.ToArray(); changed[index] = word;
            Check(!match(Bytes(changed), staticOffset), "Changed native leaf must be rejected");
        }
        Check(!match(Bytes(words)[..16], staticOffset) && !match(Bytes(words), -1), "Truncated body or invalid layout rejected");
        var f = new Fixture(); var scene = new Scene(f);
        TypeSig closed = f.Model.Sigs.GenericInst(f.Owner, [f.P(Il2CppTypeEnum.R8)]);
        var field = new FieldDef { DeclaringType = f.Owner, Type = f.Own, Attrs = FieldDef.Static, Offset = 0 };
        Node descriptor = scene.Root(Sem("SFieldInfo", field, closed));
        HField? Resolve() => Invoke(scene.Builder, "RuntimeStaticField", descriptor) as HField;
        Check(Resolve() is { Object: null, Type: PrimitiveSig { Element: Il2CppTypeEnum.R8 } },
            "Static field address preserves the inflated field type");
        field.Attrs |= FieldDef.Literal;
        Check(Resolve() == null, "Literal has no mutable static location");
        field.Attrs = FieldDef.Static; field.Offset = -1;
        Check(Resolve() == null, "Thread-static location requires its own ABI");
        field.Offset = 0; field.Attrs = 0;
        Check(Resolve() == null, "Instance field is not a static location");
        field.Attrs = FieldDef.Static; field.DeclaringType = new TypeDef();
        Check(Resolve() == null, "Descriptor owner must match field definition");
    }

    private static void ReferenceTruth()
    {
        foreach (bool equal in new[] { false, true })
        foreach (bool reversed in new[] { false, true })
        {
            var f = new Fixture(); TypeSig obj = f.P(Il2CppTypeEnum.Object), boolean = f.P(Il2CppTypeEnum.Boolean);
            f.Method.ReturnType = boolean;
            f.Method.Parameters = [new ParamDef { Position = 0, Name = "a", Type = obj },
                new ParamDef { Position = 1, Name = "b", Type = obj }];
            var scene = new Scene(f); var block = new HBlock { Id = 0 }; scene.Hir.Blocks.Add(block);
            Set(scene.Builder, "_cur", block); Set(scene.Builder, "_block", scene.Entry);
            var a = new HArg(0) { Type = obj }; var b = new HArg(1) { Type = obj };
            Node first = scene.Root(Sem("SVal", a)), second = scene.Root(Sem("SVal", b));
            Node joint = scene.Node(scene.Entry, Op.Or, VT.I64, first, second);
            joint.Addr = 0x1010;
            Node zero = scene.Constant(0);
            Node compare = scene.Node(scene.Entry, equal ? Op.CmpEq : Op.CmpNe, VT.I1,
                reversed ? zero : joint, reversed ? joint : zero);
            var uses = (Dictionary<Node, List<Node>>)Get(scene.Builder, "_uses"); uses[joint] = [compare];
            Set(scene.Builder, "_node", joint);
            Invoke(scene.Builder, "Materialize", joint);
            object meaning = ((IDictionary)Get(scene.Builder, "_sem"))[joint]!;
            Check(Get(meaning, "Expr") is HLocal { Type: PrimitiveSig { Element: Il2CppTypeEnum.Boolean } },
                "Reference OR is captured as a truth value at the original native definition");
            // Both original arguments change before the zero test; the result must stay captured.
            block.Statements.Add(new HAssign(a, new HConst(null, obj)));
            block.Statements.Add(new HAssign(b, new HConst(null, obj)));
            Set(scene.Builder, "_node", compare);
            HExpr result = (HExpr)Get(Invoke(scene.Builder, "CompareSem", compare)!, "Expr");
            block.Statements.Add(new HReturn(result));
            Type reader = f.Emit(scene.Hir).MakeGenericType(typeof(int));
            foreach (bool left in new[] { false, true })
            foreach (bool right in new[] { false, true })
                Check((bool)reader.GetMethod("Read")!.Invoke(null, [left ? new object() : null, right ? new object() : null])! ==
                    (equal ? !left && !right : left || right),
                    "Saved eager reference truth survives argument changes and either zero-test polarity");
        }
        foreach (string shape in new[] { "valid", "numeric-use", "stale-use", "dead-only", "nonzero", "wrong-width", "dead-input", "pointer", "field" })
        {
            var f = new Fixture(); var scene = new Scene(f); TypeSig obj = f.P(Il2CppTypeEnum.Object);
            HExpr first = new HArg(0) { Type = obj };
            if (shape == "pointer") first.Type = f.Model.Sigs.Pointer(f.P(Il2CppTypeEnum.I4));
            if (shape == "field") first = new HField { Field = new FieldDef { Name = "Unknown", Type = obj }, Type = obj };
            Node a = scene.Root(Sem("SVal", first)), b = scene.Root(Sem("SVal", new HArg(1) { Type = obj }));
            Node joint = scene.Node(scene.Entry, Op.Or, VT.I64, a, b);
            Node zero = scene.Constant(shape == "nonzero" ? 1 : 0, shape == "wrong-width" ? VT.I32 : VT.I64);
            Node comparison = scene.Node(scene.Entry, Op.CmpEq, VT.I1, joint, zero);
            var uses = (Dictionary<Node, List<Node>>)Get(scene.Builder, "_uses"); uses[joint] = [comparison];
            if (shape is "numeric-use" or "stale-use")
            {
                Node numeric = scene.Node(scene.Entry, Op.Add, VT.I64, joint, scene.Constant(1));
                if (shape == "numeric-use") uses[joint].Add(numeric);
            }
            if (shape == "dead-only") comparison.Dead = true;
            if (shape == "dead-input") a.Dead = true;
            Check((Invoke(scene.Builder, "ReferenceOrTruth", joint) != null) == (shape == "valid"),
                "Only complete live truth-only reference uses admit OR recovery: " + shape);
        }
    }

    private static void ReferenceMerges()
    {
        foreach (bool managed in new[] { false, true })
        {
            var f = new Fixture(); TypeSig i4 = f.P(Il2CppTypeEnum.I4);
            var cell = new TypeDef { Index = 1, Token = 0x02000002, Assembly = f.Assembly,
                Namespace = "Fixture", Name = "Cell", Flags = 1 | TypeDef.Sealed,
                Sizes = new RawTypeSizes(24, 8, 16, 0) };
            cell.Sig = f.Model.Sigs.TypeDef(cell);
            cell.Fields = Enumerable.Range(0, 2).Select(i => new FieldDef { Index = i,
                Token = 0x04000001U + (uint)i, Name = "Head" + i, DeclaringType = cell,
                Type = cell.Sig, Offset = i * 8, Attrs = 6 | FieldDef.Static }).ToArray();
            cell.Fields = [.. cell.Fields, new FieldDef { Index = 2, Token = 0x04000003,
                Name = "Next", DeclaringType = cell, Type = cell.Sig, Offset = 16, Attrs = 6 }];
            f.Model.Types = [f.Owner, cell]; f.Model.Fields = cell.Fields; f.Assembly.Types.Add(cell);
            TypeSig element = managed ? cell.Sig : i4;
            f.Method.ReturnType = element;
            var scene = new Scene(f); var hir = scene.Hir;
            Node one = scene.Root(Sem("SStatics", cell.Sig));
            Node two = scene.Node(scene.Right, Op.Add, VT.I64, one, scene.Constant(8));
            Node phi = scene.Phi(one, two); scene.Read(scene.Join, phi, 0);
            HVar reference;
            if (managed)
            {
                Invoke(scene.Builder, "PlanManagedFieldAddressPhis");
                Check(((HashSet<Node>)Get(scene.Builder, "_managedFieldAddressPhis")).Contains(phi),
                    "Exact ordinary static reference field merge is planned before semantic peeks");
                reference = (HVar)((IDictionary)Get(scene.Builder, "_phiVar"))[phi]!;
                foreach (string shape in new[] { "anchored-loop", "missing-anchor", "effect-before-read" })
                {
                    var loop = new Scene(f);
                    loop.Entry.Succs.Remove(loop.Right); loop.Right.Preds.Remove(loop.Entry);
                    Scene.Edge(loop.Join, loop.Right);
                    Node anchor = loop.Root(Sem("SStatics", cell.Sig));
                    Node merged = loop.Phi(anchor, anchor);
                    Node current = loop.Read(loop.Join, merged, 0);
                    Node next = loop.Node(loop.Right, Op.Add, VT.I64, current, loop.Constant(16));
                    merged.In[1] = next;
                    if (shape == "missing-anchor") merged.In[0] = next;
                    if (shape == "effect-before-read")
                    {
                        Node store = loop.Node(loop.Join, Op.Store, VT.None, anchor, current);
                        loop.Join.Nodes.Remove(store); loop.Join.Nodes.Insert(0, store);
                    }
                    Invoke(loop.Builder, "PlanManagedFieldAddressPhis");
                    Check(((HashSet<Node>)Get(loop.Builder, "_managedFieldAddressPhis")).Contains(merged) ==
                        (shape == "anchored-loop"), "Reference-field loop proof requires a concrete anchor and immediate read: " + shape);
                }
                // Malformed graph and ordered native reads cannot establish the field proof.
                foreach (string invalid in new[] { "dead", "arity", "edge", "atomic" })
                {
                    var bad = new Scene(f);
                    Node a = bad.Root(Sem("SStatics", cell.Sig));
                    Node b = bad.Node(bad.Right, Op.Add, VT.I64, a, bad.Constant(8));
                    Node merged = bad.Phi(a, b); Node read = bad.Read(bad.Join, merged, 0);
                    if (invalid == "dead") merged.Dead = true;
                    if (invalid == "arity") merged.In = [a];
                    if (invalid == "edge") bad.Left.Succs.Clear();
                    if (invalid == "atomic") f.Image.Instruction(read.Addr, 0xC8DFFC00);
                    Invoke(bad.Builder, "PlanManagedFieldAddressPhis");
                    Check(!((HashSet<Node>)Get(bad.Builder, "_managedFieldAddressPhis")).Contains(merged),
                        "Managed field phi rejects " + invalid);
                    f.Image.Instruction(read.Addr, 0xF9400000);
                }
            }
            else
            {
                reference = hir.NewLocal(f.Model.Sigs.ByRef(element), "selected");
                scene.Builder.MergedAddressVariables.Add(reference);
            }
            var entry = new HBlock { Id = 0 }; var left = new HBlock { Id = 1 };
            var right = new HBlock { Id = 2 }; var join = new HBlock { Id = 3 };
            hir.Blocks.AddRange([entry, left, right, join]);
            HExpr Location(int index)
            {
                if (managed) return new HField { Field = cell.Fields[index], DeclaringType = cell.Sig, Type = element };
                HVar local = hir.NewLocal(element, "frame" + index);
                ((IDictionary)Get(scene.Builder, "_frameVars"))[(-16 + index * 8, element.Key)] = local;
                entry.Statements.Add(new HAssign(new HLocal(local) { Type = element }, new HConst(17 + index, element)));
                return new HLocal(local) { Type = element };
            }
            HExpr first = Location(0), second = Location(1);
            HLocal Ref() => new(reference) { Type = reference.Type };
            var definition = new HAssign(Ref(), new HAddressOf(first) { Type = reference.Type });
            left.Statements.Add(definition); left.Statements.Add(new HJump(join));
            right.Statements.Add(new HAssign(Ref(), new HAddressOf(second) { Type = reference.Type }));
            right.Statements.Add(new HJump(join));
            entry.Statements.Add(new HBranch(new HArg(0) { Type = f.Method.Parameters[0].Type }, right, left));
            join.Statements.Add(new HReturn(new HDeref(Ref()) { Type = element }));
            bool Proof() => (bool)Invoke(scene.Builder, "KeepProvenReferenceMerge", hir, reference)!;
            Check(Proof(), "Every selected reference target and definite assignment is proved: " + managed);
            Check(!(bool)typeof(MethodPipeline).GetMethod("StillReferences", All)!.Invoke(null, [hir, scene.Builder])!,
                "The production pipeline retains the proven reference merge");
            if (!managed)
            {
                scene.Builder.FrameConflicts.Add(-16);
                Check(!Proof(), "A conflicting frame extent cannot prove a merge target");
                scene.Builder.FrameConflicts.Remove(-16);
            }
            reference.AddressTaken = true; Check(!Proof(), "Escaped reference variable is rejected"); reference.AddressTaken = false;
            left.Statements.Remove(definition); Check(!Proof(), "Missing incoming assignment is rejected"); left.Statements.Insert(0, definition);
            var early = new HEval(new HDeref(Ref()) { Type = element });
            entry.Statements.Insert(0, early); Check(!Proof(), "Read before any definition is rejected"); entry.Statements.Remove(early);
            var opaque = new HEval(new HOpaque("unproved", Ref()));
            join.Statements.Insert(0, opaque); Check(!Proof(), "Opaque reference use is rejected"); join.Statements.Remove(opaque);
            Type reader = f.Emit(hir).MakeGenericType(typeof(int));
            if (managed)
            {
                Type actualCell = reader.Assembly.GetType("Fixture.Cell", true)!;
                // The synthetic identity-only class deliberately declares no constructor.
                object a = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(actualCell);
                object b = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(actualCell);
                actualCell.GetField("Head0")!.SetValue(null, a); actualCell.GetField("Head1")!.SetValue(null, b);
                Check(ReferenceEquals(reader.GetMethod("Read")!.Invoke(null, [false]), a) &&
                    ReferenceEquals(reader.GetMethod("Read")!.Invoke(null, [true]), b),
                    "CLR keeps exact reference identity through the selected field address");
            }
            else Check((int)reader.GetMethod("Read")!.Invoke(null, [false])! == 17 &&
                (int)reader.GetMethod("Read")!.Invoke(null, [true])! == 18,
                "CLR reads the selected frame local through its managed reference");
        }
    }

    private static void ReferenceBytes()
    {
        foreach (bool capture in new[] { false, true })
        {
            var f = new Fixture(); TypeSig i4 = f.P(Il2CppTypeEnum.I4), i8 = f.P(Il2CppTypeEnum.I8);
            var payload = new TypeDef { Index = 60, Token = 0x02000002, Assembly = f.Assembly,
                Namespace = "Fixture", Name = "ReferenceWindow", Flags = 1 | TypeDef.SequentialLayout,
                IsValueType = true, Sizes = new RawTypeSizes(32, 16, 0, 0) };
            payload.Sig = f.Model.Sigs.TypeDef(payload);
            payload.Fields = Enumerable.Range(0, 4).Select(i => new FieldDef { Index = i, Token = 0x04000001U + (uint)i,
                DeclaringType = payload, Name = "Word" + i, Type = i4, Attrs = 6, Offset = 16 + i * 4 }).ToArray();
            f.Model.Types = [f.Owner, payload]; f.Model.Fields = payload.Fields; f.Assembly.Types.Add(payload);
            f.Method.ReturnType = i8;
            f.Method.Parameters = [new ParamDef { Position = 0, Name = "value", Type = f.Model.Sigs.ByRef(payload.Sig) },
                new ParamDef { Position = 1, Name = "way", Type = f.P(Il2CppTypeEnum.Boolean) }];
            var s = new Scene(f); var block = new HBlock { Id = 0 }; s.Hir.Blocks.Add(block);
            Set(s.Builder, "_cur", block); Set(s.Builder, "_block", s.Entry); Set(s.Builder, "_cfg", new Cfg(s.Function));
            var owner = new HDeref(new HArg(0) { Type = f.Method.Parameters[0].Type }) { Type = payload.Sig };
            HExpr FieldAddress(int field) => new HAddressOf(new HField { Object = owner, Field = payload.Fields[field],
                DeclaringType = payload.Sig, Type = i4 }) { Type = f.Model.Sigs.ByRef(i4) };
            var condition = new HArg(1) { Type = f.Method.Parameters[1].Type };
            var selected = new HSelect(condition, FieldAddress(0), FieldAddress(1)) { Type = f.Model.Sigs.ByRef(i4) };
            bool Contains(HExpr pointer, long offset, int width) => (bool)Invoke(s.Builder, "ReferenceStorageContains", pointer, offset, width)!;
            Check(Contains(selected, 0, 8) && !Contains(selected, 0, 16), "Selected address uses the intersection of both enclosing windows");
            Check(Contains(FieldAddress(1), -4, 8) && !Contains(FieldAddress(0), -4, 8), "Negative offsets require real preceding storage");
            Check(!Contains(new HSelect(condition, FieldAddress(0), FieldAddress(3)) { Type = selected.Type }, 0, 8),
                "A short selection arm cannot borrow the other arm's extent");
            Check(!Contains(new HBinary(HBinaryOp.Add, FieldAddress(0), new HConst(long.MinValue, f.P(Il2CppTypeEnum.I)))
                { Type = selected.Type }, 0, 8), "Overflowing storage-window shifts do not prove an address");
            foreach (string shape in new[] { "valid", "conflict-inside", "overlap", "dead", "wrong-arity" })
            {
                var frame = new Scene(f); Set(frame.Builder, "_cfg", new Cfg(frame.Function));
                Node sp = frame.Root(Sem("SFrame", 0)); frame.Function.Params[frame.Function.Regs.StackPointer] = sp;
                Node second = frame.Node(frame.Right, Op.Add, VT.I64, sp, frame.Constant(32));
                Node phi = frame.Phi(sp, second);
                var frameTypes = (IDictionary)Get(frame.Builder, "_frameTypes"); frameTypes[0] = payload.Sig; frameTypes[32] = payload.Sig;
                ((HashSet<Node>)Get(frame.Builder, "_mergedAddresses")).Add(phi);
                HVar reference = frame.Hir.NewLocal(f.Model.Sigs.ByRef(i4), "selectedField");
                ((IDictionary)Get(frame.Builder, "_sem"))[phi] = Sem("SVal", new HLocal(reference) { Type = reference.Type });
                if (shape == "conflict-inside") frame.Builder.FrameConflicts.Add(4);
                if (shape == "overlap") frameTypes[4] = payload.Sig;
                if (shape == "dead") phi.Dead = true;
                if (shape == "wrong-arity") phi.In = [sp];
                Node at = frame.Node(frame.Join, Op.Add, VT.I64, phi, frame.Constant(8));
                object parts = Invoke(frame.Builder, "Decompose", at)!;
                object? proof = Invoke(frame.Builder, "MergedFrameReferencePlace", parts,
                    new HLocal(reference) { Type = reference.Type }, 4);
                Check((proof != null) == (shape == "valid"), "Every incoming frame object independently proves the selected field: " + shape);
            }
            Node address = s.Root(Sem("SVal", selected));
            if (capture)
            {
                Invoke(s.Builder, "Materialize", address);
                block.Statements.Add(new HAssign(condition, new HConst(false, condition.Type)));
            }
            Node load = s.Node(s.Entry, Op.Load, VT.I64, address); load.Addr = 0x1010;
            f.Image.Instruction(load.Addr, 0xF9400000); Set(s.Builder, "_node", load);
            object meaning = Invoke(s.Builder, "LoadSem", load)!;
            Check(meaning.GetType().Name == "SVal" && Get(meaning, "Expr") is HDeref { Unaligned: true },
                "Selected scalar field addresses recover one eight-byte native read");
            block.Statements.Add(new HReturn((HExpr)Get(meaning, "Expr")));
            Check(s.Hir.Problems.Count == 0, "Enclosing-storage reference proof completes without opaque operations");
            Type reader = f.Emit(s.Hir).MakeGenericType(typeof(int)); Type data = reader.Assembly.GetType("Fixture.ReferenceWindow", true)!;
            int[] words = [unchecked((int)0x89abcdef), 0x12345678, unchecked((int)0xfedcba98), 0x76543210];
            foreach (bool way in new[] { false, true })
            {
                object value = Activator.CreateInstance(data)!;
                for (int i = 0; i < words.Length; i++) data.GetField("Word" + i)!.SetValue(value, words[i]);
                int first = way ? 0 : 1;
                long expected = unchecked((long)((ulong)(uint)words[first] | (ulong)(uint)words[first + 1] << 32));
                Check((long)reader.GetMethod("Read")!.Invoke(null, [value, way])! == expected,
                    "CLR reads both chosen adjacent fields and preserves a captured selection: " + capture + "/" + way);
            }
        }
        foreach (bool capture in new[] { false, true })
        {
            var f = new Fixture(); var s = new Scene(f); var output = new HBlock(); s.Hir.Blocks.Add(output);
            Set(s.Builder, "_cur", output); Set(s.Builder, "_block", s.Entry); Set(s.Builder, "_cfg", new Cfg(s.Function));
            TypeSig i4 = f.P(Il2CppTypeEnum.I4); HVar local = s.Hir.NewLocal(i4, "bounded");
            Node basis = s.Root(Sem("SVal", new HAddressOf(new HLocal(local) { Type = i4 }) { Type = f.Model.Sigs.ByRef(i4) }));
            if (capture) Invoke(s.Builder, "Materialize", basis);
            Node address = s.Node(s.Entry, Op.Add, VT.I64, basis, s.Constant(4));
            Node load = s.Node(s.Entry, Op.Load, VT.I32, address); load.Addr = 0x1010; f.Image.Instruction(load.Addr, 0xB9400000);
            object result = Invoke(s.Builder, "LoadSem", load)!;
            Check(result.GetType().Name == "SVal" && Get(result, "Expr") is HOpaque && s.Hir.Problems.Count > 0,
                "Local storage boundaries survive address capture: " + capture);
        }
        {
            var f = new Fixture(); var s = new Scene(f);
            Node stack = s.Root(Sem("SFrame", 0)); s.Function.Params[s.Function.Regs.StackPointer] = stack;
            ulong Zeros(Node node) => (ulong)Invoke(s.Builder, "AddressKnownZeros", node, new HashSet<Node>(), 0)!;
            Check((Zeros(stack) & 15) == 15, "AAPCS64 entry stack alignment supplies exactly its low known-zero bits");
            Node address = s.Node(s.Entry, Op.Or, VT.I64, stack, s.Constant(12));
            object resolved = s.Meaning(address);
            Check(resolved.GetType().Name == "SFrame" && (int)Get(resolved, "Offset") == 12,
                "Disjoint stack address OR recovers the original byte offset");
            Node arbitrary = s.Root(Sem("SVal", new HArg(0) { Type = f.Model.Sigs.ByRef(f.P(Il2CppTypeEnum.I4)) }));
            Check(Zeros(arbitrary) == 0, "Managed pointee alignment is not native address alignment");
            stack.Dead = true; Check(Zeros(stack) == 0, "Dead stack definitions carry no alignment proof");
            Node cycle = s.Phi(); cycle.In = [cycle];
            Check(Zeros(cycle) == 0, "A seedless phi cannot supply address bits");
        }
    }

    private static void ArrayMemoryParts()
    {
        (Fixture Fixture, TypeDef Payload) Model(bool managed = false)
        {
            var f = new Fixture();
            var payload = new TypeDef { Index = 50, Token = 0x02000002, Assembly = f.Assembly,
                Namespace = "Fixture", Name = "MemoryParts", Flags = 1 | TypeDef.SequentialLayout,
                IsValueType = true, Sizes = new RawTypeSizes(managed ? 40u : 32u, managed ? 24 : 16, 0, 0) };
            payload.Sig = f.Model.Sigs.TypeDef(payload);
            payload.Fields = Enumerable.Range(0, 4).Select(i => new FieldDef { Index = i, Token = 0x04000001U + (uint)i,
                DeclaringType = payload, Name = "Word" + i, Type = managed && i == 2 ? f.P(Il2CppTypeEnum.Object) : f.P(Il2CppTypeEnum.I4),
                Attrs = 6, Offset = managed && i == 3 ? 32 : 16 + i * 4 }).ToArray();
            f.Model.Types = [f.Owner, payload]; f.Model.Fields = payload.Fields; f.Assembly.Types.Add(payload);
            f.Method.ReturnType = f.P(Il2CppTypeEnum.I8);
            f.Method.Parameters = [new ParamDef { Position = 0, Name = "array", Type = f.Model.Sigs.SzArray(payload.Sig) }];
            return (f, payload);
        }
        foreach (int offset in new[] { 1, 2, 3, 6 })
        {
            var (f, payload) = Model(); var s = new Scene(f); var output = new HBlock { Id = 0 }; s.Hir.Blocks.Add(output);
            Set(s.Builder, "_cur", output); Set(s.Builder, "_block", s.Entry); Set(s.Builder, "_cfg", new Cfg(s.Function));
            Node array = s.Root(Sem("SVal", new HArg(0) { Type = f.Method.Parameters[0].Type }));
            Node address = s.Node(s.Entry, Op.Add, VT.I64, array, s.Constant(32 + offset));
            const long bits = 0x1122334455667788;
            Node store = s.Node(s.Entry, Op.Store, VT.None, address, s.Constant(bits)); store.Addr = 0x1010;
            f.Image.Instruction(store.Addr, 0xF9000000);
            Node load = s.Node(s.Entry, Op.Load, VT.I64, address); load.Addr = 0x1014;
            f.Image.Instruction(load.Addr, 0xF9400000);
            Set(s.Builder, "_node", store); Invoke(s.Builder, "EmitStore", store);
            Check(output.Statements is [HAssign { Target: HDeref { Unaligned: true } }],
                "Production cross-field array store uses one exact unaligned access at " + offset);
            Set(s.Builder, "_node", load); object read = Invoke(s.Builder, "LoadSem", load)!;
            Check(read.GetType().Name == "SVal" && Get(read, "Expr") is HDeref { Unaligned: true },
                "Production cross-field array read keeps its eight-byte width");
            output.Statements.Add(new HReturn((HExpr)Get(read, "Expr")));
            Check(s.Hir.Problems.Count == 0, "Proved unmanaged array memory needs no opaque operations");
            Type reader = f.Emit(s.Hir).MakeGenericType(typeof(int)); Type data = reader.Assembly.GetType("Fixture.MemoryParts", true)!;
            Array values = Array.CreateInstance(data, 2);
            byte[] before = Enumerable.Range(0, 16).Select(i => (byte)(0x80 + i)).ToArray();
            for (int entry = 0; entry < 2; entry++)
            {
                object value = Activator.CreateInstance(data)!;
                for (int word = 0; word < 4; word++) data.GetField("Word" + word)!.SetValue(value, BitConverter.ToInt32(before, word * 4));
                values.SetValue(value, entry);
            }
            Check((long)reader.GetMethod("Read")!.Invoke(null, [values])! == bits,
                "CLR executes an unaligned array element store and load at " + offset);
            byte[] expected = (byte[])before.Clone(); BitConverter.GetBytes(bits).CopyTo(expected, offset);
            for (int entry = 0; entry < 2; entry++)
            for (int word = 0; word < 4; word++)
                Check((int)data.GetField("Word" + word)!.GetValue(values.GetValue(entry))! ==
                    BitConverter.ToInt32(entry == 0 ? expected : before, word * 4),
                    "Every byte outside the scalar store, including adjacent array elements, remains unchanged");
        }
        foreach (string shape in new[] { "byref", "reference", "frame", "frame-overlap", "frame-conflict", "frame-outside" })
        {
            var (f, payload) = Model(); bool frame = shape.StartsWith("frame", StringComparison.Ordinal);
            TypeSig reference = f.Model.Sigs.ByRef(payload.Sig); f.Method.Parameters[0].Type = reference;
            var s = new Scene(f); var output = new HBlock { Id = 0 }; s.Hir.Blocks.Add(output);
            Set(s.Builder, "_cur", output); Set(s.Builder, "_block", s.Entry); Set(s.Builder, "_cfg", new Cfg(s.Function));
            var argument = new HArg(0) { Type = reference };
            Node basis = s.Root(frame ? Sem("SFrame", 0) : shape == "reference"
                ? Sem("SRef", new HDeref(argument) { Type = payload.Sig }, payload.Sig) : Sem("SVal", argument));
            if (frame)
            {
                s.Function.Params[s.Function.Regs.StackPointer] = basis;
                ((IDictionary)Get(s.Builder, "_frameTypes"))[0] = payload.Sig;
                if (shape == "frame-overlap") ((IDictionary)Get(s.Builder, "_frameTypes"))[4] = payload.Sig;
                if (shape == "frame-conflict") ((HashSet<int>)typeof(HirBuilder).GetProperty("FrameConflicts", All)!.GetValue(s.Builder)!).Add(8);
            }
            Node address = s.Node(s.Entry, Op.Add, VT.I64, basis, s.Constant(shape == "frame-outside" ? 14 : 2));
            const long bits = 0x1122334455667788;
            Node store = s.Node(s.Entry, Op.Store, VT.None, address, s.Constant(bits)); store.Addr = 0x1010;
            Node load = s.Node(s.Entry, Op.Load, VT.I64, address); load.Addr = 0x1014;
            f.Image.Instruction(store.Addr, 0xF9000000); f.Image.Instruction(load.Addr, 0xF9400000);
            if (shape.Contains('-'))
            {
                Type unknown = typeof(HirBuilder).GetNestedType("PUnknown", All)!;
                object original = Activator.CreateInstance(unknown, All, null, new object[] { "unproved frame storage" }, null)!;
                Check(ReferenceEquals(Invoke(s.Builder, "UnmanagedMemoryPart", load, original), original),
                    "Ambiguous or out-of-range frame storage keeps its rejection: " + shape);
                continue;
            }
            Set(s.Builder, "_node", store); Invoke(s.Builder, "EmitStore", store);
            Set(s.Builder, "_node", load); object read = Invoke(s.Builder, "LoadSem", load)!;
            Check(output.Statements is [HAssign { Target: HDeref { Unaligned: true } }] &&
                read.GetType().Name == "SVal" && Get(read, "Expr") is HDeref { Unaligned: true },
                "Typed storage uses one bounded unaligned scalar view: " + shape);
            output.Statements.Add(new HReturn((HExpr)Get(read, "Expr")));
            Check(s.Hir.Problems.Count == 0, "Typed storage proof is complete: " + shape);
            Type reader = f.Emit(s.Hir).MakeGenericType(typeof(int));
            Type data = reader.Assembly.GetType("Fixture.MemoryParts", true)!;
            object?[] arguments = [Activator.CreateInstance(data)];
            Check((long)reader.GetMethod("Read")!.Invoke(null, arguments)! == bits,
                "CLR executes the exact typed-storage scalar transfer: " + shape);
        }
        foreach (string shape in new[] { "managed", "cross-end", "dead", "acquire", "writeback", "barrier", "wrong-width", "outside-code" })
        {
            var (f, _) = Model(shape == "managed"); var s = new Scene(f);
            Node array = s.Root(Sem("SVal", new HArg(0) { Type = f.Method.Parameters[0].Type }));
            Node address = s.Node(s.Entry, Op.Add, VT.I64, array, s.Constant(32 + (shape == "cross-end" ? 12 : 2)));
            Node load = s.Node(s.Entry, Op.Load, VT.I64, address); load.Addr = shape == "outside-code" ? 0x1400UL : 0x1010UL;
            f.Image.Instruction(load.Addr, shape switch { "acquire" => 0xC8DFFC00u, "writeback" => 0xF8408C00u,
                "wrong-width" => 0xB9400000u, _ => 0xF9400000u });
            if (shape == "barrier") f.Image.Instruction(0x1020, 0xD5033BBF);
            if (shape == "dead") load.Dead = true;
            object original = Invoke(s.Builder, "ResolvePlace", address, 8)!;
            object result = Invoke(s.Builder, "UnmanagedMemoryPart", load, original)!;
            Check(ReferenceEquals(original, result) && result.GetType().Name is "PUnknown" or "PChunk",
                "Unproved array memory retains its original unresolved place: " + shape);
        }
    }

    private static void WideArrayReads()
    {
        foreach (bool lowOnly in new[] { false, true })
        foreach (var (kind, input) in new (Il2CppTypeEnum, Array)[]
        {
            (Il2CppTypeEnum.U1, new byte[] { 0x80, 2, 3, 4, 5, 6, 7, 0xff }),
            (Il2CppTypeEnum.I1, new sbyte[] { -128, 2, 3, 4, 5, 6, 7, -1 }),
            (Il2CppTypeEnum.U2, new ushort[] { 0x8000, 2, 3, 0xffff }),
            (Il2CppTypeEnum.I2, new short[] { -32768, 2, 3, -1 }),
            (Il2CppTypeEnum.Char, new char[] { '\u8000', '\u0002', '\u0003', '\uffff' }),
            (Il2CppTypeEnum.U4, new uint[] { 0x80000001, 0xffffffff }),
            (Il2CppTypeEnum.I4, new int[] { int.MinValue, -1 }),
            (Il2CppTypeEnum.R4, new float[] { BitConverter.UInt32BitsToSingle(0x80000000), BitConverter.UInt32BitsToSingle(0x7fc12345) })
        })
        {
            var f = new Fixture(); TypeSig element = f.P(kind); SzArraySig array = f.Model.Sigs.SzArray(element);
            f.Method.ReturnType = f.P(Il2CppTypeEnum.U8);
            f.Method.Parameters = [new ParamDef { Position = 0, Name = "array", Type = array }];
            var s = new Scene(f); s.Function.Blocks.Clear(); s.Function.Blocks.Add(s.Entry); s.Entry.Succs.Clear();
            Node parameter = s.Node(null, Op.Param, VT.I64); parameter.Imm = 0; s.Function.Params[0] = parameter;
            Node address = s.Node(s.Entry, Op.Add, VT.I64, parameter, s.Constant(32));
            Node load = s.Node(s.Entry, Op.Load, VT.I64, address); load.Addr = 0x1010;
            f.Image.Instruction(load.Addr, 0xF9400000);
            int size = f.Analysis.Layouts.SizeOf(element).Size;
            Node store = s.Node(s.Entry, Op.Store, VT.None, address, s.Constant(0, VTExtensions.IntOfBytes(size)));
            store.Addr = 0x1014;
            Node result = lowOnly ? s.Node(s.Entry, Op.ZExt, VT.I64,
                s.Node(s.Entry, Op.Trunc, VT.I32, load)) : load;
            s.Node(s.Entry, Op.Return, VT.None, result);
            var lifted = new LiftedMethod { Function = s.Function, Method = f.Method, ClassArguments = [f.Own],
                MethodArguments = [], Normalization = new NormalizeResult(), Abi = f.Analysis.Abi.For(f.Method, [f.Own], []) };
            var builder = new HirBuilder(f.Analysis, lifted);
            HMethod hir = builder.Build();
            Check(hir.Problems.Count == 0, "Wide primitive array recovery: " + kind + ": " + string.Join("; ", hir.Problems));
            object meaning = ((IDictionary)Get(builder, "_sem"))[load]!;
            Check(meaning.GetType().Name == "SParts", "Wide array load retains all primitive lanes: " + kind);
            var parts = ((IEnumerable)Get(meaning, "Parts")).Cast<object>().ToArray();
            Check(parts.Length == 8 / size && parts.All(part => part.GetType().GetProperty("Value")!.GetValue(part) is HLocal),
                "Every lane is saved at its native load, including a single-consumer load: " + kind);
            int statements = hir.Blocks.Sum(block => block.Statements.Count);
            Invoke(builder, "Materialize", load);
            Check(hir.Blocks.Sum(block => block.Statements.Count) == statements, "Parts snapshot is idempotent: " + kind);
            MethodInfo read = f.Emit(hir).MakeGenericType(typeof(int)).GetMethod("Read")!;
            byte[] bytes = new byte[8]; Buffer.BlockCopy(input, 0, bytes, 0, 8);
            ulong expected = BitConverter.ToUInt64(bytes);
            if (lowOnly) expected &= uint.MaxValue;
            Array values = (Array)input.Clone();
            Check((ulong)read.Invoke(null, [values])! == expected, "CLR preserves exact lanes across a later aliasing store: " + kind);
            byte[] after = new byte[8]; Buffer.BlockCopy(values, 0, after, 0, 8);
            Check(after.Take(size).All(value => value == 0) && after.Skip(size).SequenceEqual(bytes.Skip(size)),
                "Later scalar store changes only its original first element: " + kind);
            Array shortInput = Array.CreateInstance(input.GetType().GetElementType()!, input.Length - 1);
            Array.Copy(input, shortInput, shortInput.Length);
            byte[] originalShort = new byte[8 - size]; Buffer.BlockCopy(shortInput, 0, originalShort, 0, originalShort.Length);
            bool threw = false;
            try { read.Invoke(null, [shortInput]); }
            catch (TargetInvocationException error) { threw = error.InnerException is IndexOutOfRangeException; }
            byte[] currentShort = new byte[originalShort.Length]; Buffer.BlockCopy(shortInput, 0, currentShort, 0, currentShort.Length);
            Check(threw && originalShort.SequenceEqual(currentShort), "All wide lanes are read before the later store: " + kind);
            threw = false;
            try { read.Invoke(null, [null]); }
            catch (TargetInvocationException error) { threw = error.InnerException is NullReferenceException; }
            Check(threw, "Null observation remains at the array load: " + kind);
        }
        foreach (string shape in new[] { "boolean", "mutable-array", "mutable-index", "effectful-array", "late-unplanned" })
        {
            var f = new Fixture(); var s = new Scene(f); TypeSig scalar = f.P(shape == "boolean" ? Il2CppTypeEnum.Boolean : Il2CppTypeEnum.I4);
            SzArraySig array = f.Model.Sigs.SzArray(scalar);
            HExpr owner = new HArg(0) { Type = array }, index = new HConst(0L, f.P(Il2CppTypeEnum.I8));
            var field = new FieldDef { Name = "Mutable", DeclaringType = f.Owner,
                Type = shape == "mutable-index" ? index.Type! : array, Attrs = 6 | FieldDef.Static };
            if (shape == "mutable-array") owner = new HField { Field = field, Type = array };
            if (shape == "mutable-index") index = new HField { Field = field, Type = field.Type };
            if (shape == "effectful-array") owner = new HCall { Method = f.Other, Type = array };
            Node load = s.Node(s.Entry, Op.Load, VT.I64, s.Constant(0));
            if (shape == "late-unplanned") Set(s.Builder, "_building", true);
            object result = Invoke(s.Builder, "WideArrayRead", load,
                new HElement { Array = owner, Index = index, Type = scalar }, scalar,
                f.Analysis.Layouts.SizeOf(scalar).Size)!;
            Check(result.GetType().Name == "SVal" && Get(result, "Expr") is HOpaque && s.Hir.Problems.Count > 0,
                "Unproved wide array load retains an explicit diagnostic: " + shape);
        }
    }

    private static void ArrayAddresses()
    {
        var f = new Fixture(); TypeSig integer = f.P(Il2CppTypeEnum.I4), wide = f.P(Il2CppTypeEnum.I8);
        SzArraySig arrayType = f.Model.Sigs.SzArray(integer);
        f.Method.ReturnType = integer;
        f.Method.Parameters = [new ParamDef { Position = 0, Name = "first", Type = arrayType },
            new ParamDef { Position = 1, Name = "second", Type = arrayType },
            new ParamDef { Position = 2, Name = "index", Type = wide },
            new ParamDef { Position = 3, Name = "way", Type = f.P(Il2CppTypeEnum.Boolean) }];
        var s = new Scene(f); var meanings = (IDictionary)Get(s.Builder, "_sem");
        Node a = s.Root(Sem("SVal", new HArg(0) { Type = arrayType }));
        Node b = s.Root(Sem("SVal", new HArg(1) { Type = arrayType }));
        Node index = s.Root(Sem("SVal", new HArg(2) { Type = wide }));
        Node scaled = s.Node(s.Entry, Op.Mul, VT.I64, index, s.Constant(4));
        Node partial = s.Node(s.Left, Op.Add, VT.I64, a, scaled);
        Node left = s.Node(s.Left, Op.Add, VT.I64, partial, s.Constant(32));
        Node right = s.Node(s.Right, Op.Add, VT.I64, b, s.Constant(36));
        Node phi = s.Phi(left, right);
        s.Node(s.Entry, Op.Branch, VT.None, s.Constant(1, VT.I1));
        s.Node(s.Left, Op.Jump, VT.None); s.Node(s.Right, Op.Jump, VT.None);
        Set(s.Builder, "_cfg", new Cfg(s.Function));
        var entry = new HBlock { Id = 0 }; var l = new HBlock { Id = 1 }; var r = new HBlock { Id = 2 }; var join = new HBlock { Id = 3 };
        s.Hir.Blocks.AddRange([entry, l, r, join]);
        Set(s.Builder, "_cur", l); Set(s.Builder, "_block", s.Left);
        object initial = s.Meaning(partial);
        Check(initial.GetType().Name == "SArrayAddress" && l.Statements.Count == 0,
            "Array arithmetic before its header displacement does not form a managed element address");
        object leftMeaning = s.Meaning(left), rightMeaning = s.Meaning(right);
        Check(leftMeaning.GetType().Name == "SArrayAddress" && rightMeaning.GetType().Name == "SArrayAddress",
            "Both array addresses retain an ordinary owner and native index");
        Invoke(s.Builder, "Materialize", left);
        leftMeaning = s.Bound(left)!;
        Check(l.Statements.Count == 2 && Get(leftMeaning, "Array") is HLocal && Get(leftMeaning, "Index") is HLocal,
            "Deferred array materialization captures owner and index without reading an element");
        Invoke(s.Builder, "Materialize", left);
        Check(l.Statements.Count == 2, "Deferred array captures are idempotent");
        object capturedPlace = Invoke(s.Builder, "ResolvePlace", left, 4)!;
        Check(capturedPlace.GetType().GetProperty("Location")?.GetValue(capturedPlace) is HElement { Array: HLocal },
            "Address decomposition consumes the captured owner instead of expanding its old operands");
        l.Statements.Add(new HAssign(new HArg(0) { Type = arrayType }, new HConst(null, arrayType)));
        l.Statements.Add(new HAssign(new HArg(2) { Type = wide }, new HConst(-1L, wide)));
        s.Declare();
        ((HashSet<Node>)Get(s.Builder, "_phiRead")).Add(phi);
        Invoke(s.Builder, "RememberArrayAddressInput", phi, 0, leftMeaning);
        Invoke(s.Builder, "RememberArrayAddressInput", phi, 1, rightMeaning);
        Invoke(s.Builder, "RefineArrayAddressPhis");
        PropertyInfo plansProperty = typeof(HirBuilder).GetProperty("ArrayAddressPhis", All)!;
        object plans = plansProperty.GetValue(s.Builder)!;
        Check(((IDictionary)plans).Contains(phi), "A complete grounded diamond learns its array address plan");
        typeof(HirBuilder).GetProperty("KnownArrayAddressPhis", All)!.SetValue(s.Builder, plans);
        s.Declare();
        Check(s.Bound(phi)!.GetType().Name == "SArrayAddress", "The planned phi has separate array and index locals");
        var leftCopies = (List<HAssign>)Invoke(s.Builder, "PhiCopies", s.Left, s.Join)!;
        var rightCopies = (List<HAssign>)Invoke(s.Builder, "PhiCopies", s.Right, s.Join)!;
        Check(leftCopies.Count == 2 && rightCopies.Count == 2 &&
            leftCopies.Concat(rightCopies).All(copy => copy.Value is not HAddressOf and not HElement),
            "Phi edges copy ordinary values without introducing array checks");
        // The plan keeps the offset modulo the element size; each incoming copy carries whole elements.
        object location = Invoke(s.Builder, "ResolvePlace", phi, 4)!;
        Check(location.GetType().Name == "PLocation", "Actual consumption resolves the selected array element");
        HExpr read = (HExpr)location.GetType().GetProperty("Location")!.GetValue(location)!;
        Check(Invoke(s.Builder, "LocationOf", phi, integer) is HElement &&
            Invoke(s.Builder, "ValueFor", phi, f.Model.Sigs.ByRef(integer)) is HAddressOf,
            "By-reference consumers resolve the selected location at consumption");
        entry.Statements.Add(new HBranch(new HArg(3) { Type = f.P(Il2CppTypeEnum.Boolean) }, l, r));
        l.Statements.AddRange(leftCopies); l.Statements.Add(new HJump(join));
        r.Statements.AddRange(rightCopies); r.Statements.Add(new HJump(join));
        join.Statements.Add(new HReturn(read));
        Type emitted = f.Emit(s.Hir).MakeGenericType(typeof(int)); MethodInfo method = emitted.GetMethod("Read")!;
        Check((int)method.Invoke(null, [new[] { 10, 20, 30 }, new[] { 40, 50 }, 2L, true])! == 30,
            "CLR executes the selected dynamic array index");
        Check((int)method.Invoke(null, [null, new[] { 40, 50 }, long.MaxValue, false])! == 50,
            "An unselected null array and extreme index are not evaluated");
        foreach (long invalid in new[] { -1L, 3L, 1L << 32 })
        {
            bool threw = false;
            try { method.Invoke(null, [new[] { 10, 20, 30 }, new[] { 40, 50 }, invalid, true]); }
            catch (TargetInvocationException error) { threw = error.InnerException is IndexOutOfRangeException; }
            Check(threw, "Array consumption retains the full native index and bounds failure: " + invalid);
        }
        Node sameOwner = s.Node(s.Left, Op.Sub, VT.I64, left, partial);
        Check(s.Meaning(sameOwner).GetType().Name == "SVal", "Same parameter owner cancels in native byte subtraction");
        Node differentOwner = s.Node(s.Left, Op.Sub, VT.I64, left, right);
        Check(Invoke(s.Builder, "ArrayAddressArithmetic", differentOwner) == null,
            "Distinct array owners cannot be canceled");

        var nf = new Fixture();
        nf.Method.ReturnType = nf.P(Il2CppTypeEnum.I4);
        nf.Method.Parameters = f.Method.Parameters.Select(parameter => new ParamDef
        {
            Position = parameter.Position, Name = parameter.Name,
            Type = parameter.Position < 2 ? nf.Model.Sigs.SzArray(nf.P(Il2CppTypeEnum.I4))
                : nf.P(parameter.Position == 2 ? Il2CppTypeEnum.I8 : Il2CppTypeEnum.Boolean)
        }).ToArray();
        var native = new Scene(nf);
        Node Parameter(int slot)
        {
            Node value = native.Node(null, Op.Param, VT.I64); value.Imm = slot;
            native.Function.Params[slot] = value; return value;
        }
        Node first = Parameter(0), second = Parameter(1), position = Parameter(2), choose = Parameter(3);
        Node condition = native.Node(native.Entry, Op.CmpNe, VT.I1, choose, native.Constant(0));
        native.Node(native.Entry, Op.Branch, VT.None, condition);
        Node bytes = native.Node(native.Left, Op.Mul, VT.I64, position, native.Constant(4));
        Node addressBase = native.Node(native.Left, Op.Add, VT.I64, first, bytes);
        Node addressLeft = native.Node(native.Left, Op.Add, VT.I64, addressBase, native.Constant(32));
        native.Node(native.Left, Op.Jump, VT.None);
        Node addressRight = native.Node(native.Right, Op.Add, VT.I64, second, native.Constant(36));
        native.Node(native.Right, Op.Jump, VT.None);
        Node mergedAddress = native.Phi(addressLeft, addressRight);
        Node loaded = native.Node(native.Join, Op.Load, VT.I32, mergedAddress);
        native.Node(native.Join, Op.Return, VT.None, loaded);
        var lifted = new LiftedMethod { Function = native.Function, Method = nf.Method,
            ClassArguments = [nf.Own], MethodArguments = [], Normalization = new NormalizeResult(),
            Abi = nf.Analysis.Abi.For(nf.Method, [nf.Own], []) };
        FieldInfo ownParameters = typeof(HirBuilder).GetField("OwnParameters", All)!;
        object? previousParameters = ownParameters.GetValue(null);
        (HirBuilder Builder, HMethod Result) recovered;
        try
        {
            ownParameters.SetValue(null, new HashSet<GenericParam>(nf.Owner.GenericParameters));
            recovered = ((HirBuilder, HMethod))Invoke(new MethodPipeline(nf.Analysis), "BuildRounds", lifted, true)!;
        }
        finally { ownParameters.SetValue(null, previousParameters); }
        Check(recovered.Result.Problems.Count == 0, "Complete production build rounds resolve array phi: " +
            string.Join("; ", recovered.Result.Problems));
        Check(((IDictionary)Get(recovered.Builder, "_sem"))[mergedAddress]?.GetType().Name == "SArrayAddress",
            "Production build rounds retain the learned array plan");
        MethodInfo recoveredRead = nf.Emit(recovered.Result).MakeGenericType(typeof(int)).GetMethod("Read")!;
        foreach (bool chooseFirst in new[] { false, true })
            Check((int)recoveredRead.Invoke(null, [new[] { 10, 20, 30 }, new[] { 40, 50 }, 2L, chooseFirst])! ==
                (chooseFirst ? 30 : 50), "Recovered native diamond executes both CLR edges");

        // Mutated, incomplete, ungrounded and inconsistent plans never become proof.
        foreach (string bad in new[] { "missing", "misaligned", "dead", "width", "arity", "self-cycle" })
        {
            var g = new Scene(f); Set(g.Builder, "_cfg", new Cfg(g.Function));
            Node x = g.Node(g.Left, Op.Param, VT.I64), y = g.Node(g.Right, Op.Param, VT.I64);
            Node merged = g.Phi(x, y); ((HashSet<Node>)Get(g.Builder, "_phiRead")).Add(merged);
            Invoke(g.Builder, "RememberArrayAddressInput", merged, 0, leftMeaning);
            if (bad != "missing") Invoke(g.Builder, "RememberArrayAddressInput", merged, 1,
                bad == "misaligned" ? Sem("SArrayAddress", new HArg(1) { Type = arrayType }, arrayType,
                    new HConst(0L, wide), 33L, y, y) : rightMeaning);
            if (bad == "dead") merged.Dead = true;
            if (bad == "width") x.Type = VT.I32;
            if (bad == "arity") merged.In = [x];
            if (bad == "self-cycle") merged.In = [merged, merged];
            Invoke(g.Builder, "RefineArrayAddressPhis");
            Check(((IDictionary)plansProperty.GetValue(g.Builder)!).Count == 0, "Invalid array phi rejected: " + bad);
        }
    }

    private static void ReferenceSnapshots()
    {
        var f = new Fixture(); TypeSig integer = f.P(Il2CppTypeEnum.I4), arrayType = f.Model.Sigs.SzArray(integer);
        f.Method.ReturnType = integer;
        f.Method.Parameters = [new ParamDef { Position = 0, Name = "array", Type = arrayType },
            new ParamDef { Position = 1, Name = "index", Type = integer }];
        var counter = new FieldDef { Index = 0, Token = 0x04000001, DeclaringType = f.Owner,
            Name = "Observed", Type = integer, Attrs = 6 | FieldDef.Static, Offset = 0 };
        f.Owner.Fields = [counter]; f.Model.Fields = [counter];
        var scene = new Scene(f); var output = new HBlock { Id = 0 }; scene.Hir.Blocks.Add(output);
        Set(scene.Builder, "_cur", output); Set(scene.Builder, "_block", scene.Entry);
        Set(scene.Builder, "_cfg", new Cfg(scene.Function));
        var array = new HArg(0) { Type = arrayType }; var index = new HArg(1) { Type = integer };
        var original = new HElement { Array = array, Index = index, Type = integer };
        Node address = scene.Node(scene.Entry, Op.Add, VT.I64, scene.Constant(0), scene.Constant(32));
        var meanings = (IDictionary)Get(scene.Builder, "_sem"); meanings[address] = Sem("SRef", original, integer);
        Invoke(scene.Builder, "Materialize", address);
        object saved = meanings[address]!;
        var frozen = (HElement)saved.GetType().GetField("Location", All)!.GetValue(saved)!;
        Check(frozen.Array is HLocal && frozen.Index is HLocal && !ReferenceEquals(frozen, original),
            "Reference materialization captures array/index values without taking an early element address");
        Check(ReferenceEquals(original.Array, array) && ReferenceEquals(original.Index, index),
            "Freezing one address never mutates a shared cached expression");
        Check(output.Statements.Count == 2 && output.Statements.All(s => s is HAssign { Value: HArg }),
            "Address snapshot adds only ordinary value copies");
        Invoke(scene.Builder, "Materialize", address);
        Check(output.Statements.Count == 2, "Revisiting a captured address is idempotent");
        output.Statements.Add(new HAssign(array, new HConst(null, arrayType)));
        output.Statements.Add(new HAssign(index, new HConst(-1, integer)));
        HField Counter() => new() { Field = counter, DeclaringType = f.Model.Sigs.GenericInst(f.Owner, [f.Own]), Type = integer };
        output.Statements.Add(new HAssign(Counter(), new HBinary(HBinaryOp.Add, Counter(), new HConst(1, integer)) { Type = integer }));
        output.Statements.Add(new HReturn(frozen));
        Type type = f.Emit(scene.Hir).MakeGenericType(typeof(int));
        MethodInfo read = type.GetMethod("Read")!; FieldInfo observed = type.GetField("Observed")!;
        Check((int)read.Invoke(null, [new[] { 4, 5, 6 }, 1])! == 5,
            "CLR uses the original owner/index after both source arguments change");
        foreach (var (input, expected) in new (int[]?, Type)[] { (null, typeof(NullReferenceException)), ([], typeof(IndexOutOfRangeException)) })
        {
            bool threw = false;
            try { read.Invoke(null, [input, 0]); }
            catch (TargetInvocationException error) { threw = error.InnerException?.GetType() == expected; }
            Check(threw, "Original array access retains its exact exception: " + expected.Name);
        }
        Check((int)observed.GetValue(null)! == 3, "Null/bounds observations occur after the original intervening effect");

        var g = new Fixture(); var graph = new Scene(g); var body = new HBlock { Id = 0 }; graph.Hir.Blocks.Add(body);
        Set(graph.Builder, "_cur", body); Set(graph.Builder, "_block", graph.Entry);
        Set(graph.Builder, "_cfg", new Cfg(graph.Function));
        var semantics = (IDictionary)Get(graph.Builder, "_sem");
        var source = new HArg(0) { Type = g.P(Il2CppTypeEnum.I8) };
        Node load = graph.Node(graph.Entry, Op.Load, VT.I64, graph.Constant(0));
        Node child = graph.Node(graph.Entry, Op.Add, VT.I64, load, graph.Constant(4));
        Node sibling = graph.Node(graph.Right, Op.Add, VT.I64, graph.Constant(0), graph.Constant(4));
        semantics[load] = Sem("SVal", source);
        semantics[child] = Sem("SVal", source); semantics[sibling] = Sem("SVal", source);
        var positions = (IDictionary)Get(graph.Builder, "_position"); positions[load] = 0; positions[child] = 1;
        Invoke(graph.Builder, "Materialize", load);
        Check(body.Statements is [HAssign { Value: HArg }] &&
            graph.Bound(load)!.GetType().GetField("Expr", All)!.GetValue(graph.Bound(load)) is HLocal,
            "A cached native load of argument storage still receives a value snapshot");
        Check(graph.Bound(child)!.GetType().GetField("Expr", All)!.GetValue(graph.Bound(child)) is HLocal &&
            ReferenceEquals(graph.Bound(sibling)!.GetType().GetField("Expr", All)!.GetValue(graph.Bound(sibling)), source),
            "Only true dominated SSA descendants are rebound; independent shared expressions remain intact");
        Invoke(graph.Builder, "Materialize", load);
        Check(body.Statements.Count == 1, "Captured scalar values are not read again");

        var bad = new Fixture(); var invalid = new Scene(bad); var invalidBody = new HBlock { Id = 0 }; invalid.Hir.Blocks.Add(invalidBody);
        Set(invalid.Builder, "_cur", invalidBody); Set(invalid.Builder, "_block", invalid.Entry);
        Set(invalid.Builder, "_cfg", new Cfg(invalid.Function));
        Node pending = invalid.Node(invalid.Entry, Op.Add, VT.I64, invalid.Constant(0), invalid.Constant(4));
        var field = new FieldDef { DeclaringType = bad.Owner, Name = "Array", Type = arrayType, Attrs = 6 };
        var lateRead = new HField { Object = new HArg(0) { Type = bad.Owner.Sig }, Field = field, Type = arrayType };
        ((IDictionary)Get(invalid.Builder, "_sem"))[pending] = Sem("SRef",
            new HElement { Array = lateRead, Index = new HConst(0, integer), Type = integer }, integer);
        Invoke(invalid.Builder, "Materialize", pending);
        Check(invalidBody.Statements.Count == 0 && ((IDictionary)Get(invalid.Builder, "_heldProblems")).Contains(pending),
            "An unsaved memory read cannot be moved to an address snapshot and retains an explicit diagnostic");
    }

    private static void OriginalPadding()
    {
        var f = new Fixture(); TypeSig i4 = f.P(Il2CppTypeEnum.I4), i8 = f.P(Il2CppTypeEnum.I8);
        var payload = new TypeDef { Index = 40, Token = 0x02000002, Assembly = f.Assembly,
            Namespace = "Fixture", Name = "Padded", Flags = 1 | TypeDef.SequentialLayout,
            IsValueType = true, Sizes = new RawTypeSizes(32, 16, 0, 0) };
        payload.Sig = f.Model.Sigs.TypeDef(payload);
        payload.Fields = [new FieldDef { Index = 0, Token = 0x04000001, DeclaringType = payload,
            Name = "First", Type = i4, Attrs = 6, Offset = 16 },
            new FieldDef { Index = 1, Token = 0x04000002, DeclaringType = payload,
                Name = "Last", Type = i8, Attrs = 6, Offset = 24 }];
        f.Model.Types = [f.Owner, payload]; f.Model.Fields = payload.Fields; f.Assembly.Types.Add(payload);
        FieldDef[] original = payload.Fields;
        FieldDef field = OriginalPaddingFields.GetOrCreate(f.Model, f.Analysis.Layouts, payload.Sig, 4, 4)
            ?? throw new InvalidOperationException("Expected a certified padding field");
        Check(OriginalPaddingFields.TryGet(field, out var certificate) && certificate != null &&
            certificate.Validate(f.Analysis.Layouts), "Exact sequential alignment hole has a valid backing-field proof");
        Check(ReferenceEquals(original, payload.Fields) && payload.Fields.Length == 2,
            "Padding declaration does not add an original metadata field");
        Check(ReferenceEquals(field, OriginalPaddingFields.GetOrCreate(f.Model, f.Analysis.Layouts, payload.Sig, 4, 4)),
            "Repeated exact padding requests retain field identity");
        foreach (var (offset, size) in new[] { (0, 4), (6, 4), (4, 8), (-4, 4), (16, 4), (4, 2) })
            Check(OriginalPaddingFields.GetOrCreate(f.Model, f.Analysis.Layouts, payload.Sig, offset, size) == null,
                "Reject field overlap, invalid extent or conflicting padding identity: " + offset + "/" + size);
        TypeSig correct = field!.Type; field.Type = i8;
        Check(OriginalPaddingFields.TryGet(field, out var changed) && changed != null && !changed.Validate(f.Analysis.Layouts),
            "Mutating the backing field width invalidates its certificate"); field.Type = correct;
        int originalOffset = payload.Fields[1].Offset; payload.Fields[1].Offset = 28;
        Check(OriginalPaddingFields.GetOrCreate(f.Model, new LayoutCalculator(f.Model), payload.Sig, 4, 4) == null,
            "Recorded offsets must agree with sequential packing"); payload.Fields[1].Offset = originalOffset;

        var scene = new Scene(f); var block = new HBlock { Id = 0 }; scene.Hir.Blocks.Add(block);
        Set(scene.Builder, "_cur", block); Set(scene.Builder, "_block", scene.Entry);
        HVar local = scene.Hir.NewLocal(payload.Sig, "payload");
        var owner = new HLocal(local) { Type = payload.Sig };
        Node pointer = scene.Root(Sem("SRef", owner, payload.Sig));
        Node address = scene.Node(scene.Entry, Op.Add, VT.I64, pointer, scene.Constant(4));
        Node store = scene.Node(scene.Entry, Op.Store, VT.None, address, scene.Constant(0x12345678, VT.I32));
        Set(scene.Builder, "_node", store);
        Invoke(scene.Builder, "EmitStore", store);
        Check(block.Statements is [HAssign { Target: HField written }] && ReferenceEquals(written.Field, field),
            "Production scalar store preserves original padding bytes explicitly");
        block.Statements.Add(new HReturn(new HField { Object = owner, Field = field,
            DeclaringType = payload.Sig, Type = field.Type }));
        Type emitted = f.Emit(scene.Hir);
        Check((uint)emitted.MakeGenericType(typeof(int)).GetMethod("Read")!.Invoke(null, [false])! == 0x12345678U,
            "CLR executes the original padding write and reads the exact stored bits");
        Type emittedPayload = emitted.Assembly.GetType("Fixture.Padded", true)!;
        Check(System.Runtime.InteropServices.Marshal.SizeOf(emittedPayload) == 16 &&
            System.Runtime.InteropServices.Marshal.OffsetOf(emittedPayload, "First").ToInt64() == 0 &&
            System.Runtime.InteropServices.Marshal.OffsetOf(emittedPayload, "Last").ToInt64() == 8 &&
            System.Runtime.InteropServices.Marshal.OffsetOf(emittedPayload, field.Name).ToInt64() == 4,
            "Backing field preserves CLR size, alignment hole and every original field offset");
        Check(ReferenceEquals(original, payload.Fields), "Emission leaves original metadata unchanged");
    }

    private static void UnalignedMemory()
    {
        var f = new Fixture();
        TypeSig scalar = f.P(Il2CppTypeEnum.I8), native = f.P(Il2CppTypeEnum.I);
        f.Method.ReturnType = scalar;
        f.Method.Parameters[0].Type = native;
        var scene = new Scene(f);
        var address = new HConv(HConvKind.U, new HArg(0) { Type = native })
            { Type = f.Model.Sigs.Pointer(scalar) };
        var access = new HDeref(address) { Type = scalar, Unaligned = true };
        var copyType = typeof(HMethod).Assembly.GetType("Rewind.Analysis.Hir.HirCopy", true)!;
        var copy = (HDeref)copyType.GetMethod("Of", All, null, [typeof(HExpr), typeof(Func<HExpr, HExpr>)], null)!.Invoke(null, [access, null])!;
        Check(copy.Unaligned, "HIR copies retain the native alignment requirement");
        const long expected = 0x123456789abcdef;
        var block = new HBlock { Id = 0 };
        block.Statements.Add(new HAssign(copy, new HConst(expected, scalar)));
        block.Statements.Add(new HReturn(access)); scene.Hir.Blocks.Add(block);
        MethodInfo method = f.Emit(scene.Hir).MakeGenericType(typeof(int)).GetMethod("Read")!;
        byte[] il = method.GetMethodBody()!.GetILAsByteArray()!;
        int prefixes = 0;
        for (int i = 0; i + 3 < il.Length; i++)
            if (il[i] == 0xfe && il[i + 1] == 0x12 && il[i + 2] == 1 && il[i + 3] is 0x71 or 0x81) prefixes++;
        Check(prefixes == 2, "Production emitter prefixes both ldobj and stobj with unaligned.1");
        IntPtr memory = System.Runtime.InteropServices.Marshal.AllocHGlobal(32);
        try
        {
            byte[] bytes = new byte[32]; System.Runtime.InteropServices.Marshal.Copy(bytes, 0, memory, bytes.Length);
            Check((long)method.Invoke(null, [IntPtr.Add(memory, 3)])! == expected,
                "Emitted CLR reads back the exact unaligned eight-byte store");
            System.Runtime.InteropServices.Marshal.Copy(memory, bytes, 0, bytes.Length);
            Check(bytes.Take(3).Concat(bytes.Skip(11)).All(value => value == 0),
                "Unaligned store leaves every adjacent byte untouched");
        }
        finally { System.Runtime.InteropServices.Marshal.FreeHGlobal(memory); }
    }

    private static void IndexArithmetic()
    {
        var f = new Fixture(); var scene = new Scene(f);
        bool Multiple(Node node, long divisor, bool unsigned = false) =>
            (bool)Invoke(scene.Builder, "AlwaysMultiple", node, divisor, unsigned,
                new HashSet<(Node Node, long Divisor, bool Unsigned)>(), 0)!;
        Node Unary(Op op, VT type, Node input) => scene.Node(scene.Entry, op, type, input);
        Node Binary(Op op, Node left, Node right) => scene.Node(scene.Entry, op, left.Type, left, right);
        Node x32 = scene.Node(null, Op.Param, VT.I32);
        Node x64 = scene.Node(null, Op.Param, VT.I64);
        Node wrapped = Binary(Op.Mul, x32, scene.Constant(12, VT.I32));
        Check(!Multiple(wrapped, 3), "A wrapped 32-bit multiple of twelve need not remain divisible by three");
        Check(Multiple(wrapped, 4), "Power-of-two divisibility survives native wrapping");
        Node wide = Unary(Op.ZExt, VT.I64, x32);
        Node product = Binary(Op.Mul, wide, scene.Constant(12));
        Check(Multiple(product, 12), "A zero-extended 32-bit product fits the signed 64-bit domain");
        Check(!Multiple(Binary(Op.Mul, x64, scene.Constant(12)), 12),
            "An unbounded 64-bit product cannot cancel a nonbinary factor");
        Check(!Multiple(Unary(Op.Trunc, VT.I32, product), 3), "Truncation reintroduces native wrapping");
        Check(Multiple(Unary(Op.SExt, VT.I64, scene.Constant(-3, VT.I32)), 3), "Signed widening retains negative divisibility");
        Check(!Multiple(Unary(Op.ZExt, VT.I64, scene.Constant(-3, VT.I32)), 3), "Zero widening retains unsigned bits");
        Check(!Multiple(Unary(Op.SExt, VT.I64, scene.Constant(-3, VT.I32)), 3, true),
            "Unsigned interpretation must account for the full-width modulus");
        Node shifted = Binary(Op.ShrU, product, scene.Constant(2));
        Check(Multiple(shifted, 3, true), "Exact shift division requires all discarded low bits to be zero");
        Check(!Multiple(Binary(Op.ShrU, Binary(Op.Add, product, scene.Constant(4)), scene.Constant(3)), 3, true),
            "A shift with unproved discarded bits cannot establish a quotient");
        Node affine = Binary(Op.Add, wide, Binary(Op.Mul, wide, scene.Constant(2)));
        Check(Multiple(affine, 3), "Exact affine coefficients can combine the same bounded SSA value");
        Check(!Multiple(Binary(Op.Add, x64, Binary(Op.Mul, x64, scene.Constant(2))), 3),
            "Affine combination cannot erase intermediate wrapping");
        Node empty = scene.Phi();
        Check(!Multiple(empty, 4), "An empty phi supplies no proof");
        Node self = scene.Phi(); self.In = [self];
        Check(!Multiple(self, 4), "An ungrounded self-cycle supplies no proof");
        Node cycle = scene.Phi(); cycle.In = [Binary(Op.Add, cycle, scene.Constant(4))];
        Check(!Multiple(cycle, 4), "A constant increment is not an initial seed");
        Node outer = scene.Phi(scene.Constant(4), cycle);
        Check(!Multiple(outer, 4), "An outer seed cannot ground an independent inner cycle");
        Node seeded = scene.Phi(); seeded.In = [scene.Constant(0), Binary(Op.Add, seeded, scene.Constant(4))];
        Check(Multiple(seeded, 4), "A genuinely seeded induction retains modulo-four divisibility");
        seeded.In[0] = scene.Constant(1);
        Check(!Multiple(seeded, 4), "Every initial value must satisfy the invariant");
        product.Dead = true;
        Check(!Multiple(product, 4), "Dead arithmetic cannot supply an index proof"); product.Dead = false;
        Node malformed = scene.Node(scene.Entry, Op.ZExt, VT.I64);
        Check(!Multiple(malformed, 4), "Malformed extension arity is rejected before traversal");

        var saved = scene.Hir.NewLocal(f.P(Il2CppTypeEnum.I8), "savedIndex");
        ((IDictionary)Get(scene.Builder, "_sem"))[product] = Sem("SVal", new HLocal(saved) { Type = saved.Type });
        HExpr? quotient = (HExpr?)Invoke(scene.Builder, "ScaledIndex", product, 1L, 12L);
        Check(quotient is HBinary { Op: HBinaryOp.Div, Left: HConv { Operand: HLocal local },
                Right: HConst { Value: long divisor } } && ReferenceEquals(local.Variable, saved) && divisor == 12,
            "Scaled indexing divides the original saved result without rereading its operands");
        Check(Invoke(scene.Builder, "ScaledIndex", product, 0L, 12L) == null,
            "A nonpositive scale is explicitly rejected");

        // Prove a native loop counter through its real predecessor/successor graph.
        var loop = new Scene(new Fixture());
        foreach (Block block in loop.Function.Blocks) { block.Preds.Clear(); block.Succs.Clear(); }
        Scene.Edge(loop.Entry, loop.Left); Scene.Edge(loop.Left, loop.Right);
        Scene.Edge(loop.Left, loop.Join); Scene.Edge(loop.Right, loop.Left);
        loop.Node(loop.Entry, Op.Jump, VT.None);
        Node phi = loop.Node(loop.Left, Op.Phi, VT.I64);
        Node condition = loop.Node(loop.Left, Op.CmpLtU, VT.I1, phi, loop.Constant(100));
        loop.Node(loop.Left, Op.Branch, VT.None, condition);
        Node next = loop.Node(loop.Right, Op.Add, VT.I64, phi, loop.Constant(1));
        loop.Node(loop.Right, Op.Jump, VT.None);
        loop.Node(loop.Join, Op.Return, VT.None);
        phi.In = [loop.Constant(0), next];
        Set(loop.Builder, "_cfg", new Cfg(loop.Function));
        Node offset = loop.Node(null, Op.Mul, VT.I64, phi, loop.Constant(12));
        bool LoopMultiple() => (bool)Invoke(loop.Builder, "AlwaysMultiple", offset, 12L, false,
            new HashSet<(Node Node, long Divisor, bool Unsigned)>(), 0)!;
        Check(LoopMultiple(), "A complete guarded induction bounds the original counter before multiplication");
        condition.Dead = true;
        Check(!LoopMultiple(), "A dead loop comparison cannot establish the counter range"); condition.Dead = false;
        loop.Right.Preds.Clear();
        Check(!LoopMultiple(), "Missing reverse CFG edges invalidate the loop proof");
        loop.Right.Preds.Add(loop.Left);
        phi.In[0] = loop.Constant(long.MaxValue);
        Check(!LoopMultiple(), "The first counter visit is included in the range proof");
    }

    private static void PointerParts()
    {
        var f = new Fixture(); var scene = new Scene(f);
        TypeSig i4 = f.P(Il2CppTypeEnum.I4);
        var triple = new TypeDef { Index = 30, Assembly = f.Assembly, Name = "Triple", Flags = 1,
            IsValueType = true, Sizes = new RawTypeSizes(28, 12, 0, 0) };
        triple.Sig = f.Model.Sigs.TypeDef(triple);
        triple.Fields = Enumerable.Range(0, 3).Select(i => new FieldDef { DeclaringType = triple,
            Name = "Value" + i, Type = i4, Attrs = 6, Offset = 16 + i * 4 }).ToArray();
        TypeSig pointerType = f.Model.Sigs.Pointer(triple.Sig);
        Node pointer = scene.Root(Sem("SVal", new HArg(0) { Type = pointerType }));
        Node Address(long offset) => scene.Node(scene.Entry, Op.Add, VT.I64, pointer, scene.Constant(offset));
        object Resolve(Node address, int width) => Invoke(scene.Builder, "ResolvePlace", address, width)!;
        HExpr Location(object place) => (HExpr)place.GetType().GetProperty("Location", All)!.GetValue(place)!;
        Check(Location(Resolve(Address(4), 4)) is HField exact && ReferenceEquals(exact.Field, triple.Fields[1]),
            "Exact scalar field retains the main field projection");
        foreach (long offset in new long[] { 0, 2, 8, 10, -2, (1L << 32) + 2 })
        {
            object place = Resolve(Address(offset), 8);
            Check(Location(place) is HDeref { Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 }, Unaligned: true },
                "Cross-field pointer access retains exactly eight bytes at offset " + offset);
        }
        Check(Location(Resolve(Address(-8), 4)) is HField previous && ReferenceEquals(previous.Field, triple.Fields[1]),
            "Negative displacement identifies the field in the preceding element");
        Node index = scene.Root(Sem("SVal", new HArg(1) { Type = f.P(Il2CppTypeEnum.I8) }));
        Node indexed = scene.Node(scene.Entry, Op.Add, VT.I64, pointer,
            scene.Node(scene.Entry, Op.Mul, VT.I64, index, scene.Constant(5)));
        HExpr scalar = Location(Resolve(indexed, 4));
        Check(scalar is HDeref { Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 }, Unaligned: true },
            "A byte stride that crosses elements remains one scalar access");
        int occurrences = 0;
        void Visit(HExpr expression)
        {
            if (expression is HArg { Index: 1 }) occurrences++;
            switch (expression)
            {
                case HDeref d: Visit(d.Pointer); break;
                case HConv c: Visit(c.Operand); break;
                case HBinary b: Visit(b.Left); Visit(b.Right); break;
            }
        }
        Visit(scalar);
        Check(occurrences == 1, "The scalar address evaluates the original index once");
        var managed = new TypeDef { Index = 31, Assembly = f.Assembly, Name = "ManagedPayload", Flags = 1,
            IsValueType = true, Sizes = new RawTypeSizes(32, 16, 0, 0) };
        managed.Sig = f.Model.Sigs.TypeDef(managed);
        managed.Fields = [new FieldDef { DeclaringType = managed, Name = "Reference", Attrs = 6,
            Type = f.P(Il2CppTypeEnum.Object), Offset = 16 }];
        Node unsafePointer = scene.Root(Sem("SVal", new HArg(2) { Type = f.Model.Sigs.Pointer(managed.Sig) }));
        Node partial = scene.Node(scene.Entry, Op.Add, VT.I64, unsafePointer, scene.Constant(2));
        Check(Resolve(partial, 4).GetType().Name == "PUnknown",
            "A partial pointer access cannot reinterpret managed reference storage");
    }

    private static void RuntimeFieldWrites()
    {
        const string bufferName = "_Z40il2cpp_codegen_write_instance_field_dataPvP9FieldInfoS_j";
        const string integerName = "_Z40il2cpp_codegen_write_instance_field_dataIiEvPvP9FieldInfoNSt6__ndk111common_typeIJT_EE4typeE";
        var f = new Fixture(); var scene = new Scene(f);
        var output = new HBlock { Id = 0 }; scene.Hir.Blocks.Add(output);
        Set(scene.Builder, "_cur", output); Set(scene.Builder, "_block", scene.Entry);
        TypeSig type = f.P(Il2CppTypeEnum.I4), owner = f.Model.Sigs.GenericInst(f.Owner, [type]);
        var definition = new FieldDef { DeclaringType = f.Owner, Name = "Value", Type = f.Own, Attrs = 6, Offset = 16 };
        var receiver = new HArg(0) { Type = owner };
        var field = new HField { Field = definition, Object = receiver, DeclaringType = owner, Type = type };
        Node instance = scene.Root(Sem("SVal", receiver));
        Node metadata = scene.Root(Sem("SFieldInfo", definition, owner));
        HVar payload = scene.Hir.NewLocal(type, "payload");
        Node pointer = scene.Root(Sem("SRef", new HLocal(payload) { Type = type }, type));
        Node size = scene.Constant(4, VT.I32);
        Node call = scene.Node(scene.Entry, Op.Call, VT.None, instance, metadata, pointer, size);
        call.Addr = 0x1180;
        call.Aux = new CallInfo { Target = 0x1800, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
            new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] };
        var helper = new Rewind.Analysis.Runtime.HelperInfo(Rewind.Analysis.Runtime.HelperKind.WriteInstanceFieldData,
            4, false, false, bufferName);
        f.Analysis.Helpers.Add(0x1800, helper);
        void RefreshCallContext()
        {
            Set(scene.Builder, "_cfg", new Cfg(scene.Function));
            var uses = (Dictionary<Node, List<Node>>)Get(scene.Builder, "_uses"); uses.Clear();
            foreach (var (node, readers) in Rewind.Analysis.Passes.DeadCode.Uses(scene.Function)) uses[node] = readers;
            var positions = (IDictionary)Get(scene.Builder, "_position");
            foreach (Block block in scene.Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
        }
        bool Buffer()
        {
            RefreshCallContext();
            return (bool)Invoke(scene.Builder, "TryEmitRuntimeFieldBufferWrite", call, helper, field)!;
        }
        Check(Buffer() && output.Statements.Last() is HAssign { Value: HLocal value } && ReferenceEquals(value.Variable, payload),
            "Buffer overload reads the payload rather than assigning its address");
        Invoke(scene.Builder, "EmitHelperCall", call, helper, false);
        Check(output.Statements.Count == 2 && scene.Hir.Problems.Count == 0,
            "Production helper dispatch selects the buffer overload");
        int before = output.Statements.Count;
        size.Imm = 8;
        Check(!Buffer(), "Buffer extent must equal the complete field size"); size.Imm = 4;
        call.In[2] = scene.Root(Sem("SVal", new HConst(42, type)));
        Check(!Buffer(), "A scalar value is not a typed buffer address");
        call.In[2] = scene.Root(Sem("SFrame", -256));
        Check(!Buffer() && !((IDictionary)Get(scene.Builder, "_frameTypes")).Contains(-256),
            "Unknown source storage cannot inherit the field's type");
        call.In[2] = pointer;
        definition.Attrs |= FieldDef.Static;
        Check(!Buffer(), "Instance helper cannot write a static field"); definition.Attrs = 6 | FieldDef.InitOnly;
        Check(!Buffer(), "Readonly field write outside its constructor is rejected"); definition.Attrs = 6;
        var slots = ((CallInfo)call.Aux).Slots;
        slots[3] = new(ArgSlotKind.IntReg, 2);
        Check(!Buffer(), "Duplicate physical registers cannot supply the buffer extent");
        slots[3] = new(ArgSlotKind.IntReg, 3);
        pointer.Dead = true;
        Check(!Buffer(), "A dead source address cannot establish payload identity"); pointer.Dead = false;
        Check(output.Statements.Count == before, "Rejected buffer contracts emit no assignment");

        var integer = helper with { Name = integerName };
        f.Analysis.Helpers.Add(0x1840, integer);
        call.Aux = new CallInfo { Target = 0x1840, Slots = slots };
        Node scalar = scene.Root(Sem("SVal", new HConst(42, type))); scalar.Type = VT.I32;
        call.In = [instance, metadata, scalar, scene.Constant(0)];
        bool Integer()
        {
            RefreshCallContext();
            return (bool)Invoke(scene.Builder, "TryEmitRuntimeFieldIntValue", call, integer, field)!;
        }
        Check(Integer(), "Exact integer template writes its scalar argument");
        before = output.Statements.Count;
        call.In[2] = pointer;
        Check(!Integer(), "A source address cannot acquire scalar meaning");
        call.In[2] = scalar;
        Check(!(bool)Invoke(scene.Builder, "TryEmitRuntimeFieldIntValue", call, helper, field)!,
            "Buffer signature cannot use the integer-template proof");
        Check(output.Statements.Count == before, "Rejected scalar contracts emit no assignment");
    }

    private static void RuntimeSizedMemory()
    {
        var f = new Fixture(); var scene = new Scene(f);
        var output = new HBlock { Id = 0 }; scene.Hir.Blocks.Add(output);
        Set(scene.Builder, "_cur", output); Set(scene.Builder, "_block", scene.Entry);
        TypeSig type = f.P(Il2CppTypeEnum.I4);
        Node klass = scene.Root(Sem("SKlass", type));
        Node address = scene.Node(scene.Entry, Op.Add, VT.I64, klass, scene.Constant(f.Analysis.Klass.StackSlotSize));
        Node size = scene.Node(scene.Entry, Op.Load, VT.I32, address); size.Addr = 0x1180;
        f.Image.Instruction(size.Addr, 0xb9400000u | (uint)f.Analysis.Klass.StackSlotSize / 4 << 10);
        Node wide = scene.Node(scene.Entry, Op.ZExt, VT.I64, size);
        HVar destination = scene.Hir.NewLocal(type, "destination"), source = scene.Hir.NewLocal(type, "source");
        Node to = scene.Root(Sem("SRef", new HLocal(destination) { Type = type }, type));
        Node from = scene.Root(Sem("SRef", new HLocal(source) { Type = type }, type));
        Node call = scene.Node(scene.Entry, Op.Call, VT.None, to, from, wide);
        call.Addr = 0x1190; call.Aux = new CallInfo { Intrinsic = "memcpy" };
        bool Emit() => (bool)Invoke(scene.Builder, "TryEmitBlockOp", call)!;
        Check(Emit() && output.Statements.Last() is HAssign { Target: HLocal left, Value: HLocal right } &&
            ReferenceEquals(left.Variable, destination) && ReferenceEquals(right.Variable, source),
            "Runtime sizeof copy becomes one complete typed assignment");
        call.In = [to, scene.Constant(0, VT.I32), wide];
        call.Aux = new CallInfo { Intrinsic = "memset1" };
        Check(Emit() && output.Statements.Last() is HAssign, "Runtime sizeof zero fill is a typed default assignment");
        int before = output.Statements.Count;
        call.In = [to, scene.Constant(1, VT.I32), wide];
        Check(!Emit(), "Nonzero runtime fill cannot become default");
        call.Aux = new CallInfo { Intrinsic = "memcpy" };
        Node unknown = scene.Root(Sem("SFrame", -128));
        call.In = [to, unknown, wide];
        Check(!Emit() && !((IDictionary)Get(scene.Builder, "_frameTypes")).Contains(-128),
            "Unknown source frame bytes do not acquire the destination type");
        Node mismatch = scene.Root(Sem("SRef", new HConst(0L, f.P(Il2CppTypeEnum.I8)), f.P(Il2CppTypeEnum.I8)));
        call.In = [to, mismatch, wide];
        Check(!Emit(), "Differently typed complete source is rejected");
        call.In = [to, from, wide];
        f.Image.Instruction(size.Addr, 0x88dffc00); // ldar w0,[x0]
        Check(!Emit(), "Acquire size load cannot be erased as immutable metadata");
        f.Image.Instruction(size.Addr, 0xb9400000u | (uint)f.Analysis.Klass.StackSlotSize / 4 << 10);
        size.Dead = true;
        Check(!Emit(), "Dead size read cannot prove a later copy");
        size.Dead = false;
        from.Type = VT.I32;
        Check(!Emit(), "Truncated source pointer is rejected");
        from.Type = VT.I64;
        Check(output.Statements.Count == before, "Rejected copies and fills emit no assignments");
        Node signed = scene.Node(scene.Entry, Op.SExt, VT.I64, size);
        Check(ReferenceEquals(Invoke(scene.Builder, "RuntimeSizeOf", signed), type),
            "A closed positive layout permits signed size widening");
        FieldInfo own = typeof(HirBuilder).GetField("OwnParameters", All)!;
        object? previous = own.GetValue(null);
        try
        {
            own.SetValue(null, new HashSet<GenericParam>(f.Owner.GenericParameters));
            ((IDictionary)Get(scene.Builder, "_sem"))[klass] = Sem("SKlass", f.Own);
            Check(ReferenceEquals(Invoke(scene.Builder, "RuntimeSizeOf", wide), f.Own),
                "Unsigned size widening preserves reified T");
            Check(Invoke(scene.Builder, "RuntimeSizeOf", signed) == null,
                "Unconstrained T does not prove a positive signed size");
            Node positive = scene.Node(scene.Entry, Op.CmpLtS, VT.I1, scene.Constant(0, VT.I32), size);
            scene.Node(scene.Entry, Op.Branch, VT.None, positive);
            Node guarded = scene.Node(scene.Left, Op.SExt, VT.I64, size);
            Node joined = scene.Node(scene.Join, Op.SExt, VT.I64, size);
            Set(scene.Builder, "_cfg", new Cfg(scene.Function));
            Check(ReferenceEquals(Invoke(scene.Builder, "RuntimeSizeOf", guarded), f.Own),
                "A dominating strictly-positive edge proves signed generic size");
            Check(Invoke(scene.Builder, "RuntimeSizeOf", joined) == null,
                "A join reachable from the non-positive edge cannot inherit the proof");
            positive.Dead = true;
            Check(Invoke(scene.Builder, "RuntimeSizeOf", guarded) == null, "A dead comparison supplies no range proof");
            f.Owner.GenericParameters[0].Flags = GenericParam.ReferenceTypeConstraint;
            Check(ReferenceEquals(Invoke(scene.Builder, "RuntimeSizeOf", signed), f.Own),
                "Reference-constrained T has a positive pointer-sized slot");
        }
        finally { f.Owner.GenericParameters[0].Flags = 0; own.SetValue(null, previous); }
    }

    private static void RuntimeTypeQueries()
    {
        const ulong start = 0x1800, contextAddress = 0x1880, initialize = 0x18c0, export = 0x1900, fromType = 0x1940;
        var f = new Fixture();
        int bitflags = f.Analysis.Klass.Bitflags;
        static uint Branch(ulong at, ulong target, bool link = true) =>
            (link ? 0x94000000u : 0x14000000u) | ((uint)((long)target - (long)at) >> 2 & 0x03ffffffu);
        uint[] words =
        [
            0xa9bf4ffe, 0xf9402000, Branch(start + 8, contextAddress), 0xf9400408, 0xf9400508,
            0xf9400100, 0xb9400808, 0x37f80068, 0x52800020, 0x14000009,
            0x52800021, Branch(start + 44, fromType), 0x91000013u | (uint)bitflags << 10,
            0x79400268, 0x37000068, Branch(start + 60, initialize), 0x79400268, 0x53051500,
            0xa8c14ffe, 0xd65f03c0
        ];
        for (int i = 0; i < words.Length; i++) f.Image.Instruction(start + (ulong)i * 4, words[i]);
        f.Image.Instruction(contextAddress, 0x91002000); f.Image.Instruction(contextAddress + 4, 0xd65f03c0);
        f.Image.Instruction(export, 0x52800021); f.Image.Instruction(export + 4, Branch(export + 4, fromType, false));
        f.Image.Exports.Add("il2cpp_class_from_type", export);
        f.Image.FunctionTable.Add(new FunctionRange(start, start + 80, 0));
        var context = new ModelCodeContext(f.Model);
        Rewind.Analysis.Runtime.RuntimeHelpers Helpers()
        {
            var helpers = new Rewind.Analysis.Runtime.RuntimeHelpers();
            helpers.Add(initialize, new(Rewind.Analysis.Runtime.HelperKind.ClassInitSlow, 1, false, true, "fixture class init"));
            return helpers;
        }
        bool Recognize() => Rewind.Analysis.Runtime.Arm64RuntimeTypeQueries.Identify(f.Model, context, Helpers()) == 1;
        Check(Recognize(), "Complete reference query is anchored by exported type conversion and class initialization");
        for (int i = 0; i < words.Length; i++)
        {
            f.Image.Instruction(start + (ulong)i * 4, 0xd503201f); // nop cannot replace any instruction
            Check(!Recognize(), "Every query instruction is required: " + i);
            f.Image.Instruction(start + (ulong)i * 4, words[i]);
        }
        f.Image.Instruction(contextAddress, 0x91004000);
        Check(!Recognize(), "Wrong generic-context offset is rejected");
        f.Image.Instruction(contextAddress, 0x91002000);
        f.Image.Instruction(export, 0x52800001);
        Check(!Recognize(), "Export must pass throwOnError=true");
        f.Image.Instruction(export, 0x52800021);
        var missingInit = new Rewind.Analysis.Runtime.RuntimeHelpers();
        Check(Rewind.Analysis.Runtime.Arm64RuntimeTypeQueries.Identify(f.Model, context, missingInit) == 0,
            "Unproved initializer cannot establish query semantics");
        f.Image.FunctionTable.Add(new FunctionRange(start + 40, start + 80, 0));
        Check(Rewind.Analysis.Runtime.Arm64RuntimeTypeQueries.Identify(f.Model, new ModelCodeContext(f.Model), Helpers()) == 0,
            "An intervening function start rejects the body");

        f.Method.ReturnType = f.P(Il2CppTypeEnum.Boolean);
        var scene = new Scene(f);
        var output = new HBlock { Id = 0 }; scene.Hir.Blocks.Add(output);
        Set(scene.Builder, "_cur", output); Set(scene.Builder, "_block", scene.Entry);
        var objectType = new TypeDef { Index = 20, Assembly = f.Assembly, Namespace = "System", Name = "Object" };
        objectType.Sig = f.Model.Sigs.TypeDef(objectType);
        Set(scene.Builder, "_object", objectType.Sig);
        var owner = new TypeDef { Index = 21, Assembly = f.Assembly, Namespace = "System.Runtime.CompilerServices", Name = "RuntimeHelpers" };
        owner.Sig = f.Model.Sigs.TypeDef(owner);
        var query = new MethodDef { DeclaringType = owner, Name = "IsReferenceOrContainsReferences",
            Flags = 6 | MethodDef.Static, ReturnType = f.P(Il2CppTypeEnum.Boolean) };
        query.GenericParameters = [new GenericParam { Position = 0, Name = "T", IsMethodParameter = true, OwnerMethod = query }];
        owner.Methods = [query];
        ((IDictionary)Get(f.Model, "_typesByName"))[owner.FullName] = owner;
        f.Other.GenericParameters = [new GenericParam { Position = 0, Name = "U", IsMethodParameter = true, OwnerMethod = f.Other }];
        Node Descriptor(TypeSig type) => scene.Root(Sem("SMethod", f.Other,
            new MethodInst { Method = f.Other, ClassArguments = [f.Own], MethodArguments = [type] }));
        Node descriptor = Descriptor(f.P(Il2CppTypeEnum.I4));
        Node call = scene.Node(scene.Entry, Op.TailCall, VT.None, descriptor);
        call.Aux = new CallInfo { Target = start, Slots = [new(ArgSlotKind.IntReg, 0)] };
        var helper = Rewind.Analysis.Runtime.RuntimeHelpers.Classify("il2cpp_codegen_is_reference_or_contains_references")
            ?? throw new InvalidOperationException("Reference query helper classification missing");
        bool Emit() => (bool)Invoke(scene.Builder, "EmitReferenceTypeQuery", call, helper, true)!;
        Check(Emit(), "Exact descriptor lowers to canonical generic query");
        Check(output.Statements.Last() is HReturn { Value: HCall invocation } && ReferenceEquals(invocation.Method, query) &&
            invocation.MethodArguments is [var argument] && ReferenceEquals(argument, f.P(Il2CppTypeEnum.I4)),
            "The queried method argument survives in the managed call");
        FieldInfo own = typeof(HirBuilder).GetField("OwnParameters", All)!;
        object? previous = own.GetValue(null);
        try
        {
            own.SetValue(null, new HashSet<GenericParam>(f.Owner.GenericParameters));
            call.In = [Descriptor(f.Own)];
            Check(Emit(), "Reified own T is passed to the managed query without guessing a layout");
            f.Owner.GenericParameters[0].Flags = 0x20;
            Check(!Emit(), "An own parameter allowing ref structs cannot be used as the query argument");
        }
        finally { f.Owner.GenericParameters[0].Flags = 0; own.SetValue(null, previous); }
        int before = output.Statements.Count;
        foreach (TypeSig type in new TypeSig[] { f.P(Il2CppTypeEnum.Void), f.P(Il2CppTypeEnum.TypedByRef),
            f.Model.Sigs.Pointer(f.P(Il2CppTypeEnum.I4)), f.Model.Sigs.ByRef(f.P(Il2CppTypeEnum.I4)), f.Owner.Sig,
            new GenericInstSig(f.Owner, []), f.Own })
        {
            call.In = [Descriptor(type)];
            Check(!Emit(), "Invalid or unowned generic query type rejected: " + type);
        }
        call.In = [descriptor];
        query.GenericParameters[0].Flags = 8;
        Check(!Emit(), "A constrained lookalike is not the canonical query");
        query.GenericParameters[0].Flags = 0;
        owner.Methods = [query, query];
        Check(!Emit(), "Ambiguous canonical methods are rejected");
        owner.Methods = [query];
        call.Aux = new CallInfo { Target = start, Slots = [new(ArgSlotKind.IntReg, 1)] };
        Check(!Emit(), "Wrong physical descriptor register is rejected");
        Check(output.Statements.Count == before, "Rejected queries emit no partial statements");
    }

    private static void Scaling()
    {
        var f = new Fixture();
        f.Method.ReturnType = f.P(Il2CppTypeEnum.R4);
        f.Method.Parameters =
        [
            new ParamDef { Name = "value", Position = 0, Type = f.P(Il2CppTypeEnum.R4) },
            new ParamDef { Name = "exponent", Position = 1, Type = f.P(Il2CppTypeEnum.I4) }
        ];
        var scene = new Scene(f);
        var block = new HBlock { Id = 0 };
        scene.Hir.Blocks.Add(block);
        Set(scene.Builder, "_cur", block); Set(scene.Builder, "_block", scene.Entry);
        Node value = scene.Root(Sem("SVal", new HArg(0) { Type = f.P(Il2CppTypeEnum.R4) }));
        value.Type = VT.I32;
        Node power = scene.Root(Sem("SVal", new HArg(1) { Type = f.P(Il2CppTypeEnum.I4) }));
        Node call = scene.Node(scene.Entry, Op.TailCall, VT.None, value, power);
        call.Addr = 0x1100;
        call.Aux = new CallInfo { Target = 0x1800,
            Slots = [new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.IntReg, 0)] };
        var helper = Rewind.Analysis.Runtime.RuntimeHelpers.Classify("ldexpf")
            ?? throw new InvalidOperationException("ldexpf helper missing");
        Check(helper.Kind == Rewind.Analysis.Runtime.HelperKind.ScaleB && helper.FloatArgs == 1 && helper.IntArgs == 1,
            "Binary scaling has mixed float/integer parameters");
        f.Analysis.Helpers.Add(0x1800, helper);
        CallShape shape = f.Analysis.ShapeOf(0x1800) ?? throw new InvalidOperationException("Scaling call shape missing");
        Check(shape.Returns == CallReturn.Float && shape.Slots != null &&
            shape.Slots.Contains(new(ArgSlotKind.FloatReg, 0)) && shape.Slots.Contains(new(ArgSlotKind.IntReg, 0)),
            "AAPCS64 uses independent s0/x0 argument banks and a float result");
        Check((bool)Invoke(scene.Builder, "EmitScaleB", call, helper, true)!, "Scaling tail call is recovered");
        Check(scene.Hir.Problems.Count == 0, "Scaling recovery has no opaque gaps");
        MethodInfo emitted = f.Emit(scene.Hir).MakeGenericType(typeof(object)).GetMethod("Read")!;
        uint[] inputs = [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000,
            0x3f800000, 0xbf800000, 0x3f800001, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00001];
        int[] powers = [int.MinValue, -1075, -1023, -1022, -150, -149, -148, -127, -126, -1, 0, 1, 127, 128, 1023, 1024, int.MaxValue];
        foreach (uint bits in inputs)
            foreach (int exponent in powers)
            {
                float x = BitConverter.UInt32BitsToSingle(bits);
                float actual = (float)emitted.Invoke(null, [x, exponent])!;
                float expected = MathF.ScaleB(x, exponent);
                Check(float.IsNaN(expected) ? float.IsNaN(actual) :
                    BitConverter.SingleToUInt32Bits(actual) == BitConverter.SingleToUInt32Bits(expected),
                    $"Emitted binary scaling bits for 0x{bits:X8}, exponent {exponent}");
            }
        int before = block.Statements.Count;
        Check(!(bool)Invoke(scene.Builder, "EmitScaleB", call, helper with { IsDouble = true }, true)! &&
            !(bool)Invoke(scene.Builder, "EmitScaleB", call, helper with { NoReturn = true }, true)!,
            "Incompatible helper contracts are rejected");
        call.In = [power];
        Check(!(bool)Invoke(scene.Builder, "EmitScaleB", call, helper, true)! && block.Statements.Count == before,
            "Missing arguments are rejected before emitting partial statements");
    }


    private static void ConstantFixedBuffers()
    {
        foreach (bool dynamic in new[] { false, true })
        foreach (int offset in new[] { 0, 4, 8, 12 })
        {
            var f = new Fixture();
            var scalar = f.P(Il2CppTypeEnum.U4);
            var buffer = new TypeDef { Index = 40, Token = 0x02000002, Assembly = f.Assembly,
                Namespace = "Fixture", Name = "<Bits>e__FixedBuffer", IsValueType = true, ClassSizeIsDefault = false,
                Flags = 1 | TypeDef.SequentialLayout, Sizes = new RawTypeSizes(32, 16, 0, 0) };
            buffer.Sig = f.Model.Sigs.TypeDef(buffer);
            var element = new FieldDef { Index = 0, Token = 0x04000001, Name = "FixedElementField",
                DeclaringType = buffer, Type = scalar, Attrs = 6, Offset = 16 };
            buffer.Fields = [element];
            var payload = new TypeDef { Index = 41, Token = 0x02000003, Assembly = f.Assembly,
                Namespace = "Fixture", Name = "Buffered", IsValueType = true,
                Flags = 1 | TypeDef.SequentialLayout, Sizes = new RawTypeSizes(32, 16, 0, 0) };
            payload.Sig = f.Model.Sigs.TypeDef(payload);
            var bits = new FieldDef { Index = 1, Token = 0x04000002, Name = "Bits",
                DeclaringType = payload, Type = buffer.Sig, Attrs = 6, Offset = 16 };
            payload.Fields = [bits];
            f.Model.Types = [f.Owner, buffer, payload]; f.Model.Fields = [element, bits];
            f.Assembly.Types.AddRange([buffer, payload]);
            f.Method.ReturnType = scalar;
            var reference = f.Model.Sigs.ByRef(payload.Sig);
            f.Method.Parameters[0].Type = reference;
            f.Method.Parameters = [f.Method.Parameters[0], new ParamDef { Position = 1, Name = "index", Type = f.P(Il2CppTypeEnum.I4) }];
            var scene = new Scene(f);
            Node indexNode = scene.Root(Sem("SVal", new HArg(1) { Type = f.P(Il2CppTypeEnum.I4) }));
            indexNode.Type = VT.I32;
            var owner = new HDeref(new HArg(0) { Type = reference }) { Type = payload.Sig };
            Type parts = typeof(HirBuilder).GetNestedType("AddressParts", All)!;
            object Address(long displacement, long scale = -1, Node? index = null) =>
                Activator.CreateInstance(parts, All & ~BindingFlags.Static, null,
                    [null, null, displacement, index, scale], null)!;
            object? Place(long displacement, int size, long scale = -1) =>
                Invoke(scene.Builder, "FixedBufferPlace", owner, payload.Sig, Address(displacement, scale), size);
            object found = (dynamic
                ? Invoke(scene.Builder, "FixedBufferPlace", owner, payload.Sig, Address(offset, 4, indexNode), 4)
                : Place(offset, 4)) ?? throw new InvalidOperationException("Fixed-buffer address was rejected");
            var expression = (HExpr)found.GetType().GetProperty("Location", All)!.GetValue(found)!;
            Check(expression is HDeref && expression.Type?.Key == scalar.Key,
                "Constant displacement retains the fixed-buffer scalar memory read: " + offset);
            Check(Place(offset, 8) == null && Place(offset + 1, 4) == null &&
                Place(-4, 4) == null && Place(0x100000000, 4) == null,
                "Wrong width, unaligned, negative and overflowing displacements are rejected");
            foreach (long scale in new long[] { 0, 1, 4 })
                Check(Place(offset, 4, scale) != null, "An absent dynamic term does not consume its unused scale");
            scene.Hir.Blocks.Add(new HBlock { Id = 0, Statements = [new HReturn(expression)] });
            Type emitted = f.Emit(scene.Hir).MakeGenericType(typeof(int));
            Type data = emitted.Assembly.GetType("Fixture.Buffered", true)!;
            IntPtr bytes = System.Runtime.InteropServices.Marshal.AllocHGlobal(16);
            try
            {
                for (int i = 0; i < 4; i++)
                    System.Runtime.InteropServices.Marshal.WriteInt32(bytes, i * 4, unchecked((int)(0x87654320U + (uint)i)));
                object value = System.Runtime.InteropServices.Marshal.PtrToStructure(bytes, data)!;
                int index = dynamic ? 3 - offset / 4 : 0;
                uint actual = (uint)emitted.GetMethod("Read")!.Invoke(null, [value, index])!;
                Check(System.Runtime.InteropServices.Marshal.SizeOf(data) == 16 &&
                    System.Runtime.InteropServices.Marshal.SizeOf(emitted.Assembly.GetType("Fixture.<Bits>e__FixedBuffer", true)!) == 16,
                    "Explicit fixed-buffer layout carries all four elements into the executing CLR");
                Check(actual == 0x87654320U + (uint)(offset / 4 + index),
                    $"Actual CLR reads the selected native buffer word: offset={offset}, dynamic={dynamic}, index={index}");
            }
            finally { System.Runtime.InteropServices.Marshal.FreeHGlobal(bytes); }
        }
    }

    private static void StructPartsFieldSets()
    {
        foreach (string shape in new[] { "padding-replaces-field", "foreign-identity", "complete", "extra-padding" })
        {
            var f = new Fixture(); var scalar = f.P(Il2CppTypeEnum.U4);
            var payload = new TypeDef { Index = 40, Token = 0x02000002, Assembly = f.Assembly,
                Namespace = "Fixture", Name = "Parts", IsValueType = true,
                Flags = 1 | TypeDef.SequentialLayout, Sizes = new RawTypeSizes(32, 16, 0, 0) };
            payload.Sig = f.Model.Sigs.TypeDef(payload);
            FieldDef Field(string name, int index) => new() { Index = index, Token = 0x04000001U + (uint)index,
                Name = name, DeclaringType = payload, Type = scalar, Attrs = 6 | FieldDef.InitOnly, Offset = 16 + index * 4 };
            var a = Field("A", 0); var b = Field("B", 1); var c = Field("C", 2);
            payload.Fields = [a, b, c];
            var padding = Field("__rewind_native_padding_000C_u4", 3);
            var alias = Field("C", 2);
            var source = new HArg(1) { Type = payload.Sig };
            var reference = f.Model.Sigs.ByRef(payload.Sig);
            var target = new HDeref(new HArg(0) { Type = reference }) { Type = payload.Sig };
            HAssign Write(FieldDef field) => new(
                new HField { Object = target, Field = field, Type = scalar, DeclaringType = payload.Sig },
                new HField { Object = source, Field = field, Type = scalar, DeclaringType = payload.Sig });
            FieldDef[] written = shape switch
            {
                "padding-replaces-field" => [a, b, padding],
                "foreign-identity" => [a, b, alias],
                "complete" => [a, b, c],
                "extra-padding" => [a, b, c, padding],
                _ => throw new InvalidOperationException(shape)
            };
            var block = new HBlock { Id = 0, Statements = written.Select(x => (HStmt)Write(x)).ToList() };
            HStmt[] original = block.Statements.ToArray();
            var body = new HMethod { Method = f.Method, Blocks = [block] };
            Type pass = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.StructFromParts", true)!;
            pass.GetMethod("Run", All)!.Invoke(null, [body, f.Analysis, new MethodPipeline(f.Analysis)]);
            if (shape == "complete")
                Check(block.Statements is [HAssign { Target: HDeref, Value: HArg { Index: 1 } }],
                    "A complete original field set still folds into its exact whole-struct copy");
            else
                Check(block.Statements.SequenceEqual(original),
                    "An incomplete or extra field set preserves every original store without folding: " + shape);
        }
    }

    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Use --group metadata-merge-clr|metadata-merge-boundaries|runtime-fields|runtime-static-fields|runtime-type-queries|runtime-sized-memory|runtime-field-writes|pointer-parts|index-arithmetic|unaligned-memory|original-padding|reference-snapshots|array-addresses|wide-array-reads|array-memory-parts|reference-bytes|reference-merges|reference-truth|scaling|constant-fixed-buffers|struct-parts-field-sets|all --report path");
        }
        var groups = new Dictionary<string, Action> { ["metadata-merge-clr"] = Clr, ["metadata-merge-boundaries"] = Boundaries, ["runtime-fields"] = RuntimeFields, ["runtime-static-fields"] = RuntimeStaticFields, ["runtime-type-queries"] = RuntimeTypeQueries, ["runtime-sized-memory"] = RuntimeSizedMemory, ["runtime-field-writes"] = RuntimeFieldWrites, ["pointer-parts"] = PointerParts, ["index-arithmetic"] = IndexArithmetic, ["unaligned-memory"] = UnalignedMemory, ["original-padding"] = OriginalPadding, ["reference-snapshots"] = ReferenceSnapshots, ["array-addresses"] = ArrayAddresses, ["wide-array-reads"] = WideArrayReads, ["array-memory-parts"] = ArrayMemoryParts, ["reference-bytes"] = ReferenceBytes, ["reference-merges"] = ReferenceMerges, ["reference-truth"] = ReferenceTruth, ["scaling"] = Scaling, ["constant-fixed-buffers"] = ConstantFixedBuffers, ["struct-parts-field-sets"] = StructPartsFieldSets };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception error) { failed.Add(name + ": " + error.Message); Console.Error.WriteLine(error); }
        }
        string json = JsonSerializer.Serialize(new { suite = "metadata-merge", group, assertions, passed, failed,
            fixture_sha256 = Hash(typeof(Program).Assembly.Location), analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location), output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "Exact metadata merges and field identities; emitted CLR generic sizeof and binary scaling; complete ARM64 reference-query bodies and canonical managed generic arguments; rejection of unknown identity and invalid ABI or ordered/partial reads.",
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
