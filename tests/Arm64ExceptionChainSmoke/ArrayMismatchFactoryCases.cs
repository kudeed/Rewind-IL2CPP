using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ArrayMismatchFactoryCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private const ulong Target = 0x1F2DA10, Factory = 0x1F06CD4;
    private static int _checks, _positive, _negative, _hir, _clr;
    private static void Check(bool value, string reason)
    { if (!value) throw new InvalidOperationException(reason); _checks++; }

    internal static void Run()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "array-mismatch-native.json")));
        var image = new Image(json.RootElement);
        Helpers helpers = Identify(image);
        Check(helpers.At(Target) is { Kind: HelperKind.GetArrayTypeMismatchException, IntArgs: 0,
            ReturnsValue: true, NoReturn: false, ArrayMismatchFactoryCallerProof: true },
            "complete original no-message factory and B-only alias registered");
        Check(new ProgramAnalysis(Fixture.EmptyModel(image), helpers).ShapeOf(Target) is
            { Count: 0, Returns: CallReturn.Unknown }, "registration keeps unknown physical result lanes");
        _positive++;

        void Mutant(string label, ulong at, uint word)
        {
            uint original = image.FixtureWord(at); image.WriteWord(at, word);
            Check(Identify(image).At(Target) == null, label);
            image.WriteWord(at, original); _negative++;
        }
        for (int i = 0; i < 9; i++)
            Mutant("every original factory instruction is bound " + i, Factory + (ulong)i * 4, 0);
        Mutant("null message must not come from an input register", Factory + 24, 0xAA0003E3);
        Mutant("default constructor path cannot skip object initialization", 0x1F063B8, 0xD503201F);
        Mutant("null message branch must skip conversion", 0x1F0646C, 0xD503201F);
        Mutant("empty view must have zero length", 0x1F064A8, 0xAA0003E9);
        Mutant("empty view must not write a message", 0x1F063C0, 0xD503201F);
        Mutant("public factory must be an exact tail alias", 0x1F029D4, 0xD65F03C0);
        Mutant("public corlib must resolve same getter", 0x1F02430, 0xD65F03C0);
        Mutant("public object initializer is independently anchored", 0x1F02DC4, 0xD65F03C0);
        Mutant("native allocator must match exported allocator", 0x1F02D78, 0);
        image.Extent(Factory, 40); Check(Identify(image).At(Target) == null, "longer FDE is not a factory prefix"); _negative++; image.Extent(Factory, 36);
        image.Extent(Factory, 32); Check(Identify(image).At(Target) == null, "truncated factory rejected"); _negative++; image.Extent(Factory, 36);
        image.Extent(Target, 8); Check(Identify(image).At(Target) == null, "alias must be a complete single branch"); _negative++; image.Extent(Target, 4);
        image.FunctionTable.Add(new FunctionRange(Factory, Factory + 32, 0));
        Check(Identify(image).At(Target) == null, "conflicting native extents rejected"); _negative++;
        image.FunctionTable.RemoveAt(image.FunctionTable.Count - 1);
        image.Symbols[Factory + 4] = "interior";
        Check(Identify(image).At(Target) == null, "interior known entry rejected"); _negative++; image.Symbols.Remove(Factory + 4);
        image.Sections.Add(new ImageSection("writable-alias", Factory + 1, 1, SectionFlags.Read | SectionFlags.Write));
        Check(Identify(image).At(Target) == null, "writable executable overlap rejected"); _negative++; image.Sections.RemoveAt(image.Sections.Count - 1);
        image.Sections.Add(new ImageSection("writable-text", 0xD1FF6C, 1, SectionFlags.Read | SectionFlags.Write));
        Check(Identify(image).At(Target) == null, "mutable exception name rejected"); _negative++; image.Sections.RemoveAt(image.Sections.Count - 1);
        byte oldName = image.ReadByte(0xD1FF6C); image.WriteByte(0xD1FF6C, (byte)'X');
        Check(Identify(image).At(Target) == null, "different exception type rejected"); _negative++; image.WriteByte(0xD1FF6C, oldName);
        Check(Arm64ArrayMismatchFactoryShape.Add(image, a => a == Factory, new Helpers()) == 0,
            "managed code cannot supply native factory proof"); _negative++;

        using var emitted = new Emitted();
        foreach (string mode in new[] { "return", "throw", "unused", "before", "shared", "throw-after" })
        {
            var f = new Fixture(image, helpers, mode);
            HMethod h = f.Build(); _hir++;
            Check(Expressions(h).OfType<HNewObject>().Count() == 1, mode + " exactly one constructor at the factory");
            Check(!Expressions(h).OfType<HOpaque>().Any() && h.UnidentifiedNativeCalls.Count == 0,
                mode + " only fully proved factory disappears");
            HStmt[] allocations = h.Blocks.SelectMany(b => b.Statements).Where(s =>
                s is HAssign { Value: HNewObject } or HEval { Expression: HNewObject }).ToArray();
            Check(allocations.Length == 1 && allocations[0].Address == f.FactoryNode.Addr,
                mode + " exactly one allocation remains at its original instruction");
            Check(mode == "unused" ? allocations[0] is HEval : allocations[0] is HAssign,
                mode + " unused allocation remains an effect; used allocation retains its local");
            if (mode == "throw")
            {
                Check(f.FactoryNode.Block!.Nodes.Contains(f.FactoryNode), "normalization keeps factory's caller obligation");
                object?[] parameters = [f.FactoryNode.Block, null, null];
                object? classification = typeof(Normalizer).GetMethod("ClassifyThrowBlock", Private)!
                    .Invoke(new Normalizer(f.Analysis), parameters);
                Check(classification is ThrowKind.None, "factory kind alone cannot remove an array-check throw block");
            }
            emitted.Add(mode, f, h); _positive++;
        }

        foreach (string mode in new[] { "live-x1", "live-fp", "noncontiguous-x0", "duplicate-x0", "direct-result",
            "captured-input", "missing-ctor", "private-ctor", "static-ctor", "virtual-ctor", "abstract-ctor",
            "wrong-return", "duplicate-ctor", "foreign-owner", "generic-owner", "interface-owner", "abstract-owner", "tail" })
        {
            var f = new Fixture(image, helpers, mode); HMethod h = f.Build(); _hir++;
            Check(!Expressions(h).OfType<HNewObject>().Any(), mode + " never invents a constructor");
            Check(Expressions(h).OfType<HOpaque>().Count(x => x.Text == "native_0x1F2DA10") == 1,
                mode + " retains exactly one native effect");
            Check(h.UnidentifiedNativeCalls.Count == 1 &&
                h.Problems.Contains("call to unidentified native function 0x1F2DA10"),
                mode + " keeps original native observation and diagnostic");
            if (mode is "live-x1" or "live-fp")
            {
                string marker = mode == "live-x1" ? "unknown_call_return_x1" : "unknown_call_return_" + CallResult.FloatLane0;
                Check(Expressions(h).OfType<HOpaque>().Any(x => x.Text == marker), mode + " live physical lane remains explicit");
                Check(h.Blocks.SelectMany(b => b.Statements).OfType<HReturn>().Single().Value is HLocal,
                    mode + " marker has a real data consumer");
            }
            _negative++;
        }
        _clr = emitted.Run();
        Console.WriteLine($"ARM64_ARRAY_MISMATCH_FACTORY_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative} hir={_hir} clr={_clr}");
    }

    private static Helpers Identify(Image image)
    { var h = new Helpers(); Arm64ArrayMismatchFactoryShape.Add(image, _ => false, h); return h; }

    private static IEnumerable<HExpr> Expressions(HMethod h) => h.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } v } => Walk(v), HThrow { Exception: { } v } => Walk(v),
        HBranch b => Walk(b.Condition), _ => []
    });
    private static IEnumerable<HExpr> Walk(HExpr e)
    {
        yield return e;
        IEnumerable<HExpr> children = e switch
        {
            HCall c => (c.This == null ? [] : new[] { c.This }).Concat(c.Arguments),
            HNewObject n => n.Arguments, HOpaque o => o.Operands, HConv c => [c.Operand],
            HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image(JsonElement data)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = 0xD00000; Memory = new byte[0x1F69000 - 0xD00000];
            foreach (JsonElement f in data.GetProperty("functions").EnumerateArray())
            {
                ulong at = f.GetProperty("address").GetUInt64();
                byte[] bytes = Convert.FromHexString(f.GetProperty("bytes").GetString()!);
                Check(bytes.Length == f.GetProperty("length").GetInt32() &&
                    Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == f.GetProperty("sha256").GetString(),
                    "native complete-body fixture hash");
                bytes.CopyTo(Memory, checked((int)(at - MemoryBase)));
                FunctionTable.Add(new FunctionRange(at, at + (ulong)bytes.Length, 0));
                Sections.Add(new ImageSection("native", at, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
            }
            foreach (JsonElement text in data.GetProperty("texts").EnumerateArray())
            {
                ulong at = text.GetProperty("address").GetUInt64();
                byte[] bytes = Convert.FromHexString(text.GetProperty("bytes").GetString()!);
                bytes.CopyTo(Memory, checked((int)(at - MemoryBase)));
                Sections.Add(new ImageSection("literal", at, (ulong)bytes.Length, SectionFlags.Read));
            }
            foreach (JsonProperty p in data.GetProperty("exports").EnumerateObject()) Exports[p.Name] = p.Value.GetUInt64();
        }
        internal uint FixtureWord(ulong at) => BinaryPrimitives.ReadUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4));
        internal void WriteWord(ulong at, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4), word);
        internal byte ReadByte(ulong at) => Memory[checked((int)(at - MemoryBase))];
        internal void WriteByte(ulong at, byte value) => Memory[checked((int)(at - MemoryBase))] = value;
        internal void Extent(ulong at, int bytes)
        { int i = FunctionTable.FindIndex(x => x.Start == at); FunctionTable[i] = FunctionTable[i] with { End = at + (ulong)bytes }; }
    }

    private sealed class Fixture
    {
        internal readonly Il2CppModel Model;
        internal readonly ProgramAnalysis Analysis;
        internal readonly TypeDef ObjectRoot, ExceptionRoot, SystemExceptionRoot, ExceptionType, Owner;
        internal readonly MethodDef Caller, Constructor, Before, Observe, Throwing;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1200 };
        internal readonly Node FactoryNode;
        private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x1200 };
        private readonly string _mode;
        internal Fixture(Image image, Helpers helpers, string mode)
        {
            _mode = mode; Model = EmptyModel(image);
            TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object), nothing = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            TypeSig i64 = Model.Sigs.Primitive(Il2CppTypeEnum.I8), i32 = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            var core = new AssemblyModel { Name = "System.Private.CoreLib" };
            TypeDef Type(string name, int index, TypeSig? parent)
            {
                var t = new TypeDef { Index = index, Namespace = "System", Name = name,
                    Assembly = core, Flags = 1, BaseType = parent, Sizes = new RawTypeSizes(16, 16, 0, 0) };
                t.Sig = Model.Sigs.TypeDef(t); return t;
            }
            ObjectRoot = Type("Object", 1, null); ExceptionRoot = Type("Exception", 2, obj);
            SystemExceptionRoot = Type("SystemException", 3, ExceptionRoot.Sig);
            ExceptionType = Type("ArrayTypeMismatchException", 4, SystemExceptionRoot.Sig);
            Owner = new TypeDef { Index = 5, Namespace = "Fixture", Name = "Probe", Assembly = new AssemblyModel { Name = "FactoryFixture" }, Flags = 1, BaseType = obj };
            Owner.Sig = Model.Sigs.TypeDef(Owner);
            Constructor = new MethodDef { Index = 1, Name = ".ctor", DeclaringType = ExceptionType, Flags = 0x1886, ReturnType = nothing };
            ExceptionType.Methods = mode == "missing-ctor" ? [] : [Constructor];
            if (mode == "private-ctor") Constructor.Flags = 0x1881;
            if (mode == "static-ctor") Constructor.Flags |= MethodDef.Static;
            if (mode == "virtual-ctor") Constructor.Flags |= MethodDef.Virtual;
            if (mode == "abstract-ctor") Constructor.Flags |= 0x400;
            if (mode == "wrong-return") Constructor.ReturnType = obj;
            if (mode == "duplicate-ctor") ExceptionType.Methods = [Constructor, new MethodDef { Index = 6, Name = ".ctor", DeclaringType = ExceptionType, Flags = 0x1886, ReturnType = nothing }];
            if (mode == "foreign-owner") ExceptionType.Assembly = new AssemblyModel { Name = "Game" };
            if (mode == "generic-owner") ExceptionType.GenericParameters = [new GenericParam { Name = "T", Position = 0 }];
            if (mode == "interface-owner") ExceptionType.Flags |= 0x20;
            if (mode == "abstract-owner") ExceptionType.Flags |= 0x80;
            bool raw = mode is "live-x1" or "noncontiguous-x0" or "duplicate-x0" or "direct-result" or "captured-input";
            Caller = new MethodDef { Index = 2, Name = "Probe", DeclaringType = Owner, Flags = MethodDef.Static | 6,
                ReturnType = mode is "unused" or "throw" ? nothing : mode == "live-fp" ? i32 : raw ? i64 : ExceptionType.Sig };
            Before = new MethodDef { Index = 3, Name = "Before", DeclaringType = Owner, Flags = MethodDef.Static | 6, ReturnType = nothing, Address = 0x2000 };
            Observe = new MethodDef { Index = 4, Name = "Observe", DeclaringType = Owner, Flags = MethodDef.Static | 6, ReturnType = nothing, Address = 0x2100,
                Parameters = [new ParamDef { Position = 0, Type = ExceptionType.Sig }] };
            Throwing = new MethodDef { Index = 5, Name = "Throwing", DeclaringType = Owner, Flags = MethodDef.Static | 6, ReturnType = nothing, Address = 0x2200 };
            Owner.Methods = [Caller, Before, Observe, Throwing];
            Model.Types = [ObjectRoot, ExceptionRoot, SystemExceptionRoot, ExceptionType, Owner];
            Model.Methods = [Constructor, Caller, Before, Observe, Throwing];
            foreach (MethodDef method in new[] { Before, Observe, Throwing }) Model.MethodsByAddress[method.Address] = [method];
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Model)!;
            foreach (TypeDef type in Model.Types) names[type.ReflectionName] = type;
            Analysis = new ProgramAnalysis(Model, helpers); Function.Blocks.Add(_block);
            if (mode == "before") Managed(Before);
            FactoryNode = Add(mode == "tail" ? Op.TailCall : Op.Call, mode == "direct-result" ? VT.I64 : VT.None,
                mode == "captured-input" ? [Constant(17)] : []);
            FactoryNode.Aux = new CallInfo { Target = Target,
                Slots = mode == "captured-input" ? [new(ArgSlotKind.IntReg, 0)] : [] };
            if (mode == "tail") return;
            if (mode == "noncontiguous-x0") Constant(19);
            Node value = Add(Op.Proj, mode == "live-fp" ? VT.I32 : VT.I64, FactoryNode);
            value.Imm = mode == "live-x1" ? CallResult.IntReturn2 : mode == "live-fp" ? CallResult.FloatLane0 : CallResult.IntReturn;
            if (mode == "shared") Managed(Observe, value);
            if (mode == "throw-after") Managed(Throwing);
            if (mode == "throw")
            {
                helpers.Add(0x5000, new HelperInfo(HelperKind.Throw, 2, true, false, "existing no-return throw"));
                Node thrown = Add(Op.Call, VT.None, value, Constant(0));
                thrown.Aux = new CallInfo { Target = 0x5000, NoReturn = true, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
                Add(Op.Unreachable, VT.None); return;
            }
            if (mode == "duplicate-x0")
            {
                Node second = Add(Op.Proj, VT.I64, FactoryNode); second.Imm = CallResult.IntReturn;
                value = Add(Op.Add, VT.I64, value, second);
            }
            Add(Op.Return, VT.None, mode == "unused" ? [] : [mode == "direct-result" ? FactoryNode : value]);
        }
        private void Managed(MethodDef method, params Node[] arguments)
        {
            Node metadata = Constant(0);
            Node call = Add(Op.Call, VT.None, arguments.Append(metadata).ToArray());
            call.Aux = new CallInfo { Target = method.Address,
                Slots = Enumerable.Range(0, arguments.Length + 1).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
        }
        private Node Add(Op op, VT type, params Node[] inputs)
        { Node n = Function.NewNode(op, type, _block, inputs); n.Addr = 0x1000 + (ulong)_block.Nodes.Count * 4; _block.Nodes.Add(n); return n; }
        private Node Constant(long value) { Node n = Add(Op.Const, VT.I64); n.Imm = value; return n; }
        internal HMethod Build()
        {
            NormalizeResult normalized = _mode == "throw" ? new Normalizer(Analysis).Run(Function) : new NormalizeResult();
            return new HirBuilder(Analysis, new LiftedMethod { Method = Caller, Abi = Analysis.Abi.For(Caller, [], []),
                Function = Function, Normalization = normalized }).Build();
        }
        internal static Il2CppModel EmptyModel(NativeImage image)
        {
            var metadata = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
            var binary = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
            return new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
                (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        }
    }

    private sealed class Emitted : IDisposable
    {
        private readonly AssemblyDefinition _assembly;
        private readonly AssemblyDefinition _core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        private readonly Dictionary<string, string> _names = [];
        internal Emitted()
        {
            string name = "ArrayMismatchFactory_" + Guid.NewGuid().ToString("N");
            _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        }
        internal void Add(string mode, Fixture f, HMethod h)
        {
            ModuleDefinition module = _assembly.MainModule;
            var type = new TypeDefinition("Fixture", "Case" + _names.Count, Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
            module.Types.Add(type); _names[mode] = type.FullName;
            var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
            var seen = new FieldDefinition("Seen", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Object);
            type.Fields.Add(calls); type.Fields.Add(seen);
            var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
                mode is "throw" or "unused" ? module.TypeSystem.Void : module.ImportReference(typeof(ArrayTypeMismatchException)));
            type.Methods.Add(method);
            var emitter = new AssemblyEmitter(f.Model);
            var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
            types[f.Owner] = type; types[f.ObjectRoot] = _core.MainModule.GetType("System.Object");
            types[f.ExceptionRoot] = _core.MainModule.GetType("System.Exception");
            types[f.SystemExceptionRoot] = _core.MainModule.GetType("System.SystemException");
            types[f.ExceptionType] = _core.MainModule.GetType("System.ArrayTypeMismatchException");
            var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!;
            methods[f.Caller] = method;
            methods[f.Constructor] = types[f.ExceptionType].Methods.Single(m => m.IsConstructor && !m.IsStatic && m.Parameters.Count == 0);
            foreach (MethodDef model in new[] { f.Before, f.Observe, f.Throwing })
            {
                var m = new MethodDefinition(model.Name, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
                type.Methods.Add(m); methods[model] = m;
                if (ReferenceEquals(model, f.Observe)) m.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(ArrayTypeMismatchException))));
                ILProcessor il = m.Body.GetILProcessor();
                il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
                if (ReferenceEquals(model, f.Observe)) { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Stsfld, seen); }
                if (ReferenceEquals(model, f.Throwing)) { il.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!)); il.Emit(OpCodes.Throw); }
                else il.Emit(OpCodes.Ret);
            }
            string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, h);
            Check(error == null, mode + " production IL emission: " + error);
            Instruction[] instructions = method.Body.Instructions.ToArray();
            int allocation = Array.FindIndex(instructions, i => i.OpCode.Code == Code.Newobj);
            Check(allocation >= 0 && instructions.Count(i => i.OpCode.Code == Code.Newobj) == 1,
                mode + " one real default exception constructor in emitted IL");
            if (mode is "shared" or "throw-after")
                Check(allocation < Array.FindIndex(instructions, i => i.OpCode.Code == Code.Call), mode + " factory is not delayed past later effects");
            if (mode == "before")
                Check(Array.FindIndex(instructions, i => i.OpCode.Code == Code.Call) < allocation, "earlier effect remains before factory");
            if (mode == "throw")
                Check(instructions.Any(i => i.OpCode.Code == Code.Throw), "throw consumes constructed exception");
        }
        internal int Run()
        {
            using var stream = new MemoryStream(); _assembly.Write(stream);
            Assembly assembly = Assembly.Load(stream.ToArray()); int count = 0;
            foreach (var (mode, name) in _names)
            {
                Type type = assembly.GetType(name, true)!; MethodInfo method = type.GetMethod("Probe")!;
                if (mode is "throw" or "throw-after")
                {
                    try { method.Invoke(null, null); throw new Exception("expected exception missing: " + mode); }
                    catch (TargetInvocationException e) when (mode == "throw" ? e.InnerException is ArrayTypeMismatchException : e.InnerException is InvalidOperationException) { count++; }
                    continue;
                }
                object? value = method.Invoke(null, null); count++;
                if (mode == "unused") { Check(value == null, "unused factory still emits and returns void"); continue; }
                Check(value is ArrayTypeMismatchException exception && exception.Message == new ArrayTypeMismatchException().Message &&
                    exception.HResult == new ArrayTypeMismatchException().HResult, mode + " exact default exception state");
                if (mode == "shared")
                    Check(ReferenceEquals(value, type.GetField("Seen")!.GetValue(null)) &&
                        (int)type.GetField("Calls")!.GetValue(null)! == 1, "one constructed object shared with following consumer");
                if (mode == "before") Check((int)type.GetField("Calls")!.GetValue(null)! == 1, "earlier effect executed once");
                if (mode == "return")
                {
                    object? second = method.Invoke(null, null); count++;
                    Check(second is ArrayTypeMismatchException && !ReferenceEquals(value, second), "factory allocates a distinct object each time");
                }
            }
            return count;
        }
        public void Dispose() { _assembly.Dispose(); _core.Dispose(); }
    }
}
