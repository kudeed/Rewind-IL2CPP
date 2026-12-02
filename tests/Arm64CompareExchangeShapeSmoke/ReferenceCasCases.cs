using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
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

internal static class ReferenceCasCases
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal const ulong Target = 0x1EF1EF4;
    private static int _checks, _positive, _negative, _hir, _clr;
    internal static void Check(bool condition, string name)
    { if (!condition) throw new InvalidOperationException(name); _checks++; }

    internal static void Run()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "reference-cas-native.json")));
        var image = new Image(json.RootElement);
        Helpers helpers = Identify(image);
        Check(helpers.At(Target) is { Kind: HelperKind.InterlockedCompareExchange, IntArgs: 3,
            ReturnsValue: true, NoReturn: false, ReferenceAtomicCallerProof: true }, "whole native reference CAS contract");
        Check(new ProgramAnalysis(Fixture.EmptyModel(image), helpers).ShapeOf(Target) is
            { Count: 3, Returns: CallReturn.Unknown }, "registration preserves all unknown physical result lanes until caller proof");
        _positive++;
        void RejectShape(string label, Action<Image> change)
        {
            var bad = new Image(json.RootElement); change(bad);
            Check(Identify(bad).At(Target) == null, label); _negative++;
        }
        foreach (int instruction in Enumerable.Range(0, 17).Where(i => i != 13))
            RejectShape("changed complete CAS instruction " + instruction, im => im.Word(Target + (ulong)instruction * 4, im.FixtureWordAt(Target + (ulong)instruction * 4) ^ 1U));
        RejectShape("BL to arbitrary effect is not GC contract", im => im.Word(Target + 52, Branch(Target + 52, Target) | 0x80000000U));
        RejectShape("mark-only body mutation", im => im.Word(0x1EC2A68 + 14 * 4, 0xD503201F));
        RejectShape("prefix in longer FDE", im => im.Extent(Target, 72));
        RejectShape("truncated FDE", im => im.Extent(Target, 64));
        RejectShape("ambiguous FDE", im => im.FunctionTable.Add(new FunctionRange(Target, Target + 64, 0)));
        RejectShape("interior entry", im => im.Symbols[Target + 4] = "interior");
        RejectShape("missing WB API anchor", im => im.Exports.Clear());
        RejectShape("WB branch has extra code", im => im.Extent(0x1F33658, 8));
        RejectShape("code writable alias", im => im.Sections.Add(new ImageSection("alias", Target + 1, 1, SectionFlags.Read | SectionFlags.Write)));
        Check(Arm64ReferenceCompareExchangeShape.Add(image, a => a == Target, new Helpers()) == 0, "managed method cannot be registered as native CAS");
        var alias = new Image(json.RootElement); alias.AddFunction(0x1F34000, [Branch(0x1F34000, Target)]);
        Check(Identify(alias).At(0x1F34000) is { ReferenceAtomicCallerProof: true }, "complete B-only alias retains strict flag");
        _positive++;

        using var emitted = new Emitted();
        foreach (string mode in new[] { "field", "string-field", "null-replacement", "unused-result", "effectful-source", "metadata-producer", "cast-reference", "two-effect-inputs", "shared-producer", "receiver-producer", "field-replacement" })
        {
            var f = new Fixture(image, helpers, mode); HMethod h = f.Build(); _hir++;
            Check(Expressions(h).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Compare)) == 1, mode + " one managed atomic call");
            Check(!Expressions(h).OfType<HOpaque>().Any() && h.Problems.Count == 0, mode + " complete reference inputs");
            Check(h.UnidentifiedNativeCalls.Count == 0, mode + " native observation resolved only after proof");
            if (mode is "effectful-source" or "metadata-producer") Check(Expressions(h).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Producer)) == 1, "original effectful source remains once before atomic call");
            if (mode == "cast-reference") Check(Expressions(h).OfType<HTypeExpr>().Count(t => t.Op == HTypeOp.CastClass) == 1, "original explicit cast remains once");
            emitted.Add(mode, f, h); _positive++;
        }
        void RejectCaller(string mode, int? lane = null)
        {
            var f = new Fixture(image, helpers, mode); HMethod h = f.Build(); _hir++;
            HExpr[] expressions = Expressions(h).ToArray();
            Check(!expressions.OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Compare)), mode + " not lowered");
            Check(expressions.OfType<HOpaque>().Count(o => o.Text == "native_0x1EF1EF4") == 1, mode + " original effect remains once");
            Check(h.UnidentifiedNativeCalls.Any(c => c.TargetAddress == Target), mode + " unresolved native observation retained");
            Check(h.Problems.Count != 0, mode + " diagnostic retained");
            if (mode == "metadata-as-replacement")
                Check(h.Problems.Any(p => p.StartsWith("Klass value used as data", StringComparison.Ordinal)) &&
                    expressions.OfType<HOpaque>().Any(o => o.Text == "klass"), "actual metadata-as-data remains a visible rejected caller");
            if (lane != null)
            {
                string marker = lane == CallResult.IntReturn2 ? "unknown_call_return_x1" : "unknown_call_return_" + lane;
                HAssign[] lanes = h.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Where(a => a.Value is HOpaque o && o.Text == marker).ToArray();
                Check(lanes.Length == 1 && lanes[0].Target is HLocal, mode + " explicit lane marker retained");
                HVar v = ((HLocal)lanes[0].Target).Variable;
                Check(expressions.OfType<HLocal>().Count(l => ReferenceEquals(l.Variable, v)) >= 2, mode + " actual lane consumer remains bound");
            }
            if (mode is "noncontiguous-x0" or "duplicate-x0" or "direct-result")
                Check(Walk(h.Blocks.SelectMany(b => b.Statements).OfType<HReturn>().Single().Value!).OfType<HLocal>().Any(),
                    mode + " retained x0 use is a materialized result, not an undefined/default value");
            _negative++;
        }
        foreach (string mode in new[] { "raw-address", "integer-field", "integer-replacement", "incompatible-reference",
            "nested-opaque", "metadata-as-replacement", "wrong-constraint", "wrong-signature", "missing-method", "wrong-slot", "noncontiguous-x0", "duplicate-x0", "direct-result", "fake-system-owner", "virtual-system-method" })
            RejectCaller(mode);
        RejectCaller("live-x1", CallResult.IntReturn2);
        RejectCaller("noncontiguous-x1", CallResult.IntReturn2);
        RejectCaller("live-fp", CallResult.FloatLane0);
        _clr = emitted.Run();
        Console.WriteLine($"ARM64_REFERENCE_CAS_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative} hir={_hir} clr={_clr}");
    }

    private static Helpers Identify(Image image)
    {
        var helpers = new Helpers(); Arm64ExportHelperShapes.Add(image, _ => false, helpers);
        Arm64ReferenceCompareExchangeShape.Add(image, _ => false, helpers); return helpers;
    }
    private static uint Branch(ulong from, ulong to) => 0x14000000U | ((uint)(((long)to - (long)from) / 4) & 0x03FFFFFFU);
    private static IEnumerable<HExpr> Expressions(HMethod h) => h.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } v } => Walk(v), HBranch b => Walk(b.Condition), _ => []
    });
    private static IEnumerable<HExpr> Walk(HExpr e)
    {
        yield return e;
        IEnumerable<HExpr> children = e switch
        {
            HCall c => (c.This == null ? [] : new[] { c.This }).Concat(c.Arguments),
            HOpaque o => o.Operands, HAddressOf a => [a.Target], HDeref d => [d.Pointer],
            HField { Object: { } o } => [o], HConv c => [c.Operand], HTypeExpr { Operand: { } o } => [o],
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
            var functions = data.GetProperty("functions").EnumerateArray().ToArray();
            MemoryBase = functions.Min(f => f.GetProperty("address").GetUInt64());
            Memory = new byte[checked((int)(0x1F35000UL - MemoryBase))];
            foreach (JsonElement function in functions)
            {
                ulong at = function.GetProperty("address").GetUInt64();
                byte[] bytes = Convert.FromHexString(function.GetProperty("bytes").GetString()!);
                Check(bytes.Length == function.GetProperty("length").GetInt32() &&
                    Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == function.GetProperty("sha256").GetString(), "frozen native complete-body hash");
                bytes.CopyTo(Memory, checked((int)(at - MemoryBase)));
                Sections.Add(new ImageSection("native", at, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
                FunctionTable.Add(new FunctionRange(at, at + (ulong)bytes.Length, 0));
            }
            foreach (JsonProperty p in data.GetProperty("exports").EnumerateObject()) Exports[p.Name] = p.Value.GetUInt64();
        }
        internal uint FixtureWordAt(ulong at) => BinaryPrimitives.ReadUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4));
        internal void Word(ulong at, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4), word);
        internal void Extent(ulong at, int length)
        { int i = FunctionTable.FindIndex(f => f.Start == at); FunctionTable[i] = FunctionTable[i] with { End = at + (ulong)length }; }
        internal void AddFunction(ulong at, uint[] words)
        {
            for (int i = 0; i < words.Length; i++) Word(at + (ulong)i * 4, words[i]);
            Sections.Add(new ImageSection("alias", at, (ulong)words.Length * 4, SectionFlags.Read | SectionFlags.Execute));
            FunctionTable.Add(new FunctionRange(at, at + (ulong)words.Length * 4, 0));
        }
    }

    private sealed class Fixture
    {
        internal readonly Il2CppModel Model;
        internal readonly ProgramAnalysis Analysis;
        internal readonly TypeDef ObjectRoot, Interlocked, Cell;
        internal readonly FieldDef Field;
        internal readonly MethodDef Caller, Compare, Producer, ComparandProducer, ReceiverProducer;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        internal readonly string Mode;
        internal Fixture(Image image, Helpers helpers, string mode)
        {
            Mode = mode; Model = EmptyModel(image);
            var sigs = Model.Sigs;
            TypeSig obj = sigs.Primitive(Il2CppTypeEnum.Object), i64 = sigs.Primitive(Il2CppTypeEnum.I8);
            TypeSig held = mode == "integer-field" ? i64 : mode is "string-field" or "incompatible-reference" or "cast-reference" ? sigs.Primitive(Il2CppTypeEnum.String) : obj;
            var core = new AssemblyModel { Name = "System.Private.CoreLib" };
            ObjectRoot = new TypeDef { Index = 1, Name = "Object", Namespace = "System", Flags = 1, Assembly = core, Sizes = new RawTypeSizes(16, 16, 0, 0) };
            ObjectRoot.Sig = sigs.TypeDef(ObjectRoot);
            Interlocked = new TypeDef { Index = 2, Name = "Interlocked", Namespace = "System.Threading", Flags = 1, Assembly = core };
            Interlocked.Sig = sigs.TypeDef(Interlocked);
            Cell = new TypeDef { Index = 3, Name = "Cell", Namespace = "Fixture", Flags = 1,
                Assembly = new AssemblyModel { Name = "ReferenceCasFixture" }, BaseType = obj, Sizes = new RawTypeSizes(24, 24, 0, 0) };
            Cell.Sig = sigs.TypeDef(Cell);
            Field = new FieldDef { Index = 1, Name = "Slot", DeclaringType = Cell, Type = held, Attrs = 6, Offset = 16 };
            Cell.Fields = [Field];
            Compare = new MethodDef { Index = 2, Name = "CompareExchange", DeclaringType = Interlocked, Flags = MethodDef.Static | 6 };
            var parameter = new GenericParam { Index = 1, Name = "T", Position = 0, IsMethodParameter = true,
                Flags = GenericParam.ReferenceTypeConstraint, OwnerMethod = Compare };
            TypeSig t = sigs.GenericParam(parameter);
            Compare.GenericParameters = [parameter]; Compare.ReturnType = t;
            Compare.Parameters = [new ParamDef { Position = 0, Type = sigs.ByRef(t) }, new ParamDef { Position = 1, Type = t }, new ParamDef { Position = 2, Type = t }];
            Interlocked.Methods = mode == "missing-method" ? [] : [Compare];
            if (mode == "fake-system-owner") Interlocked.Assembly = new AssemblyModel { Name = "Game" };
            if (mode == "virtual-system-method") Compare.Flags |= MethodDef.Virtual;
            if (mode == "wrong-constraint") parameter.Flags = GenericParam.NotNullableValueTypeConstraint;
            if (mode == "wrong-signature") Compare.Parameters[0].Type = t;
            Caller = new MethodDef { Index = 1, Name = "Probe", DeclaringType = Cell, Flags = MethodDef.Static | 6,
                ReturnType = mode == "unused-result" ? sigs.Primitive(Il2CppTypeEnum.Void) : mode == "live-fp" ? sigs.Primitive(Il2CppTypeEnum.I4) : held,
                Parameters = [new ParamDef { Position = 0, Type = mode == "raw-address" ? i64 : Cell.Sig },
                    new ParamDef { Position = 1, Type = mode == "field-replacement" ? Cell.Sig : mode == "integer-replacement" ? i64 : mode is "incompatible-reference" or "cast-reference" ? obj : held },
                    new ParamDef { Position = 2, Type = held }] };
            Producer = new MethodDef { Index = 3, Name = "Producer", DeclaringType = Cell, Flags = MethodDef.Static | 6,
                Address = 0x2100, ReturnType = held, Parameters = [new ParamDef { Position = 0, Type = held }] };
            ComparandProducer = new MethodDef { Index = 4, Name = "ComparandProducer", DeclaringType = Cell, Flags = MethodDef.Static | 6,
                Address = 0x2200, ReturnType = held, Parameters = [new ParamDef { Position = 0, Type = held }] };
            ReceiverProducer = new MethodDef { Index = 5, Name = "ReceiverProducer", DeclaringType = Cell, Flags = MethodDef.Static | 6,
                Address = 0x2300, ReturnType = Cell.Sig, Parameters = [new ParamDef { Position = 0, Type = Cell.Sig }] };
            Cell.Methods = [Caller, Producer, ComparandProducer, ReceiverProducer]; Model.Types = [ObjectRoot, Interlocked, Cell];
            Model.Methods = [Caller, Compare, Producer, ComparandProducer, ReceiverProducer]; Model.Fields = [Field];
            foreach (MethodDef producer in new[] { Producer, ComparandProducer, ReceiverProducer }) Model.MethodsByAddress[producer.Address] = [producer];
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Model)!;
            foreach (TypeDef type in Model.Types) names[type.ReflectionName] = type;
            Analysis = new ProgramAnalysis(Model, helpers); Function.Blocks.Add(_block);
            Node[] args = Enumerable.Range(0, 3).Select(i => { Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = i; Function.Params[i] = n; return n; }).ToArray();
            Node location = mode == "raw-address" ? args[0] : Add(Op.Add, VT.I64, args[0], Constant(16));
            Node ClassSlot()
            {
                var usage = (System.Collections.Concurrent.ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Private)!.GetValue(Model)!;
                usage[0x6100] = new MetadataUsage(UsageKind.TypeInfo, 0) { Type = Cell.Sig };
                Node klass = Add(Op.SlotValue, VT.I64); klass.Imm = 0x6100; return klass;
            }
            Node Produce(MethodDef method, Node input)
            {
                // A non-generic managed producer does not consume this captured MethodInfo
                // register as data. CAS pre-capture must stop at its result, not force the
                // deliberately unbound metadata-member read into the managed body.
                Node metadata = mode == "metadata-producer" ? Add(Op.Load, VT.I64, Add(Op.Add, VT.I64, ClassSlot(), Constant(1))) : Constant(0);
                Node producer = Add(Op.Call, VT.None, input, metadata);
                producer.Aux = new CallInfo { Target = method.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
                Node value = Add(Op.Proj, VT.I64, producer); value.Imm = CallResult.IntReturn; return value;
            }
            Node replacement = mode == "null-replacement" ? Constant(0) : args[1];
            Node comparand = args[2];
            Node? receiver = mode == "receiver-producer" ? Produce(ReceiverProducer, args[0]) : null;
            // Native comparand production deliberately precedes replacement production,
            // although it occupies the later managed argument slot.
            if (mode == "two-effect-inputs") comparand = Produce(ComparandProducer, comparand);
            if (mode is "effectful-source" or "metadata-producer" or "two-effect-inputs" or "shared-producer" or "receiver-producer")
                replacement = Produce(Producer, replacement);
            if (mode == "shared-producer") comparand = replacement;
            // The Add comes after both producers; sorting by the location node would
            // incorrectly move receiver production past replacement production.
            if (receiver != null) location = Add(Op.Add, VT.I64, receiver, Constant(16));
            if (mode == "field-replacement") replacement = Add(Op.Load, VT.I64, Add(Op.Add, VT.I64, args[1], Constant(16)));
            if (mode == "cast-reference")
            {
                helpers.Add(0x5000, new HelperInfo(HelperKind.CastClass, 2, false, true, "existing checked cast"));
                var usage = (System.Collections.Concurrent.ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Private)!.GetValue(Model)!;
                usage[0x6000] = new MetadataUsage(UsageKind.TypeInfo, 0) { Type = held };
                Node klass = Add(Op.SlotValue, VT.I64); klass.Imm = 0x6000;
                Node cast = Add(Op.Call, VT.None, replacement, klass);
                cast.Aux = new CallInfo { Target = 0x5000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
                replacement = Add(Op.Proj, VT.I64, cast); replacement.Imm = CallResult.IntReturn;
            }
            if (mode == "metadata-as-replacement") replacement = ClassSlot();
            if (mode == "nested-opaque")
            {
                Node unknown = Add(Op.Call, VT.I64, replacement); unknown.Aux = new CallInfo { Intrinsic = "unproved_reference_producer" };
                replacement = unknown;
            }
            Node call = Add(Op.Call, VT.None, location, replacement, comparand);
            call.Aux = new CallInfo { Target = Target, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            if (mode == "wrong-slot") ((CallInfo)call.Aux).Slots[1] = new(ArgSlotKind.Stack, 0);
            if (mode.StartsWith("noncontiguous", StringComparison.Ordinal)) Constant(19);
            int lane = mode is "live-x1" or "noncontiguous-x1" ? CallResult.IntReturn2 : mode == "live-fp" ? CallResult.FloatLane0 : CallResult.IntReturn;
            Node result = Add(Op.Proj, mode == "live-fp" ? VT.I32 : VT.I64, call); result.Imm = lane;
            if (mode == "duplicate-x0")
            {
                Node duplicate = Add(Op.Proj, VT.I64, call); duplicate.Imm = CallResult.IntReturn;
                Add(Op.Store, VT.None, location, duplicate);
            }
            if (mode == "direct-result") call.Type = VT.I64;
            Add(Op.Return, VT.None, mode == "unused-result" ? [] : [mode == "direct-result" ? call : result]);
        }
        private Node Add(Op op, VT type, params Node[] inputs)
        { Node n = Function.NewNode(op, type, _block, inputs); n.Addr = 0x1000 + (ulong)_block.Nodes.Count * 4; _block.Nodes.Add(n); return n; }
        private Node Constant(long value) { Node n = Add(Op.Const, VT.I64); n.Imm = value; return n; }
        internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
            Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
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
        private readonly Dictionary<string, string> _types = [];
        internal Emitted()
        {
            string name = "ReferenceCas_" + Guid.NewGuid().ToString("N");
            _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        }
        internal void Add(string name, Fixture f, HMethod h)
        {
            ModuleDefinition module = _assembly.MainModule;
            string typeName = "Cell" + _types.Count;
            var cell = new TypeDefinition("Fixture", typeName, Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object); module.Types.Add(cell);
            TypeReference held = f.Field.Type is PrimitiveSig { Element: Il2CppTypeEnum.String } ? module.TypeSystem.String : module.TypeSystem.Object;
            var slot = new FieldDefinition("Slot", Mono.Cecil.FieldAttributes.Public, held); cell.Fields.Add(slot);
            var ctor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
            cell.Methods.Add(ctor); ILProcessor il = ctor.Body.GetILProcessor();
            il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!)); il.Emit(OpCodes.Ret);
            var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
                name == "unused-result" ? module.TypeSystem.Void : held);
            method.Parameters.Add(new ParameterDefinition("cell", Mono.Cecil.ParameterAttributes.None, cell));
            method.Parameters.Add(new ParameterDefinition("replacement", Mono.Cecil.ParameterAttributes.None, name == "field-replacement" ? cell : name == "cast-reference" ? module.TypeSystem.Object : held));
            method.Parameters.Add(new ParameterDefinition("comparand", Mono.Cecil.ParameterAttributes.None, held)); cell.Methods.Add(method);
            var emitter = new AssemblyEmitter(f.Model);
            var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
            types[f.Cell] = cell; types[f.ObjectRoot] = _core.MainModule.GetType("System.Object"); types[f.Interlocked] = _core.MainModule.GetType("System.Threading.Interlocked");
            var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!; fields[f.Field] = slot;
            var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!;
            methods[f.Caller] = method;
            if (name is "effectful-source" or "metadata-producer" or "two-effect-inputs" or "shared-producer" or "receiver-producer")
            {
                var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32); cell.Fields.Add(calls);
                var trace = new FieldDefinition("Trace", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32); cell.Fields.Add(trace);
                void ProducerBody(MethodDef model, int digit, bool throwOnNull, bool receiver)
                {
                    TypeReference type = receiver ? cell : held;
                    var producer = new MethodDefinition(model.Name, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, type);
                    producer.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, type)); cell.Methods.Add(producer);
                    ILProcessor pi = producer.Body.GetILProcessor(); Instruction good = Instruction.Create(OpCodes.Ldarg_0);
                    pi.Emit(OpCodes.Ldsfld, calls); pi.Emit(OpCodes.Ldc_I4_1); pi.Emit(OpCodes.Add); pi.Emit(OpCodes.Stsfld, calls);
                    pi.Emit(OpCodes.Ldsfld, trace); pi.Emit(OpCodes.Ldc_I4, 10); pi.Emit(OpCodes.Mul); pi.Emit(OpCodes.Ldc_I4, digit); pi.Emit(OpCodes.Add); pi.Emit(OpCodes.Stsfld, trace);
                    if (throwOnNull)
                    {
                        pi.Emit(OpCodes.Ldarg_0); pi.Emit(OpCodes.Brtrue, good); pi.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!)); pi.Emit(OpCodes.Throw);
                    }
                    pi.Append(good); pi.Emit(OpCodes.Ret); methods[model] = producer;
                }
                ProducerBody(f.Producer, 1, true, false); ProducerBody(f.ComparandProducer, 2, false, false); ProducerBody(f.ReceiverProducer, 3, false, true);
            }
            methods[f.Compare] = _core.MainModule.GetType("System.Threading.Interlocked").Methods.Single(m => m.Name == "CompareExchange" && m.GenericParameters.Count == 1 && m.Parameters.Count == 3);
            string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, h);
            Check(error == null, "production emission " + name + ": " + error);
            Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Call && i.Operand is GenericInstanceMethod gm && gm.Name == "CompareExchange") == 1,
                name + " IL contains one real generic Interlocked.CompareExchange");
            Check(!method.Body.Instructions.Any(i => i.OpCode.Code is Code.Stfld or Code.Stind_Ref), name + " no non-atomic replacement store");
            if (name is "effectful-source" or "metadata-producer" or "two-effect-inputs" or "shared-producer" or "receiver-producer" or "cast-reference" or "field-replacement")
            {
                int address = method.Body.Instructions.ToList().FindIndex(i => i.OpCode.Code == Code.Ldflda);
                int[] captures = method.Body.Instructions.Select((i, index) => (i, index)).Where(x =>
                    x.i.OpCode.Code == Code.Ldfld || x.i.OpCode.Code == Code.Castclass ||
                    x.i.OpCode.Code == Code.Call && x.i.Operand is MethodReference m && m.Name.EndsWith("Producer", StringComparison.Ordinal)).Select(x => x.index).ToArray();
                Check(address >= 0 && captures.Length != 0 && captures.All(i => i < address), name + " original reads/casts/producers precede introduced managed address evaluation");
            }
            _types[name] = cell.FullName;
        }
        internal int Run()
        {
            using var bytes = new MemoryStream(); _assembly.Write(bytes);
            System.Reflection.Assembly assembly = System.Reflection.Assembly.Load(bytes.ToArray()); int count = 0;
            foreach (var (mode, typeName) in _types)
            {
                Type type = assembly.GetType(typeName, true)!; object cell = Activator.CreateInstance(type)!;
                FieldInfo field = type.GetField("Slot")!; MethodInfo method = type.GetMethod("Probe")!;
                if (mode == "shared-producer")
                {
                    object a = new object(), b = new object(); field.SetValue(cell, a);
                    Check(ReferenceEquals(method.Invoke(null, [cell, a, b]), a) && ReferenceEquals(field.GetValue(cell), a), "shared producer feeds both atomic inputs once on success"); count++;
                    Check(ReferenceEquals(method.Invoke(null, [cell, b, a]), a) && ReferenceEquals(field.GetValue(cell), a), "shared producer feeds both atomic inputs once on mismatch"); count++;
                    try { method.Invoke(null, [null, b, a]); throw new Exception("null location lost"); }
                    catch (TargetInvocationException ex) when (ex.InnerException is NullReferenceException) { count++; }
                    Check((int)type.GetField("Calls")!.GetValue(null)! == 3, "shared native producer never duplicated across argument slots");
                    try { method.Invoke(null, [null, null, a]); throw new Exception("producer throw lost"); }
                    catch (TargetInvocationException ex) when (ex.InnerException is InvalidOperationException) { count++; }
                    Check((int)type.GetField("Calls")!.GetValue(null)! == 4, "shared producer exception precedes null address evaluation");
                    continue;
                }
                if (mode == "field-replacement")
                {
                    object source = Activator.CreateInstance(type)!, a = new object(), b = new object();
                    field.SetValue(cell, a); field.SetValue(source, b);
                    Check(ReferenceEquals(method.Invoke(null, [cell, source, a]), a) && ReferenceEquals(field.GetValue(cell), b), "captured source field feeds atomic replacement"); count++;
                    Check(ReferenceEquals(method.Invoke(null, [cell, source, a]), b) && ReferenceEquals(field.GetValue(cell), b), "source field capture preserves mismatch behavior"); count++;
                    try { method.Invoke(null, [cell, null, b]); throw new Exception("source read throw lost"); }
                    catch (TargetInvocationException ex) when (ex.InnerException is NullReferenceException) { count++; }
                    Check(ReferenceEquals(field.GetValue(cell), b), "throwing original source read prevents atomic write");
                    continue;
                }
                FieldInfo? trace = type.GetField("Trace");
                int expectedTrace = mode == "two-effect-inputs" ? 21 : mode == "receiver-producer" ? 31 : 1;
                void ResetTrace() => trace?.SetValue(null, 0);
                void CheckTrace() { if (trace != null) Check((int)trace.GetValue(null)! == expectedTrace, mode + " producers keep native order, independently of managed argument order"); }
                object old = mode is "string-field" or "cast-reference" ? new string('x', 1) : new EqualObject();
                object equalButOther = mode is "string-field" or "cast-reference" ? new string('x', 1) : new EqualObject();
                object replacement = mode is "string-field" or "cast-reference" ? "next" : new object();
                field.SetValue(cell, old);
                ResetTrace();
                object? first = method.Invoke(null, [cell, replacement, equalButOther]);
                Check(ReferenceEquals(field.GetValue(cell), old) && (mode == "unused-result" || ReferenceEquals(first, old)), mode + " mismatch compares reference identity and returns old reference"); count++;
                CheckTrace(); ResetTrace();
                object? second = method.Invoke(null, [cell, replacement, old]);
                Check(ReferenceEquals(field.GetValue(cell), mode == "null-replacement" ? null : replacement) && (mode == "unused-result" || ReferenceEquals(second, old)), mode + " success stores replacement and returns old reference"); count++;
                field.SetValue(cell, null);
                CheckTrace(); ResetTrace();
                object? third = method.Invoke(null, [cell, replacement, null]);
                Check(third == null && ReferenceEquals(field.GetValue(cell), mode == "null-replacement" ? null : replacement), mode + " null comparand and old null"); count++;
                CheckTrace(); ResetTrace();
                try { method.Invoke(null, [null, replacement, null]); throw new Exception("null receiver did not throw"); }
                catch (TargetInvocationException ex) when (ex.InnerException is NullReferenceException) { count++; }
                CheckTrace();
                if (mode is "effectful-source" or "metadata-producer" or "two-effect-inputs" or "receiver-producer")
                {
                    int perCall = mode is "effectful-source" or "metadata-producer" ? 1 : 2;
                    Check((int)type.GetField("Calls")!.GetValue(null)! == 4 * perCall, "producer runs once before each CAS, including null address exception");
                    field.SetValue(cell, old);
                    try { method.Invoke(null, [cell, null, old]); throw new Exception("producer failure lost"); }
                    catch (TargetInvocationException ex) when (ex.InnerException is InvalidOperationException) { count++; }
                    Check(ReferenceEquals(field.GetValue(cell), old) && (int)type.GetField("Calls")!.GetValue(null)! == 5 * perCall, "producer exception precedes and prevents the atomic write");
                }
                if (mode == "cast-reference")
                {
                    field.SetValue(cell, old);
                    try { method.Invoke(null, [cell, new object(), old]); throw new Exception("cast failure lost"); }
                    catch (TargetInvocationException ex) when (ex.InnerException is InvalidCastException) { count++; }
                    Check(ReferenceEquals(field.GetValue(cell), old), "original checked cast throws before CAS and leaves location unchanged");
                    try { method.Invoke(null, [null, new object(), old]); throw new Exception("cast/null order lost"); }
                    catch (TargetInvocationException ex) when (ex.InnerException is InvalidCastException) { count++; }
                }
            }
            Type atomicType = assembly.GetType(_types["field"], true)!; object shared = Activator.CreateInstance(atomicType)!;
            FieldInfo sharedField = atomicType.GetField("Slot")!; MethodInfo exchange = atomicType.GetMethod("Probe")!;
            sharedField.SetValue(shared, 0);
            Parallel.For(0, 4, _ =>
            {
                for (int i = 0; i < 250; i++) while (true)
                {
                    object before = sharedField.GetValue(shared)!; object next = (int)before + 1;
                    if (ReferenceEquals(exchange.Invoke(null, [shared, next, before]), before)) break;
                }
            });
            Check((int)sharedField.GetValue(shared)! == 1000, "emitted CAS retains atomic retry semantics under contention"); count++;
            return count;
        }
        public void Dispose() { _assembly.Dispose(); _core.Dispose(); }
    }
    private sealed class EqualObject
    {
        public override bool Equals(object? other) => other is EqualObject;
        public override int GetHashCode() => 1;
    }
}
