using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using ModelType = Rewind.Model.TypeDef;

internal static class ClosedFieldStoreCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool condition, string label)
    { if (!condition) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(string label, ClosedFieldStoreProofFixture f)
        {
            Node[] nodes = f.Block.Nodes.ToArray(); HStmt[] statements = f.Hir.Statements.ToArray();
            Check(f.Match(), label);
            Check(nodes.SequenceEqual(f.Block.Nodes) && statements.SequenceEqual(f.Hir.Statements),
                label + " only observes the retained store");
            _positive++;
        }
        void Reject(string label, Action<ClosedFieldStoreProofFixture> change, bool rebuild = false)
        {
            var f = new ClosedFieldStoreProofFixture(); change(f); if (rebuild) f.Rebuild();
            Check(!f.Match(), label); _negative++;
        }

        Accept("reference field in two exact constructed value owners", new());
        Accept("generic result field substituted with object", new(referenceResult: true));
        Accept("closed value frame local uses the original stack root", new(frame: true));
        var local = new ClosedFieldStoreProofFixture();
        local.Source = new HLocal(new HVar { Type = local.Object }) { Type = local.Object };
        local.Assignment.Value = local.Source; local.Rebuild();
        Accept("already materialized reference local is the original producer binding", local);
        var zero = new ClosedFieldStoreProofFixture();
        zero.Source = new HConst(null, zero.Object); zero.Assignment.Value = zero.Source;
        zero.Store.In[1] = zero.Constant(0); zero.Rebuild();
        Accept("exact native null survives the retained managed write", zero);
        var pure = new ClosedFieldStoreProofFixture();
        pure.Insert(new Node { Op = Op.Add, Type = VT.I64, In = [pure.NativeRoot, pure.Constant(0)] });
        Accept("pure address computation preserves effect order", pure);
        var tail = new ClosedFieldStoreProofFixture(); tail.Call.Op = Op.TailCall;
        Accept("void tail consumes the same exact slot", tail);

        Reject("scalar source annotation is not a reference", f => f.Source.Type = f.Long, true);
        Reject("native source width is a full pointer", f => f.Store.In[1].Type = VT.I32, true);
        Reject("captured native producer cannot change", f => f.Store.In[1] = f.Constant(0));
        Reject("captured source argument index cannot change", f => ((HArg)f.Source).Index++);
        Reject("native undefined producer is not a snapshot", f => f.Store.In[1].Op = Op.Undef, true);
        Reject("deferred field expression is not an existing reference snapshot",
            f => { f.Source = f.Target; f.Assignment.Value = f.Source; }, true);
        Reject("typed opaque is not an existing reference snapshot",
            f => { f.Source = new HOpaque("unproved") { Type = f.Object }; f.Assignment.Value = f.Source; }, true);
        Reject("nonzero native bits cannot become managed null",
            f => { f.Source = new HConst(null, f.Object); f.Assignment.Value = f.Source; f.Store.In[1] = f.Constant(1); }, true);
        Reject("different source binding cannot replace retained producer",
            f => f.BindingOverride = new HArg(8) { Type = f.Object }, true);
        Reject("exact original owner index is required", f => ((HArg)f.Root).Index = 2, true);
        Reject("native receiver cannot become a load", f => f.NativeRoot.Op = Op.Load, true);
        Reject("owner declaration cannot become a reference", f => f.Root.Type = f.Object, true);
        Reject("field annotation cannot override actual substituted slot", f => f.Target.Type = f.Long, true);
        Reject("generic owner annotation cannot use an open definition", f => f.Target.DeclaringType = f.Data.Task.Sig, true);
        Reject("generic owner annotation must retain exact arguments",
            f => f.Target.DeclaringType = f.Data.Model.Sigs.GenericInst(f.Data.Task, [f.Object]), true);
        Reject("generic owner arity remains exact", f => f.Data.Task.GenericParameters = [], true);
        Reject("explicit nested layout is held", f => f.Data.Task.Flags =
            (f.Data.Task.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout, true);
        Reject("metadata field membership is required", f => f.Data.Task.Fields = f.Data.Task.Fields.Where(field => !ReferenceEquals(field, f.Target.Field)).ToArray(), true);
        Reject("static field cannot stand for inline instance storage", f => f.Target.Field.Attrs |= 0x10, true);
        Reject("native offset must equal complete inline path", f => f.Store.In[0] = f.At(f.NativeRoot, 40), true);
        Reject("store and marker must share the exact native root", f => f.Call.In[0] = f.At(
            new Node { Op = Op.Param, Type = VT.I64 }, f.Offset));
        Reject("marker cannot target adjacent scalar storage", f => f.Call.In[0] = f.At(f.NativeRoot, f.Offset + 8));
        Reject("retained assignment identity remains exact",
            f => f.Hir.Statements[0] = new HAssign(f.Target, f.Source));
        Reject("retained target cannot be replaced",
            f => f.Assignment.Target = new HArg(0) { Type = f.Object });
        Reject("intervening HIR evaluation is held", f => f.Hir.Statements.Add(new HEval(new HOpaque("later"))));
        Reject("intervening native load is held", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.NativeRoot] }));
        Reject("intervening native store is held", f => f.Insert(new Node { Op = Op.Store, In = [f.NativeRoot, f.Constant(0)] }));
        Reject("intervening native call is held", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x1234 } }));
        Reject("store must remain in exact block", f => f.Store.Block = f.OtherBlock);
        Reject("dead store cannot witness a marker", f => f.Store.Dead = true);
        Reject("annotated store semantics remain held", f => f.Store.Aux = new object(), true);
        Reject("indirect marker remains held", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("intrinsic marker remains held", f => ((CallInfo)f.Call.Aux!).Intrinsic = "atomic");
        Reject("noreturn marker remains held", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        Reject("extra machine argument remains held", f => f.Call.In = [f.Call.In[0], f.Constant(0)]);
        Reject("nonvoid marker remains held", f => f.Call.Type = VT.I64);
        Reject("nonvoid managed tail remains held", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane1 })
            Reject("live physical result " + lane, f => f.Projection(lane, false));
        Reject("live physical result in another block", f => f.Projection(CallResult.IntReturn2, true));
        var badFrame = new ClosedFieldStoreProofFixture(frame: true);
        ((HLocal)badFrame.Root).Variable.AddressTaken = false;
        Check(!badFrame.Match(), "frame owner must remain addressable"); _negative++;

        foreach (bool referenceResult in new[] { false, true })
        {
            var fixture = new ClosedFieldStoreNativeFixture(referenceResult);
            Check(Convert.ToHexString(SHA256.HashData(Convert.FromHexString(ClosedFieldStoreNativeFixture.Fragment))).ToLowerInvariant()
                == ClosedFieldStoreNativeFixture.FragmentSha, "original pre-index store/WB fragment hash");
            Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(
                Convert.FromHexString(ClosedFieldStoreNativeFixture.Fragment)), ClosedFieldStoreNativeFixture.FragmentStart)
                is { Op: A64Op.Str, Size: 8, Rn: 19, Rd: 20, Imm: 16, Mode: A64Mode.PreIndex },
                "original native pre-index store retains its exact writeback");
            HMethod method = fixture.Build(); _graphs++;
            Check(method.Problems.Count == 0, "exact inline generic reference store consumes proved WB: " + string.Join("; ", method.Problems));
            _runtime += RunEmitted(fixture, method); _positive++;
            var noMarker = new ClosedFieldStoreNativeFixture(referenceResult, noBarrier: true);
            HMethod ordinary = noMarker.Build(); _graphs++;
            Check(ordinary.Problems.Count == 0, "ordinary inline field store needs no barrier witness");
            _runtime += RunEmitted(noMarker, ordinary); _positive++;
            var unknown = new ClosedFieldStoreNativeFixture(referenceResult, proved: false); _graphs++;
            Check(unknown.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "unproved helper retains its original effect"); _negative++;
            var wrong = new ClosedFieldStoreNativeFixture(referenceResult, wrongSlot: true); _graphs++;
            Check(wrong.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "different original marker address retains its effect"); _negative++;
        }
        Console.WriteLine($"MANAGED_CLOSED_FIELD_STORE_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} runtime_cases={_runtime}");
    }

    private static int RunEmitted(ClosedFieldStoreNativeFixture fixture, HMethod body)
    {
        string name = "ClosedFieldStore_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        var genericParameters = (Dictionary<Rewind.Model.GenericParam, GenericParameter>)typeof(AssemblyEmitter).GetField("_genericParams", Private)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType model in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(model, core.MainModule.GetType(model.ReflectionName) ?? throw new InvalidOperationException(model.ReflectionName));
        foreach (ModelType definition in new[] { fixture.Data.Task, fixture.Data.Awaiter, fixture.Data.State })
        {
            var type = new TypeDefinition("ClosedCopyFixture", definition.Name,
                Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
                module.ImportReference(typeof(ValueType)));
            module.Types.Add(type); types.Add(definition, type);
            foreach (Rewind.Model.GenericParam parameter in definition.GenericParameters)
            {
                var emitted = new GenericParameter(parameter.Name, type); type.GenericParameters.Add(emitted);
                genericParameters.Add(parameter, emitted);
            }
        }
        foreach (ModelType definition in new[] { fixture.Data.Task, fixture.Data.Awaiter, fixture.Data.State })
            foreach (FieldDef field in definition.Fields)
            {
                var emitted = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, emitter.Import(module, field.Type));
                types[definition].Fields.Add(emitted); fields.Add(field, emitted);
            }
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Object);
        foreach (ParamDef parameter in fixture.Caller.Parameters)
            run.Parameters.Add(new ParameterDefinition(parameter.Name, Mono.Cecil.ParameterAttributes.None, emitter.Import(module, parameter.Type)));
        types[fixture.Data.State].Methods.Add(run);
        ((Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Caller, body);
        Check(error == null, "emitted exact generic field store: " + error);
        Check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Stfld && i.Operand is FieldReference
            { DeclaringType: GenericInstanceType }), "retained reference store has its exact constructed field owner");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "proved field store has no replacement native marker");
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type state = System.Reflection.Assembly.Load(stream.ToArray()).GetType("ClosedCopyFixture.State", true)!;
        foreach (bool useNull in new[] { false, true })
        {
            object? source = useNull ? null : new object(); object instance = Activator.CreateInstance(state)!;
            state.GetField("Pad0")!.SetValue(instance, 0x123456789L);
            Check(ReferenceEquals(state.GetMethod("Run")!.Invoke(instance, [source]), source), "source reference identity survives inline store");
            object awaiter = state.GetField("Awaiter")!.GetValue(instance)!;
            object task = awaiter.GetType().GetField("Task")!.GetValue(awaiter)!;
            Check(ReferenceEquals(task.GetType().GetField(fixture.ReferenceResult ? "Result" : "Source")!.GetValue(task), source),
                "selected nested reference field retains original producer");
            Check((long)state.GetField("Pad0")!.GetValue(instance)! == 0x123456789L, "unrelated value field survives");
            Check((short)task.GetType().GetField("Token")!.GetValue(task)! == 0, "neighboring scalar is untouched");
        }
        return 2;
    }
}

internal sealed class ClosedFieldStoreProofFixture
{
    internal readonly ClosedAggregateCopyMetadata Data;
    internal readonly TypeSig Object, Long;
    internal readonly Node NativeRoot = new() { Op = Op.Param, Type = VT.I64 };
    internal readonly Block Block = new(), OtherBlock = new();
    internal readonly HBlock Hir = new();
    internal readonly HExpr Root;
    internal readonly HField Target;
    internal HExpr Source;
    internal HExpr? BindingOverride;
    internal readonly HAssign Assignment;
    internal readonly Node Store, Call;
    internal readonly long RootOffset, Offset;
    internal readonly HashSet<Node> Used = [];
    internal bool ManagedVoid = true;
    internal ManagedClosedFieldStoreBarrierProof.Witness? Witness;
    internal ClosedFieldStoreProofFixture(bool referenceResult = false, bool frame = false)
    {
        Data = new(referenceResult); Object = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object);
        Long = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        RootOffset = frame ? -64 : 0;
        Root = frame ? new HLocal(new HVar { Type = Data.State.Sig, AddressTaken = true }) { Type = Data.State.Sig }
            : new HArg(-1) { Type = Data.State.Sig };
        HField outer = Data.Field(Root, Data.State.Fields[^1]);
        HField task = Data.Field(outer, Data.Awaiter.Fields[0]);
        Target = Data.Field(task, Data.Task.Fields[referenceResult ? 1 : 0]);
        Source = new HArg(0) { Type = Object }; Assignment = new HAssign(Target, Source);
        Offset = RootOffset + (referenceResult ? 40 : 32);
        Store = new Node { Op = Op.Store, Block = Block, In = [At(NativeRoot, Offset),
            new Node { Op = Op.Param, Type = VT.I64, Imm = 1 }] };
        Call = new Node { Op = Op.Call, Block = Block, In = [At(NativeRoot, Offset)],
            Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.AddRange([Store, Call]); Hir.Statements.Add(Assignment); Rebuild();
    }
    internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
    internal void Rebuild() => Witness = ManagedClosedFieldStoreBarrierProof.Record(Store, Assignment,
        BindingOverride ?? Source, Root, NativeRoot, RootOffset, new LayoutCalculator(Data.Model), Data.Model.Sigs, 8, [Block, OtherBlock]);
    internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
    internal void Projection(int lane, bool elsewhere)
    {
        Block block = elsewhere ? OtherBlock : Block;
        var node = new Node { Op = Op.Proj, Type = VT.I64, Block = block, In = [Call], Imm = lane };
        block.Nodes.Add(node); Used.Add(node);
    }
    internal bool Match() => Witness != null &&
        ManagedClosedFieldStoreBarrierProof.CanElide(Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
}

internal sealed class ClosedFieldStoreNativeFixture
{
    // Assembly-CSharp:0x06001770, exact original store/WB span. Prefix supplies typed inputs only.
    internal const ulong FragmentStart = 0x214bd24;
    internal const string Fragment = "740e01f8e00313aae10314aa7286f797";
    internal const string FragmentSha = "a4d20b7187049f1c6b8c949d14b604d97008310817a7eeace39a4607d55d96ef";
    internal readonly bool ReferenceResult;
    internal readonly ClosedAggregateCopyMetadata Data;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodDef Caller;
    internal readonly Function Function;
    internal ClosedFieldStoreNativeFixture(bool referenceResult, bool proved = true, bool noBarrier = false, bool wrongSlot = false)
    {
        ReferenceResult = referenceResult;
        byte[] fragment = Convert.FromHexString(Fragment), memory = new byte[32];
        BinaryPrimitives.WriteUInt32LittleEndian(memory, 0x91000013u | ((uint)(referenceResult ? 24 : 16) << 10)); // add x19,x0,#prefix
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(4), 0xAA0103F4u); // mov x20,x1
        fragment.CopyTo(memory, 8);
        if (wrongSlot) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(12), 0x91002260u); // add x0,x19,#8
        if (noBarrier) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(20), 0xD503201Fu);
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(24), 0xF9400260u); // ldr x0,[x19]
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(28), 0xD65F03C0u);
        var image = new ClosedAggregateCopyImage(memory, FragmentStart - 8); Data = new(referenceResult, image);
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing full mark-only contract")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Data.Model, helpers);
        Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Data.State, Flags = 6,
            ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object),
            Parameters = [new ParamDef { Position = 0, Name = "source", Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object) }] };
        Data.Model.Methods = [Caller]; Data.State.Methods = [Caller];
        var lifter = new A64Lifter(new Context(image)); Function = lifter.Lift(image.MemoryStart);
        if (lifter.UnsupportedCounts.Count != 0 || Function.Problems.Count != 0)
            throw new InvalidOperationException("closed field native fragment did not lift: " + string.Join("; ", Function.Problems));
        foreach (Node ret in Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [ret.In[0]];
        ParkedAddresses.Canonicalize(Function); DeadCode.Run(Function);
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
    private sealed class Context(NativeImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == HirFixture.Barrier;
        public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => target == HirFixture.Barrier ? new CallShape
        { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4], Returns = CallReturn.Void,
            Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } : null;
        public CallReturn ReturnOf(ulong target) => CallReturn.Void;
    }
}
