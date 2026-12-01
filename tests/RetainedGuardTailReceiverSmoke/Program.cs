using System.Buffers.Binary;
using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Rewind.Binary;
using Rewind.Metadata;

internal enum TailShape { Simple, Transitive, AlreadyCorrect, ReadsThis, WrongTransfer, EffectfulReceiver, Store, Call, Protected, NotTail, SimdCopies, SimdGpRead, FpArithmetic, FpGpRead }

internal static class Program
{
    private static int _checks;
    internal static void Check(bool condition, string message)
    { _checks++; if (!condition) throw new InvalidOperationException(message); }

    private static int Main(string[] args)
    {
        if (args.Length == 2 && args[0] == "--simd-native-evidence")
        {
            SimdReceiverCases.CheckNativeEvidence(args[1]);
            Console.WriteLine($"SIMD_RECEIVER_NATIVE_PASS checks={_checks}");
            return 0;
        }
        if (args.Length is 1 or 2 && args[0] == "--fp-return-only")
        {
            SimdReceiverCases.RunFloatingPointReturns();
            FloatingReturnReceiverCases.Run();
            if (args.Length == 2) SimdReceiverCases.CheckNativeEvidence(args[1]);
            Console.WriteLine($"FP_RETURN_RECEIVER_PASS checks={_checks}");
            return 0;
        }
        bool simdOnly = args.Length is 1 or 2 && args[0] == "--simd-only";
        bool fpOnly = args.Length is 1 or 2 && args[0] == "--fp-only";
        if (args.Length != 0 && !simdOnly && !fpOnly) throw new ArgumentException("Expected no arguments, --fp-return-only [native-evidence-path], --fp-only [native-evidence-path], --simd-only [native-evidence-path] or --simd-native-evidence <path>");
        if (!fpOnly) SimdReceiverCases.Run();
        if (!simdOnly) SimdReceiverCases.RunFloatingPoint();
        if (args.Length == 0)
        {
            SimdReceiverCases.RunFloatingPointReturns();
            FloatingReturnReceiverCases.Run();
        }
        if ((simdOnly || fpOnly) && args.Length == 2) SimdReceiverCases.CheckNativeEvidence(args[1]);
        TailShape[] shapes = fpOnly ? [TailShape.FpArithmetic, TailShape.FpGpRead] :
            simdOnly ? [TailShape.SimdCopies, TailShape.SimdGpRead] : Enum.GetValues<TailShape>();
        int runtime = 0;
        foreach (TailShape kind in shapes)
        {
            var test = new TailFixture(kind);
            bool restored = kind is TailShape.Simple or TailShape.Transitive or TailShape.AlreadyCorrect or TailShape.SimdCopies or TailShape.FpArithmetic;
            Node original = test.Call.In[0];
            for (int pass = 0; pass < 2; pass++)
            {
                test.Fixture.Normalize();
                Check(ReferenceEquals(test.Call.In[0], restored ? test.Snapshot : original),
                    kind + ": receiver identity after complete normalization " + pass);
                Check(test.Guard.Terminator?.Op == Op.Branch && test.Guard.Succs.Contains(test.Failure),
                    kind + ": exact original null branch and throw edge retained on pass " + pass);
                Check(test.Fixture.Normalization!.GuardsRemoved == 0, kind + ": retained guard is never subsequently removed");
                Check(test.ArgumentRead.Block == test.Continuation && !test.ArgumentRead.Dead,
                    kind + ": original potentially throwing argument load retained");
            }
            if (!restored) continue;
            HMethod body = test.Fixture.Build();
            Check(body.Problems.Count == 0, kind + ": complete HIR is clean: " + string.Join(";", body.Problems));
            Check(body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().Count() == 1,
                kind + ": final HIR still has the original guard");
            Check(body.Blocks.SelectMany(b => b.Statements).OfType<HThrow>().Count() == 1,
                kind + ": final HIR still has the null failure");
            using var emitted = new TailEmission(test, body);
            runtime += emitted.Run();
        }
        Console.WriteLine($"{(fpOnly ? "FP_RECEIVER" : simdOnly ? "SIMD_RECEIVER" : "RETAINED_GUARD_TAIL")}_PASS checks={_checks} shapes={shapes.Length} runtime_cases={runtime}");
        return 0;
    }
}

internal sealed class TailFixture
{
    internal readonly TailShape Kind;
    internal readonly ReceiverFixture Fixture;
    internal readonly Block Guard, Continuation, Failure;
    internal readonly Node Snapshot, Call, ArgumentRead;
    internal readonly FieldDef SourceField, NumberField;
    internal TailFixture(TailShape kind)
    {
        Kind = kind;
        Fixture = new ReceiverFixture(kind == TailShape.ReadsThis ? Shape.CalleeReadsThis : Shape.Captured);
        var f = Fixture;
        TypeSig integer = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        SourceField = new FieldDef { Index = 2, Name = "ArgumentSource", DeclaringType = f.StateMachine,
            Type = f.Owner.Sig, Offset = 24, Attrs = 6 };
        NumberField = new FieldDef { Index = 3, Name = "Number", DeclaringType = f.Owner,
            Type = integer, Offset = 16, Attrs = 6 };
        f.Owner.Sizes = new RawTypeSizes(24, 8, 0, 0);
        f.Owner.Fields = [NumberField];
        f.StateMachine.Fields = [f.StateField, SourceField, f.OwnerField];
        f.Model.Fields = [f.StateField, f.OwnerField, SourceField, NumberField];
        f.Callee.Parameters = [new ParamDef { Position = 0, Name = "number", Type = integer }];
        f.Function.Blocks.Clear();
        Guard = Block(0, ReceiverFixture.Start, ReceiverFixture.CallSite - 16);
        Continuation = Block(1, ReceiverFixture.CallSite - 16, ReceiverFixture.CallSite + 4);
        Failure = Block(2, ReceiverFixture.Start + 0xC0, ReceiverFixture.Start + 0xC8);
        Snapshot = Add(Guard, Op.Load, VT.I64, Address(Guard, f.Self, 32));
        Node compare = Add(Guard, Op.CmpEq, VT.I1, Snapshot, Constant(Guard, 0));
        Add(Guard, Op.Branch, VT.None, compare);
        Link(Guard, Failure, Continuation);
        Node source = Add(Continuation, Op.Load, VT.I64, Address(Continuation, f.Self, 24));
        ArgumentRead = Add(Continuation, Op.Load, VT.I32, Address(Continuation, source, 16));
        if (kind == TailShape.Store)
            Add(Continuation, Op.Store, VT.None, Address(Continuation, f.Self, 16), Constant(Continuation, 99, VT.I32));
        if (kind == TailShape.Call)
        {
            Node extra = Add(Continuation, Op.Call, VT.None, f.Self);
            extra.Aux = new CallInfo { Target = f.Before.Address, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
        }
        Node receiver = kind == TailShape.AlreadyCorrect ? Snapshot : kind == TailShape.EffectfulReceiver ? source : f.Self;
        Call = Add(Continuation, kind == TailShape.NotTail ? Op.Call : Op.TailCall, VT.None, receiver, ArgumentRead);
        Call.Addr = ReceiverFixture.CallSite;
        Call.Aux = new CallInfo { Target = ReceiverFixture.Target,
            Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
        if (kind == TailShape.NotTail) Add(Continuation, Op.Return, VT.None);
        Node failure = Add(Failure, Op.Call, VT.None);
        failure.Aux = new CallInfo { Target = ReceiverFixture.ThrowTarget, NoReturn = true };
        Add(Failure, Op.Unreachable, VT.None);
        Put(ReceiverFixture.CallSite, Transfer(ReceiverFixture.CallSite,
            kind == TailShape.WrongTransfer ? ReceiverFixture.Target + 4 : ReceiverFixture.Target,
            kind != TailShape.NotTail));
        if (kind == TailShape.Transitive)
        {
            Put(ReceiverFixture.Target, Transfer(ReceiverFixture.Target, 0x2500, false));
            Put(ReceiverFixture.Target + 4, 0xD65F03C0u);
            Put(0x2500, 0xD2800000u); Put(0x2504, 0xD65F03C0u);
            f.Image.FunctionTable.Add(new FunctionRange(0x2500, 0x2508, 0));
        }
        if (kind is TailShape.SimdCopies or TailShape.SimdGpRead)
        {
            Put(ReceiverFixture.Target, 0x4EA01C08u); // mov v8.16b, v0.16b
            Put(ReceiverFixture.Target + 4, kind == TailShape.SimdGpRead ? 0x9E670008u : 0x6F00E400u);
            Put(ReceiverFixture.Target + 8, 0xD2800000u); // actual x0 overwrite
            Put(ReceiverFixture.Target + 12, 0xD65F03C0u);
        }
        if (kind is TailShape.FpArithmetic or TailShape.FpGpRead)
        {
            Put(ReceiverFixture.Target, 0x1E220820u); // fmul s0, s1, s2; no GP write
            Put(ReceiverFixture.Target + 4, kind == TailShape.FpGpRead ? 0x9E670008u : 0x1E222820u);
            Put(ReceiverFixture.Target + 8, 0xD2800000u); // actual x0 overwrite
            Put(ReceiverFixture.Target + 12, 0xD65F03C0u);
        }
        if (kind == TailShape.Protected)
        { Guard.Scope = 0; Continuation.Scope = 0; f.Function.TryRegions.Add(new TryRegionInfo { Index = 0 }); }
    }

    private Block Block(int id, ulong start, ulong end)
    { var b = new Block { Id = id, Start = start, End = end }; Fixture.Function.Blocks.Add(b); return b; }
    private Node Add(Block block, Op op, VT type, params Node[] inputs)
    { var n = Fixture.Function.NewNode(op, type, block, inputs); n.Addr = block.Start; block.Nodes.Add(n); return n; }
    private Node Constant(Block block, long value, VT type = VT.I64)
    { Node n = Add(block, Op.Const, type); n.Imm = value; return n; }
    private Node Address(Block block, Node owner, long offset) => Add(block, Op.Add, VT.I64, owner, Constant(block, offset));
    private static void Link(Block from, params Block[] targets)
    { foreach (Block target in targets) { from.Succs.Add(target); target.Preds.Add(from); } }
    private void Put(ulong address, uint word)
    {
        byte[] bytes = (byte[])typeof(NativeImage).GetField("Memory", ReceiverFixture.Private)!.GetValue(Fixture.Image)!;
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan((int)(address - Fixture.Image.MemoryStart), 4), word);
    }
    private static uint Transfer(ulong at, ulong target, bool tail) =>
        (tail ? 0x14000000u : 0x94000000u) | ((uint)((long)target - (long)at) >> 2 & 0x03FFFFFFu);
}

internal sealed class TailEmission : IDisposable
{
    private readonly AssemblyDefinition _assembly, _corlib;
    private readonly Type _state, _owner;
    private readonly MethodInfo _run;
    private readonly TailFixture _test;
    internal TailEmission(TailFixture test, HMethod body)
    {
        _test = test;
        ReceiverFixture fixture = test.Fixture;
        string name = "TailGuard_" + Guid.NewGuid().ToString("N");
        _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        _corlib = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = _assembly.MainModule;
        var state = new TypeDefinition("Fixture", "StateMachine", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        var owner = new TypeDefinition("Fixture", "Owner", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        module.Types.Add(state); module.Types.Add(owner);
        var stateField = new FieldDefinition("State", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int32);
        var ownerField = new FieldDefinition("Owner", Mono.Cecil.FieldAttributes.Public, owner);
        var sourceField = new FieldDefinition("ArgumentSource", Mono.Cecil.FieldAttributes.Public, owner);
        var numberField = new FieldDefinition("Number", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int32);
        state.Fields.Add(stateField); state.Fields.Add(ownerField); state.Fields.Add(sourceField); owner.Fields.Add(numberField);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Void);
        state.Methods.Add(run);
        var consume = new MethodDefinition("Consume", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Void);
        consume.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
        owner.Methods.Add(consume);
        ILProcessor ci = consume.Body.GetILProcessor();
        ci.Emit(OpCodes.Ldarg_1); ci.Emit(OpCodes.Call, module.ImportReference(typeof(TailRuntimeProbe).GetMethod(nameof(TailRuntimeProbe.Consume))!)); ci.Emit(OpCodes.Ret);
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", ReceiverFixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", ReceiverFixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", ReceiverFixture.Private)!.GetValue(emitter)!;
        types.Add(fixture.StateMachine, state); types.Add(fixture.Owner, owner);
        foreach (TypeDef type in new[] { fixture.ObjectType, fixture.ExceptionType, fixture.NullException, fixture.GapException })
            types.Add(type, _corlib.MainModule.GetType(type.ReflectionName));
        methods.Add(fixture.NullCtor, types[fixture.NullException].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0));
        methods.Add(fixture.GapCtor, types[fixture.GapException].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
        methods.Add(fixture.Caller, run); methods.Add(fixture.Callee, consume);
        fields.Add(fixture.StateField, stateField); fields.Add(fixture.OwnerField, ownerField);
        fields.Add(test.SourceField, sourceField); fields.Add(test.NumberField, numberField);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, test.Kind + ": production emission: " + error);
        var il = run.Body.Instructions;
        var ownerReads = il.Where(i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference f && f.Name == "Owner").ToArray();
        var sourceReads = il.Where(i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference f && f.Name == "ArgumentSource").ToArray();
        var numberReads = il.Where(i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference f && f.Name == "Number").ToArray();
        var conditionals = il.Where(i => i.OpCode.FlowControl == FlowControl.Cond_Branch).ToArray();
        var calls = il.Where(i => i.Operand is MethodReference m && m.Name == "Consume").ToArray();
        Program.Check(ownerReads.Length == 1 && sourceReads.Length == 1 && numberReads.Length == 1,
            test.Kind + ": all original field reads occur exactly once");
        Program.Check(conditionals.Length == 1 && il.IndexOf(ownerReads[0]) < il.IndexOf(conditionals[0]) &&
            il.IndexOf(conditionals[0]) < il.IndexOf(sourceReads[0]) && il.IndexOf(sourceReads[0]) < il.IndexOf(numberReads[0]),
            test.Kind + ": null guard remains before either argument dereference");
        Program.Check(il.Count(i => i.OpCode.Code == Code.Throw) == 1, test.Kind + ": original explicit null throw remains");
        Program.Check(calls.Length == 1 && calls[0].OpCode.Code == Code.Callvirt &&
            il.IndexOf(numberReads[0]) < il.IndexOf(calls[0]), test.Kind + ": original target and callvirt after argument read");
        Program.Check(!il.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            test.Kind + ": no opaque substitute");
        using var bytes = new MemoryStream(); _assembly.Write(bytes);
        var loaded = System.Reflection.Assembly.Load(bytes.ToArray());
        _state = loaded.GetType("Fixture.StateMachine", true)!; _owner = loaded.GetType("Fixture.Owner", true)!;
        _run = _state.GetMethod("Run")!;
    }

    internal int Run()
    {
        int cases = 0;
        foreach (bool nullOwner in new[] { false, true })
        foreach (bool nullArgument in new[] { false, true })
        {
            Execute(nullOwner, nullArgument, null); cases++;
        }
        Execute(false, false, new InvalidOperationException("callee failure")); cases++;
        return cases;
    }
    private void Execute(bool nullOwner, bool nullArgument, Exception? failure)
    {
        TailRuntimeProbe.Trace.Clear(); TailRuntimeProbe.Failure = failure;
        object state = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_state);
        object owner = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_owner);
        object argument = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_owner);
        _owner.GetField("Number")!.SetValue(argument, 67);
        _state.GetField("Owner")!.SetValue(state, nullOwner ? null : owner);
        _state.GetField("ArgumentSource")!.SetValue(state, nullArgument ? null : argument);
        Exception? observed = null;
        try { _run.Invoke(state, null); }
        catch (TargetInvocationException e) when (e.InnerException != null) { observed = e.InnerException; }
        if (nullOwner || nullArgument)
        {
            Program.Check(observed is NullReferenceException, _test.Kind + ": original null failure remains");
            Program.Check(TailRuntimeProbe.Trace.Count == 0, _test.Kind + ": no callee before guard/argument failure");
        }
        else
        {
            Program.Check(ReferenceEquals(observed, failure), _test.Kind + ": callee exception identity unchanged");
            Program.Check(TailRuntimeProbe.Trace.SequenceEqual(new[] { 67 }), _test.Kind + ": argument and callee evaluated exactly once");
        }
    }
    public void Dispose() { _assembly.Dispose(); _corlib.Dispose(); }
}

public static class TailRuntimeProbe
{
    public static readonly List<int> Trace = [];
    public static Exception? Failure;
    public static void Consume(int number) { Trace.Add(number); if (Failure != null) throw Failure; }
}
