using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class FrameArgumentInterfaceCases
{
    private sealed record Case(Fixture F, Node Load, Node Value, TypeDef Frame, FieldDef? Nested);

    internal static void Run()
    {
        int before = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (nested, beforeClass) in new[] { (false, false), (true, false), (false, true) })
        {
            Case c = Create(nested, beforeClass); var (builder, _) = Build(c);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                "frame argument starts with a successful typed interface invocation");
            Program.Check(Fold(c, builder) == 1 && !c.Load.Dead && !c.Value.Dead &&
                c.F.Start.Nodes.Contains(c.Load) && c.F.Join.Nodes.Contains(c.Value),
                "original frame read and join extension survive whole-search collapse at their exact positions");
            DeadCode.Run(c.F.Function); HMethod after = c.F.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "complete rebuilt frame-argument body has no native gap: " + string.Join("; ", after.Problems));
            runtime += Runtime(c, after); positive++;
        }
        foreach (var (name, change) in new (string, Action<Case>)[]
        {
            ("ordinary-object-read", c => c.Load.In[0] = c.F.PayloadNode),
            ("independent-frame-read", c => c.F.Insert(c.Load, Op.Load, VT.I16, c.Load.In[0])),
            ("interleaved-store", c => c.F.Insert(c.Load, Op.Store, VT.None, c.Load.In[0], c.F.Constant(c.F.Start, 7, VT.I16))),
            ("interleaved-user-call", c =>
            {
                Node call = c.F.Insert(c.Load, Op.Call, VT.None, c.Load.In[0]);
                call.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("late-arithmetic-is-not-a-cast", c => c.F.Dispatch.In[2] =
                c.F.Insert(c.F.Dispatch, Op.Add, VT.I64, c.Value, c.F.Constant(c.F.Join, 1))),
        })
        {
            Case c = Create(); change(c); var (builder, _) = Build(c); string ir = c.F.IrSnapshot();
            Program.Check(Fold(c, builder) == 0 && c.F.IrSnapshot() == ir, name + ": no graph mutation"); negative++;
        }
        foreach (string name in new[] { "field-offset", "sibling-offset", "sibling-type", "sibling-attributes",
            "field-set", "packing", "layout-size", "snapshot-address-escape", "snapshot-reassignment",
            "unbound-frame-root", "hidden-cached-address" })
        {
            Case c = Create(); var (builder, body) = Build(c);
            var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(builder)!;
            HLocal snapshot = ((SVal)semantics[c.Load]).Expr as HLocal ?? throw new InvalidOperationException("original scalar snapshot missing");
            HAssign saved = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Single(a =>
                a.Target is HLocal local && ReferenceEquals(local.Variable, snapshot.Variable));
            switch (name)
            {
                case "field-offset": c.F.PairFields[0].Offset += 2; break;
                case "sibling-offset": c.F.PairFields[1].Offset = 16; break;
                case "sibling-type": c.F.PairFields[1].Type = c.F.Payload.Sig; break;
                case "sibling-attributes": c.F.PairFields[1].Attrs ^= 0x10; break;
                case "field-set": c.Frame.Fields = [c.F.PairFields[0]]; break;
                case "packing": c.Frame.PackingSize = 1; c.Frame.PackingSizeIsDefault = false; break;
                case "layout-size": c.Frame.Sizes = new RawTypeSizes(40, 24, 0, 0); break;
                case "snapshot-address-escape": snapshot.Variable.AddressTaken = true; break;
                case "snapshot-reassignment":
                    body.Blocks.Single(b => b.Statements.Contains(saved)).Statements.Insert(0,
                        new HAssign(new HLocal(snapshot.Variable) { Type = snapshot.Type }, new HConst(0) { Type = snapshot.Type }));
                    break;
                case "unbound-frame-root":
                    HField field = (HField)saved.Value;
                    field.Object = new HLocal(new HVar { Type = c.Frame.Sig }) { Type = c.Frame.Sig };
                    break;
                case "hidden-cached-address":
                    var cache = new HField { Field = c.F.PairFields[0], Type = snapshot.Type,
                        Object = new HAddressOf(snapshot) { Type = c.F.Model.Sigs.ByRef(snapshot.Type!) } };
                    body.Blocks.Single(b => b.Statements.Contains(saved)).Statements.Insert(0,
                        new HEval(new HCachedDelegate(cache, new HNewObject { Constructor = c.F.Stage,
                            Type = c.F.Payload.Sig }) { Type = c.F.Payload.Sig }));
                    break;
            }
            string ir = c.F.IrSnapshot();
            Program.Check(Fold(c, builder) == 0 && c.F.IrSnapshot() == ir,
                name + ": stale managed evidence cannot authorize removal"); negative++;
        }
        Console.WriteLine($"FRAME_INTERFACE_ARGUMENT_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - before}; actual_game_hits_not_claimed");
    }

    private static Case Create(bool nested = false, bool beforeClass = false)
    {
        var f = new Fixture(Result.Scalar);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        TypeSig token = f.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        f.Invoke.Parameters[0].Type = token; f.PairFields[0].Type = token;
        TypeDef frame = f.Pair; FieldDef? nestedField = null;
        if (nested)
        {
            frame = new TypeDef { Index = f.Model.Types.Length, Assembly = f.Host.Assembly,
                Namespace = "Fixture", Name = "WrappedToken", Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed,
                IsValueType = true, Sizes = new RawTypeSizes(32, 16, 0, 0) };
            frame.Sig = f.Model.Sigs.TypeDef(frame);
            nestedField = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = frame, Name = "Frame",
                Type = f.Pair.Sig, Offset = 16, Attrs = 6 };
            frame.Fields = [nestedField]; frame.Assembly.Types.Add(frame);
            f.Model.Types = [.. f.Model.Types, frame]; f.Model.Fields = [.. f.Model.Fields, nestedField];
        }
        // An actual known byref call establishes the frame object's type and writes it before lookup.
        // There is no reflection assignment to HirBuilder frame types or invented HLocal annotation.
        f.Stage.Parameters[0].Type = f.Model.Sigs.ByRef(frame.Sig);
        Node stage = f.Argument.In[0];
        Node sp = f.Function.NewNode(Op.Param, VT.I64, null); sp.Imm = f.Function.Regs.StackPointer;
        f.Function.Params[f.Function.Regs.StackPointer] = sp;
        Node offset = f.Insert(stage, Op.Const, VT.I64); offset.Imm = -32;
        Node address = f.Insert(stage, Op.Add, VT.I64, sp, offset); stage.In[0] = address;
        Node point = beforeClass ? f.Klass : f.Count;
        Node tokenOffset = f.Insert(point, Op.Const, VT.I64); tokenOffset.Imm = -32;
        Node tokenAddress = f.Insert(point, Op.Add, VT.I64, sp, tokenOffset);
        Node load = f.Insert(point, Op.Load, VT.I16, tokenAddress);
        Node value = f.Insert(f.Dispatch, Op.ZExt, VT.I64, load); f.Dispatch.In[2] = value;
        return new(f, load, value, frame, nestedField);
    }

    private static (HirBuilder Builder, HMethod Body) Build(Case c)
    {
        Fixture f = c.F;
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        return (builder, builder.Build());
    }
    private static int Fold(Case c, HirBuilder builder) => TypedInterfaceSearchCollapse.Fold(
        c.F.Function, builder.TypedInterfaceSearchCollapses, c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt);

    private static int Runtime(Case c, HMethod body)
    {
        Fixture f = c.F;
        string name = "FrameDispatch_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(FrameArgumentRuntimeFixtures.ITokenReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "FrameHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(FrameArgumentRuntimeFixtures.ITokenReceiver))));
        method.Parameters.Add(new ParameterDefinition("unused", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType("FrameArgumentRuntimeFixtures.ITokenReceiver");
        TypeDefinition concrete = fixtures.MainModule.GetType("FrameArgumentRuntimeFixtures.FirstReceiver");
        TypeDefinition frame = fixtures.MainModule.GetType("FrameArgumentRuntimeFixtures.TokenFrame");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Pair, frame);
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload"));
        fields.Add(f.PairFields[0], frame.Fields.Single(x => x.Name == "Token"));
        fields.Add(f.PairFields[1], frame.Fields.Single(x => x.Name == "Unused"));
        if (c.Nested != null)
        {
            TypeDefinition wrapped = fixtures.MainModule.GetType("FrameArgumentRuntimeFixtures.WrappedToken");
            types.Add(c.Frame, wrapped); fields.Add(c.Nested, wrapped.Fields.Single(x => x.Name == "Frame"));
        }
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("FrameArgumentRuntimeFixtures.Probe")
            .Methods.Single(m => m.Name == (c.Nested == null ? "Stage" : "StageNested")));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null && method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt) == 1 &&
            !method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "actual complete frame-token body emits one callvirt and no native marker: " + error);
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.FrameHost", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        foreach (short token in new[] { short.MinValue, short.MaxValue })
        foreach (var (receiver, multiplier, marker) in new (FrameArgumentRuntimeFixtures.ITokenReceiver, int, string)[]
        {
            (new FrameArgumentRuntimeFixtures.FirstReceiver(), 3, "First"),
            (new FrameArgumentRuntimeFixtures.SecondReceiver(), 5, "Second")
        })
        {
            FrameArgumentRuntimeFixtures.Probe.Reset(token);
            long value = (long)probe.Invoke(null, [receiver, 0L, payload])!;
            Program.Check(value == (long)token * multiplier + 7 &&
                ReferenceEquals(FrameArgumentRuntimeFixtures.Probe.Receiver, receiver) &&
                FrameArgumentRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage", marker + ":" + token }),
                "real dynamic invocation reads the one original signed frame token after its producer");
        }
        Exception Failure(object? receiver)
        {
            try { probe.Invoke(null, [receiver, 0L, payload]); }
            catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
            throw new InvalidOperationException("expected original frame-token exception");
        }
        var current = new FrameArgumentRuntimeFixtures.FirstReceiver();
        var stageFailure = new InvalidOperationException("stage");
        FrameArgumentRuntimeFixtures.Probe.Reset(-7); FrameArgumentRuntimeFixtures.Probe.StageFailure = stageFailure;
        Program.Check(ReferenceEquals(Failure(current), stageFailure) &&
            FrameArgumentRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage" }), "producer failure still precedes dispatch");
        var dispatchFailure = new InvalidOperationException("dispatch");
        FrameArgumentRuntimeFixtures.Probe.Reset(-7); FrameArgumentRuntimeFixtures.Probe.InvokeFailure = dispatchFailure;
        Program.Check(ReferenceEquals(Failure(current), dispatchFailure) &&
            FrameArgumentRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage", "First:-7" }), "original dispatch exception is preserved");
        FrameArgumentRuntimeFixtures.Probe.Reset(-7);
        Program.Check(Failure(null) is NullReferenceException &&
            FrameArgumentRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage" }), "nonthrowing private-frame read preserves null failure order");
        FrameArgumentRuntimeFixtures.Probe.Reset(0);
        return 7;
    }
}

namespace FrameArgumentRuntimeFixtures
{
    public struct TokenFrame { public short Token; public long Unused; }
    public struct WrappedToken { public TokenFrame Frame; }
    public interface ITokenReceiver { long Invoke(short token, RuntimeFixtures.Payload payload); }
    public sealed class FirstReceiver : ITokenReceiver
    {
        public long Invoke(short token, RuntimeFixtures.Payload payload) => Probe.Invoke(this, token, payload, 3, "First");
    }
    public sealed class SecondReceiver : ITokenReceiver
    {
        public long Invoke(short token, RuntimeFixtures.Payload payload) => Probe.Invoke(this, token, payload, 5, "Second");
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static short Token;
        public static Exception? StageFailure, InvokeFailure;
        public static object? Receiver;
        public static void Reset(short token) { Token = token; StageFailure = InvokeFailure = null; Receiver = null; Events.Clear(); }
        public static long Stage(ref TokenFrame frame)
        {
            Events.Add("Stage"); if (StageFailure != null) throw StageFailure;
            frame.Token = Token; frame.Unused = 99; return 0;
        }
        public static long StageNested(ref WrappedToken frame) => Stage(ref frame.Frame);
        public static long Invoke(object receiver, short token, RuntimeFixtures.Payload payload, int multiplier, string marker)
        {
            Events.Add(marker + ":" + token); Receiver = receiver;
            if (InvokeFailure != null) throw InvokeFailure;
            return (long)token * multiplier + payload.Value;
        }
    }
}
