using System.Text.Json;
using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

#if MIXED_FRAME_DIAGNOSTIC_ENTRY
internal static class MixedFrameRegressionEntry
{
    private static void Main(string[] args)
    {
        if (args.Length != 0) throw new ArgumentException("No arguments are accepted by the mixed-frame regression entry.");
        MixedFrameRegressionCases.Run();
    }
}
#endif

internal static class MixedFrameRegressionCases
{
    internal static void Run()
    {
        var failures = new List<string>();
        int runtime = 0;
        foreach (int bytes in new[] { 24, 32 })
            foreach (bool marked in new[] { false, true })
              foreach (bool merged in new[] { false, true })
            {
                string mode = $"{(merged ? "wide-plain-join" : "plain-wide-plain")}-{bytes}-{(marked ? "marked" : "unmarked")}";
                var graph = new MixedFrameRegressionGraph(bytes, marked, merged);
                Console.WriteLine($"MIXED_FRAME_BEGIN {mode}");
                Console.WriteLine("MIR_INITIAL\n" + graph.Function.Dump());
                HMethod body = graph.Rebuild(out List<string> trace, out int moved);
                foreach (string line in trace) Console.WriteLine(line);
                Console.WriteLine("MIR_FINAL\n" + graph.Function.Dump());
                Console.WriteLine("HIR_FINAL\n" + HirPrinter.Canonical(body));
                int referenceConversions = Program.Expressions(body).OfType<HConv>().Count(c =>
                    c.Kind is HConvKind.I2 or HConvKind.U2 && c.Operand.Type is { IsValueType: false } t &&
                    t is not ByRefSig and not PointerSig);
                int markers = Program.Expressions(body).OfType<HOpaque>().Count();
                bool referenceError = body.Problems.Any(p => p.Contains("a reference stored over", StringComparison.Ordinal) ||
                    p.Contains("a reference used as a number", StringComparison.Ordinal));
                string[] calls = Program.Expressions(body).OfType<HCall>().Select(c => c.Method.Name).ToArray();
                bool producersPresent = calls.Count(n => n == "ProducePair") == (merged ? 1 : 2) &&
                    calls.Count(n => n == graph.ProduceWide.Name) == 1 &&
                    calls.Count(n => n == graph.ConsumeWide.Name) == 1 &&
                    calls.Count(n => n == "ConsumePair") == (merged ? 1 : 2) && calls.Count(n => n == "Boundary") == (merged ? 2 : 1);
                bool safe = !referenceError && referenceConversions == 0 && producersPresent;
                int cases = 0;
                if (safe && markers == 0 && body.Problems.Count == 0)
                {
                    try { cases = MixedFrameRegressionRuntime.Verify(graph, body); }
                    catch (Exception ex) { safe = false; failures.Add(mode + ": CLR " + ex); }
                }
                if (!safe) failures.Add(mode + ": reference identity/type or producer-order contract failed");
                if (!marked && cases == 0) failures.Add(mode + ": complete marker-free method was not executable");
                runtime += cases;
                Console.WriteLine(JsonSerializer.Serialize(new
                {
                    mode, bytes, marked, merged, moved, reference_conversions = referenceConversions,
                    reference_error = referenceError, producers_present = producersPresent,
                    opaque_expressions = markers, problems = body.Problems, runtime_cases = cases,
                    frame_types = body.FrameTypes.OrderBy(p => p.Key).Select(p => new { offset = p.Key, type = p.Value.Key }),
                    pass = safe && (marked || cases > 0), original_hits_claimed = 0
                }));
                Console.WriteLine($"MIXED_FRAME_END {mode}");
            }
        Console.WriteLine($"MIXED_FRAME_REGRESSION_RESULT cases=8 failures={failures.Count} clr={runtime}");
        Program.Check(failures.Count == 0, string.Join("\n", failures));
    }
}

// The wide result is a real hidden-buffer call, not a fabricated pair ABI.
// Its native copy is 16+8 bytes (24) or one paired SIMD 16+16 (32).
// Both words of each plain result remain the exact x0/x1 projections of a
// valid 16-byte producer. All three epochs reuse the same staging address.
internal sealed class MixedFrameRegressionGraph
{
    private static readonly Func<Node, int, HelperInfo?, RegisterModel, int> ExactMarkRead =
        (Func<Node, int, HelperInfo?, RegisterModel, int>)typeof(HirBuilder).Assembly
            .GetType("Rewind.Analysis.Recover.MarkOnlyBarrierStackRead", true)!
            .GetMethod("Of", BindingFlags.Static | BindingFlags.NonPublic)!
            .CreateDelegate(typeof(Func<Node, int, HelperInfo?, RegisterModel, int>));
    private static readonly A64CallClobbers ExactMarkClobbers = (A64CallClobbers)typeof(HirBuilder).Assembly
        .GetType("Rewind.Analysis.Runtime.Arm64MarkOnlyWriteBarrierShape", true)!
        .GetField("Clobbers", BindingFlags.Static | BindingFlags.NonPublic)!.GetValue(null)!;
    internal readonly Fixture F = new();
    internal Function Function => F.Function;
    internal readonly int Bytes;
    internal readonly bool Marked;
    internal readonly bool Merged;
    internal readonly TypeDef Wide, WideContainer, PairContainer, Handle;
    internal readonly FieldDef[] WideFields, HandleFields;
    internal readonly FieldDef WideTask, PairTask;
    internal readonly MethodDef ProduceWide, ProducePair, ConsumeWide, ConsumePair, Boundary;
    private Block _block;
    private readonly Node _stack;
    private List<FrameObject> _frame = [];
    private const int Staging = -256, Backup = -192, WideConsumer = -128, FirstPair = -80, LastPair = -64;
    private const ulong MarkAddress = 0xB700;
    private readonly HelperInfo _mark = new(HelperKind.WriteBarrier, 1, false, false, "exact mark-only fixture")
    {
        ManagedStoreBarrierOnly = true,
        Arm64Clobbers = ExactMarkClobbers
    };

    internal MixedFrameRegressionGraph(int bytes, bool marked, bool merged = false)
    {
        Bytes = bytes; Marked = marked; Merged = merged;
        F.PairFields[0].Type = F.Payload.Sig;
        F.PairFields[1].Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        F.Caller.Parameters = Arguments();
        Wide = ValueType(6, "Wide" + bytes, bytes);
        WideContainer = ValueType(7, "WideContainer" + bytes, bytes);
        PairContainer = ValueType(8, "PairContainer", 16);
        Handle = ValueType(9, "Handle", 16);
        HandleFields = [Field(7, Handle, "Asset", F.Payload.Sig, 16), Field(8, Handle, "Lease", F.Payload.Sig, 24)];
        Handle.Fields = HandleFields;
        WideFields = [Field(2, Wide, "Source", F.Payload.Sig, 16),
            Field(3, Wide, "Result", bytes == 24 ? F.Payload.Sig : Handle.Sig, 24),
            Field(4, Wide, "Token", F.Model.Sigs.Primitive(Il2CppTypeEnum.I2), 16 + bytes - 8)];
        Wide.Fields = WideFields;
        WideTask = Field(5, WideContainer, "Task", Wide.Sig, 16); WideContainer.Fields = [WideTask];
        PairTask = Field(6, PairContainer, "Task", F.Pair.Sig, 16); PairContainer.Fields = [PairTask];
        ProduceWide = Method(4, "ProduceWide" + bytes, 0xB100, Wide.Sig, Arguments());
        ProducePair = Method(5, "ProducePair", 0xB200, F.Pair.Sig,
            [new() { Position = 0, Name = "number", Type = F.Long }, new() { Position = 1, Name = "source", Type = F.Payload.Sig }]);
        ConsumeWide = Method(6, "ConsumeWide" + bytes, 0xB300, F.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            [new() { Position = 0, Name = "value", Type = F.Model.Sigs.ByRef(WideContainer.Sig) }]);
        ConsumePair = Method(7, "ConsumePair", 0xB400, F.Long,
            [new() { Position = 0, Name = "value", Type = F.Model.Sigs.ByRef(PairContainer.Sig) }]);
        Boundary = Method(8, "Boundary", 0xB500, F.Model.Sigs.Primitive(Il2CppTypeEnum.Void), []);
        F.Model.Types = [.. F.Model.Types, Wide, WideContainer, PairContainer, Handle];
        F.Model.Fields = [.. F.Model.Fields, .. WideFields, WideTask, PairTask, .. HandleFields];
        F.Model.Methods = [.. F.Model.Methods, ProduceWide, ProducePair, ConsumeWide, ConsumePair, Boundary];
        F.Host.Methods = [F.Caller, F.Stage, ProduceWide, ProducePair, ConsumeWide, ConsumePair, Boundary];
        F.Analysis.Helpers.Add(MarkAddress, _mark);
        MethodAbi wideAbi = F.Analysis.Abi.For(ProduceWide, [], []), pairAbi = F.Analysis.Abi.For(ProducePair, [], []);
        Program.Check(wideAbi.Known && wideAbi.Return == ReturnKind.Buffer && wideAbi.ReturnBuffer is { Position: 8 } &&
            F.Analysis.Layouts.Of(Wide.Sig).Size == bytes, "wide fixture uses its actual hidden-buffer ABI and exact layout");
        Program.Check(pairAbi.Known && pairAbi.Return == ReturnKind.StructInRegisterPair,
            "mixed fixture retains a legal plain 16-byte producer");
        Function.Blocks.Clear(); Function.Params.Clear();
        _block = new() { Id = 0, Start = 0x6000, End = 0x7000 }; Function.Blocks.Add(_block);
        Function.Address = _block.Start; Function.End = _block.End;
        _stack = Param(Function.Regs.StackPointer);
        Node number = Param(0), source = Param(1), result = Param(2), lease = Param(3);
        if (merged)
        {
            BranchAndCapture(number, source, result, lease);
            return;
        }
        StorePair(Call(ProducePair, number, source)); Mark();
        Copy(Staging, FirstPair, 16); Call(ConsumePair, Address(FirstPair));

        Node wideCall = N(Op.Call, VT.None, Address(Staging), number, source, result, lease);
        wideCall.Aux = new CallInfo { Target = ProduceWide.Address, Slots =
            [new(ArgSlotKind.IntReg, 8), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
             new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] };
        Copy(Staging, Backup, bytes, clearSource: true);
        Call(Boundary);
        Copy(Backup, Staging, bytes); Mark();
        Copy(Staging, WideConsumer, bytes); Call(ConsumeWide, Address(WideConsumer));

        StorePair(Call(ProducePair, number, source)); Mark();
        Copy(Staging, LastPair, 16); Node consumed = Call(ConsumePair, Address(LastPair));
        N(Op.Return, VT.None, Projection(consumed, CallResult.IntReturn));
    }

    private void BranchAndCapture(Node number, Node source, Node result, Node lease)
    {
        // The original methods have a read after several predecessor epochs:
        // an indirect native call captures stk0..stk3 at its own native PC.
        // Those reads join each lane's reaching definitions, independently.
        // The managed observer has no arguments; retaining its conservative
        // native captures in the splitter neither erases nor invents effects.
        for (int i = 0; i < Bytes / 8; i++) N(Op.Store, VT.None, Address(Staging + i * 8), Constant(0));
        Block entry = _block;
        var wide = new Block { Id = 1, Start = 0x7000, End = 0x7800 };
        var plain = new Block { Id = 2, Start = 0x7800, End = 0x8000 };
        var join = new Block { Id = 3, Start = 0x8000, End = 0x8800 };
        Function.Blocks.AddRange([wide, plain, join]); Function.End = join.End;
        N(Op.Branch, VT.None, N(Op.CmpEq, VT.I1, N(Op.And, VT.I64, number, Constant(1)), Constant(0)));
        Link(entry, wide); Link(entry, plain);

        _block = wide;
        Node produced = N(Op.Call, VT.None, Address(Staging), number, source, result, lease);
        produced.Aux = new CallInfo { Target = ProduceWide.Address, Slots =
            [new(ArgSlotKind.IntReg, 8), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
             new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] };
        Copy(Staging, Backup, Bytes, clearSource: true); Call(Boundary);
        Copy(Backup, Staging, Bytes); Mark();
        Copy(Staging, WideConsumer, Bytes); Call(ConsumeWide, Address(WideConsumer));
        N(Op.Jump, VT.None); Link(wide, join);

        _block = plain;
        StorePair(Call(ProducePair, number, source)); Mark();
        Copy(Staging, LastPair, 16); Call(ConsumePair, Address(LastPair));
        N(Op.Jump, VT.None); Link(plain, join);

        _block = join;
        Node[] captured = Enumerable.Range(0, Bytes / 8).Select(i => N(Op.Load, VT.I64, Address(Staging + i * 8))).ToArray();
        Node observer = N(Op.Call, VT.None, captured);
        observer.Aux = new CallInfo { Target = Boundary.Address,
            Slots = captured.Select((_, i) => new ArgSlot(ArgSlotKind.Stack, i)).ToList() };
        foreach (Node load in captured) load.Addr = observer.Addr;
        N(Op.Return, VT.None, number);
    }

    private static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }

    internal HMethod Rebuild(out List<string> trace, out int moved)
    {
        trace = []; moved = 0;
        // Like the production pipeline, ordinary unobserved staging copies
        // first become SSA. The exact mark extent is used only by splitting;
        // promotion conservatively retains its native address observation.
        _frame = StackPromotion.Run(Function, PromotionExtent); DeadCode.Run(Function);
        var (builder, body) = Build();
        TraceBody(trace, "before", builder, body);
        Action<string>? prior = StackSplitting.Trace; bool detail = StackSplitting.Detail;
        try
        {
            StackSplitting.Trace = trace.Add; StackSplitting.Detail = true;
            for (int round = 0; round < 3; round++)
            {
                int changed = StackSplitting.Run(Function, builder.FrameConflicts, SplitExtent,
                    (call, input) => IsWideBuffer(call, input),
                    (call, input) => IsConsumer(call) || MarkRead(call, input) > 0,
                    reach: builder.ReachThrough);
                trace.Add($"ROUND {round} moved={changed}"); moved += changed;
                if (changed == 0) break;
                _frame = StackPromotion.Run(Function, PromotionExtent); DeadCode.Run(Function);
                (builder, body) = Build(); TraceBody(trace, "after-" + round, builder, body);
            }
        }
        finally { StackSplitting.Trace = prior; StackSplitting.Detail = detail; }
        return body;
    }

    private static void TraceBody(List<string> trace, string phase, HirBuilder builder, HMethod body)
    {
        trace.Add(JsonSerializer.Serialize(new { phase, conflicts = builder.FrameConflicts.Order().ToArray(),
            frame = body.FrameTypes.OrderBy(p => p.Key).Select(p => new { at = p.Key, type = p.Value.Key }), problems = body.Problems }));
        trace.Add(phase + " HIR\n" + HirPrinter.Canonical(body));
    }
    private (HirBuilder, HMethod) Build()
    {
        var lifted = new LiftedMethod { Method = F.Caller, Function = Function, Frame = _frame,
            Abi = F.Analysis.Abi.For(F.Caller, [], []), Normalization = new NormalizeResult() };
        var builder = new HirBuilder(F.Analysis, lifted); HMethod body = builder.Build();
        for (int round = 0; round < 4 && (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined); round++)
        {
            builder = new HirBuilder(F.Analysis, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
            body = builder.Build();
        }
        return (builder, body);
    }
    private int MarkRead(Node call, int input) => ExactMarkRead(call, input,
        call.Aux is CallInfo { Target: MarkAddress } ? _mark : null, Function.Regs);
    private bool IsWideBuffer(Node call, int input) => call.Aux is CallInfo { Target: 0xB100 } && input == 0;
    private bool IsConsumer(Node call) => call.Aux is CallInfo { Target: 0xB300 or 0xB400 };
    private int PromotionExtent(Node call, int input) => IsWideBuffer(call, input) ? Bytes :
        call.Aux is CallInfo { Target: 0xB300 } ? Bytes : call.Aux is CallInfo { Target: 0xB400 } ? 16 : -1;
    private int SplitExtent(Node call, int input)
    { int bytes = MarkRead(call, input); return bytes > 0 ? bytes : PromotionExtent(call, input); }
    private ParamDef[] Arguments() => [new() { Position = 0, Name = "number", Type = F.Long },
        new() { Position = 1, Name = "source", Type = F.Payload.Sig },
        new() { Position = 2, Name = "result", Type = F.Payload.Sig },
        new() { Position = 3, Name = "lease", Type = F.Payload.Sig }];
    private TypeDef ValueType(int index, string name, int bytes)
    {
        var type = new TypeDef { Index = index, Namespace = "MixedFrameRuntime", Name = name, Assembly = F.Host.Assembly,
            IsValueType = true, Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed, Sizes = new RawTypeSizes(checked((uint)(16 + bytes)), bytes, 0, 0) };
        type.Sig = F.Model.Sigs.TypeDef(type); type.Assembly.Types.Add(type); return type;
    }
    private static FieldDef Field(int index, TypeDef owner, string name, TypeSig type, int offset) =>
        new() { Index = index, DeclaringType = owner, Name = name, Type = type, Offset = offset, Attrs = 6 };
    private MethodDef Method(int index, string name, ulong address, TypeSig returned, ParamDef[] parameters)
    {
        var method = new MethodDef { Index = index, Name = name, DeclaringType = F.Host, Address = address,
            ReturnType = returned, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, Parameters = parameters };
        F.Model.MethodsByAddress[address] = [method]; return method;
    }
    private Node Param(int register)
    { Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n; }
    private Node N(Op op, VT type, params Node[] inputs)
    { Node n = Function.NewNode(op, type, _block, inputs); n.Addr = _block.Start + (ulong)Function.NextId * 4; _block.Nodes.Add(n); return n; }
    private Node Constant(long value) { Node n = N(Op.Const, VT.I64); n.Imm = value; return n; }
    private Node Address(int offset) => N(Op.Add, VT.I64, _stack, Constant(offset));
    private Node Projection(Node call, int lane)
    { Node n = N(Op.Proj, VT.I64, call); n.Imm = lane; n.Addr = call.Addr; return n; }
    private Node Call(MethodDef method, params Node[] inputs)
    {
        Node n = N(Op.Call, VT.None, inputs);
        n.Aux = new CallInfo { Target = method.Address, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
        return n;
    }
    private void StorePair(Node call)
    {
        Node lo = Projection(call, CallResult.IntReturn), hi = Projection(call, CallResult.IntReturn2);
        Node first = N(Op.Store, VT.None, Address(Staging), lo), second = N(Op.Store, VT.None, Address(Staging + 8), hi);
        second.Addr = first.Addr;
    }
    private void Copy(int from, int to, int bytes, bool clearSource = false)
    {
        var loads = new List<Node>();
        for (int i = 0; i < bytes / 8; i++)
        {
            Node load = N(Op.Load, VT.I64, Address(from + i * 8));
            if (i > 0) load.Addr = loads[0].Addr + (bytes == 24 && i == 2 ? 4UL : 0UL);
            loads.Add(load);
        }
        if (clearSource)
            for (int i = 0; i < bytes / 8; i++) N(Op.Store, VT.None, Address(from + i * 8), Constant(0));
        ulong firstPc = 0;
        for (int i = 0; i < loads.Count; i++)
        {
            Node store = N(Op.Store, VT.None, Address(to + i * 8), loads[i]);
            if (i == 0) firstPc = store.Addr;
            else store.Addr = firstPc + (bytes == 24 && i == 2 ? 4UL : 0UL);
        }
    }
    private void Mark()
    {
        if (!Marked) return;
        Node call = N(Op.Call, VT.None, Address(Staging));
        call.Aux = new CallInfo { Target = MarkAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
    }
}
