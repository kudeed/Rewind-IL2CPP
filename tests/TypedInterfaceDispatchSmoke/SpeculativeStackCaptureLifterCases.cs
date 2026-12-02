using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

// Native instruction probes for the origin of speculative stack snapshots.
// This does not model a game method, execute emitted CLR code, or grant any HIR
// recovery permission merely because a node has the same address or shape.
internal static class SpeculativeStackCaptureLifterCases
{
    private const ulong Start = 0x1000, Target = 0x2000;
    internal static int MachineCases { get; private set; }

    internal static void Run()
    {
        SpeculativeStackPhiNormalizerCases.Run();
        foreach (bool indirect in new[] { true, false })
        {
            Function loop = Lift(indirect, null, loop: true);
            Node call = Calls(loop).Single();
            Program.Check(loop.Blocks.Any(b => b.Succs.Contains(b)),
                "native loop really requires an unsealed SSA block at capture time");
            CheckMarked(loop, call, "unknown call inside native loop");
            Node stack0 = Info(call).SpeculativeStackInputs!.Single(p => p.Value.Slot == 0).Key;
            Program.Check(ReferenceEquals(stack0.In[0], loop.Params[A64Lifter.VarSp]) &&
                ReferenceEquals(Info(call).SpeculativeStackInputs![stack0].Address, stack0.In[0]),
                "stack0 origin follows the proven trivial SP phi rename, without replacing the load");
            Node real = Nodes(loop).Single(n => n.Op == Op.Load && n.Addr == Start);
            Program.Check(!Info(call).SpeculativeStackInputs!.ContainsKey(real),
                "SSA completion never adds provenance to a genuine native load");
        }

        CheckUnknown("unknown indirect", indirect: true, shape: null);
        CheckUnknown("unknown direct", indirect: false, shape: null);
        CheckUnknown("unknown argument shape with no exact slots", indirect: false,
            shape: new CallShape { Count = 1, Returns = CallReturn.Unknown });

        var stackShape = new CallShape
        {
            Count = 3, Returns = CallReturn.Void,
            Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.Stack, 1), new(ArgSlotKind.Stack, 3)]
        };
        Function withStack = Lift(false, stackShape);
        Node stackCall = Calls(withStack).Single();
        CallInfo stackInfo = Info(stackCall);
        Program.Check(stackInfo.SpeculativeStackInputs == null,
            "known exact stack arguments are real ABI inputs and carry no speculative origin");
        Program.Check(stackInfo.Slots.SequenceEqual(stackShape.Slots!) && stackCall.In.Length == 3,
            "known exact argument order and stack indices stay unchanged");
        Program.Check(stackCall.In[1].Op == Op.Load && stackCall.In[2].Op == Op.Load &&
            Offset(stackCall.In[1].In[0], withStack.Params[A64Lifter.VarSp]) == 8 &&
            Offset(stackCall.In[2].In[0], withStack.Params[A64Lifter.VarSp]) == 24,
            "known ABI stack1 and stack3 still perform their original reads");
        CheckRealRead(withStack, stackCall, "known exact stack arguments");

        var noStackShape = new CallShape
        {
            Count = 1, Returns = CallReturn.Void, Slots = [new(ArgSlotKind.IntReg, 0)]
        };
        Function noStack = Lift(false, noStackShape);
        Node noStackCall = Calls(noStack).Single();
        Program.Check(Info(noStackCall).SpeculativeStackInputs == null &&
            Info(noStackCall).Slots.All(s => s.Kind != ArgSlotKind.Stack),
            "known argument shape without stack slots carries no speculative origin");
        Program.Check(Nodes(noStack).Count(n => n.Op == Op.Load) == 1,
            "known no-stack call adds no artificial load beside the genuine instruction");
        CheckRealRead(noStack, noStackCall, "known no-stack arguments");

        var exactEmpty = new CallShape { Count = 0, Returns = CallReturn.Unknown, Slots = [] };
        Function empty = Lift(false, exactEmpty);
        Node emptyCall = Calls(empty).Single();
        Program.Check(Info(emptyCall).SpeculativeStackInputs == null && emptyCall.In.Length == 0,
            "unknown logical return does not make an exact zero-argument signature speculative");
        Program.Check(Nodes(empty).Count(n => n.Op == Op.Load) == 1,
            "exact empty argument shape leaves only the genuine native read");

        Function two = Lift(true, null, callCount: 2);
        Node[] calls = Calls(two);
        foreach (Node call in calls) CheckMarked(two, call, "per-call origin isolation");
        var first = Info(calls[0]).SpeculativeStackInputs!;
        var second = Info(calls[1]).SpeculativeStackInputs!;
        Program.Check(!ReferenceEquals(first, second) && !first.Keys.Intersect(second.Keys).Any(),
            "two unknown calls own disjoint fresh load objects and separate origin tables");
    }

    private static void CheckUnknown(string label, bool indirect, CallShape? shape)
    {
        Function function = Lift(indirect, shape);
        Node call = Calls(function).Single();
        Program.Check(Info(call).Indirect == indirect &&
            (indirect ? Info(call).Target == 0 : Info(call).Target == Target),
            label + ": original direct/indirect call identity is retained");
        CheckMarked(function, call, label);
        CheckRealRead(function, call, label);
    }

    private static void CheckMarked(Function function, Node call, string label)
    {
        CallInfo info = Info(call);
        Program.Check(info.SpeculativeStackInputs is { Count: 4 },
            label + ": exactly four unknown stack snapshot load origins are recorded");
        Dictionary<Node, (int Slot, Node Address)> marked = info.SpeculativeStackInputs
            ?? throw new InvalidOperationException(label + ": no speculative origin table");
        Program.Check(marked.Values.Select(v => v.Slot).Order().SequenceEqual(new[] { 0, 1, 2, 3 }),
            label + ": origin slots are exactly stack0 through stack3");
        Node sp = function.Params[A64Lifter.VarSp];
        foreach ((Node load, (int Slot, Node Address) origin) in marked)
        {
            Program.Check(load is { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null, Dead: false } &&
                load.Addr == call.Addr && ReferenceEquals(load.Block, call.Block) &&
                ReferenceEquals(origin.Address, load.In[0]),
                label + ": original load and original address objects belong to this call site");
            Program.Check(Offset(origin.Address, sp) == 8 * origin.Slot,
                label + ": snapshot address has the original stack slot offset");
            int[] inputs = Enumerable.Range(0, call.In.Length)
                .Where(i => ReferenceEquals(call.In[i], load)).ToArray();
            Program.Check(inputs.Length == 1 && info.Slots[inputs[0]] == new ArgSlot(ArgSlotKind.Stack, origin.Slot),
                label + ": recorded node is the unique exact stack input of this call");
            Program.Check(call.Block!.Nodes.IndexOf(load) < call.Block.Nodes.IndexOf(call),
                label + ": capture read precedes its own call in the original block");
        }
        Program.Check(info.Slots.Count(s => s.Kind == ArgSlotKind.Stack) == 4 &&
            Enumerable.Range(0, call.In.Length).Where(i => info.Slots[i].Kind == ArgSlotKind.Stack)
                .All(i => marked.TryGetValue(call.In[i], out var origin) && origin.Slot == info.Slots[i].Index),
            label + ": all and only speculative stack inputs have origin entries");
    }

    private static void CheckRealRead(Function function, Node call, string label)
    {
        Node real = Nodes(function).Single(n => n.Op == Op.Load && n.Addr == Start);
        Program.Check(real.Type == VT.I64 && Offset(real.In.Single(), function.Params[A64Lifter.VarSp]) == 8,
            label + ": genuine ldr x0,[sp,#8] remains a native read at its own instruction");
        Program.Check(Info(call).SpeculativeStackInputs?.ContainsKey(real) != true,
            label + ": a genuine native load is never marked, even at the same address as stack1");
        int register = Info(call).Slots.FindIndex(s => s == new ArgSlot(ArgSlotKind.IntReg, 0));
        Program.Check(register >= 0 && ReferenceEquals(call.In[register], real),
            label + ": the real native load remains the captured x0 value");
    }

    private static long? Offset(Node value, Node basis, int depth = 0)
    {
        if (ReferenceEquals(value, basis)) return 0;
        if (depth >= 4 || value.Op != Op.Add || value.In.Length != 2) return null;
        if (value.In[1].IsConst && Offset(value.In[0], basis, depth + 1) is long left)
            return checked(left + value.In[1].Imm);
        if (value.In[0].IsConst && Offset(value.In[1], basis, depth + 1) is long right)
            return checked(right + value.In[0].Imm);
        return null;
    }

    private static CallInfo Info(Node call) => call.Aux as CallInfo
        ?? throw new InvalidOperationException("Expected original CallInfo.");
    private static IEnumerable<Node> Nodes(Function fn) => fn.Blocks.SelectMany(b => b.Nodes);
    private static Node[] Calls(Function fn) => Nodes(fn).Where(n => n.Op == Op.Call).ToArray();

    private static Function Lift(bool indirect, CallShape? shape, int callCount = 1, bool loop = false)
    {
        var image = new CaptureImage(indirect, callCount, loop);
        var lifter = new A64Lifter(new CaptureContext(image, shape));
        Function function = lifter.Lift(Start);
        Program.Check(function.Problems.Count == 0 && lifter.UnsupportedCounts.Count == 0,
            "native stack-capture probe lifts without unsupported instructions");
        Program.Check(Calls(function).Length == callCount,
            "native probe retains exactly the requested call effects");
        MachineCases++;
        return function;
    }

    private sealed class CaptureImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal ulong ProbeEnd => Start + (ulong)Memory.Length;
        internal CaptureImage(bool indirect, int calls, bool loop = false)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = Start; Memory = new byte[(calls + (loop ? 3 : 2)) * 4];
            BinaryPrimitives.WriteUInt32LittleEndian(Memory, 0xF94007E0U); // ldr x0,[sp,#8]
            for (int i = 0; i < calls; i++)
            {
                ulong pc = Start + (ulong)(i + 1) * 4;
                uint word = indirect ? 0xD63F0200U : 0x94000000U | (uint)((Target - pc) / 4); // blr x16 / bl 0x2000
                BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((i + 1) * 4), word);
            }
            if (loop)
            {
                if (calls != 1) throw new ArgumentOutOfRangeException(nameof(calls));
                // cbnz x19, Start+4: SP reaches the call through an incomplete loop phi.
                uint branch = 0xB5000000U | (0x7FFFFU << 5) | 19U;
                BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((calls + 1) * 4), branch);
            }
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((calls + (loop ? 2 : 1)) * 4), 0xD65F03C0U); // ret
            Sections.Add(new ImageSection(".text", Start, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        }
    }

    private sealed class CaptureContext(CaptureImage image, CallShape? shape) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == Start || address == Target;
        public ulong NextFunctionStart(ulong address) => image.ProbeEnd;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => target == Target ? shape : null;
        public CallReturn ReturnOf(ulong target) => CallReturn.Unknown;
    }
}
