using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using static UnusedMethodInfoInterfaceCases;

internal static class UnusedMethodInfoAcyclicCases
{
    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (kind, isVoid) in new[]
        {
            (ConsumerKind.Void, false), (ConsumerKind.WithArgument, false),
            (ConsumerKind.Void, true), (ConsumerKind.Integer, false),
        })
        {
            var c = new Case(kind, isVoid, nativeChain: true); MoveWarmBranch(c);
            byte register = kind == ConsumerKind.WithArgument ? (byte)2 : (byte)1;
            uint mask = kind == ConsumerKind.Integer ? 1u : 0u;
            Program.Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(c.F.Analysis.Context,
                ConsumerAddress, ConsumerAddress + 64, c.F.Analysis.RangeOf, register, mask, at => at == ThrowAddress),
                "the old forward-only API really rejects the shared earlier epilogue");
            var (builder, before) = c.Build();
            Node[] inputs = c.Consumer.In.ToArray(); string original = c.F.IrSnapshot();
            Program.Check(before.Problems.Count != 0 && builder.TypedInterfaceSearchCollapses.Count == 0,
                "original metadata edge still blocks the interface return-lane proof");
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && original == c.F.IrSnapshot(),
                "acyclic native capture observes the complete unchanged MIR");
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 1 &&
                c.Consumer.In.SequenceEqual(inputs[..^1]) && !c.Consumer.Dead,
                "only MethodInfo input disappears, with original receiver/argument order and call retained");
            DeadCode.Run(c.F.Function);
            var (typed, _) = c.Build();
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.F.Function, typed.TypedInterfaceSearchCollapses,
                c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt) == 1, "unchanged complete lookup proof folds naturally");
            DeadCode.Run(c.F.Function);
            var (_, after) = c.Build();
            HCall[] calls = Program.Expressions(after).OfType<HCall>().ToArray();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any() &&
                calls.Count(x => ReferenceEquals(x.Method, c.ConsumerMethod)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, c.F.Invoke)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, c.F.Stage)) == 1,
                "fresh whole HIR preserves producer, scalar return, interface and consumer effects");
            runtime += UnusedMethodInfoInterfaceRuntime.Verify(c, after);
            positive++;
        }
        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("live native cycle", c => c.Image.Word(ConsumerAddress + 24, Branch(ConsumerAddress + 24, ConsumerAddress + 32))),
            ("unknown native branch", c => c.Image.Word(ConsumerAddress + 36, 0xD61F0100)),
            ("out-of-range condition target", c => c.Image.Word(ConsumerAddress + 32,
                RelocateCondition(c.Image.U32(ConsumerAddress + 32), ConsumerAddress + 32, ConsumerAddress + 64))),
            ("real metadata store", c => c.Image.Word(ConsumerAddress + 12, 0xF9000C01)),
        })
        {
            var c = new Case(nativeChain: true); MoveWarmBranch(c); mutate(c);
            var (builder, _) = c.Build(); string original = c.F.IrSnapshot();
            Program.Check(builder.PlanUnusedMethodInfoInputs().Count == 0 && original == c.F.IrSnapshot(),
                name + ": no metadata trim or diagnostic suppression"); negative++;
        }
        {
            var c = new Case(nativeChain: true); MoveWarmBranch(c);
            var (builder, _) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, "captures original acyclic branch bytes");
            c.Image.Word(ConsumerAddress + 36, Branch(ConsumerAddress + 36, ConsumerAddress + 24));
            string original = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && original == c.F.IrSnapshot(),
                "even another safe DAG cannot substitute for the frozen original native bytes"); negative++;
        }
        {
            var c = new Case(ConsumerKind.Integer, nativeChain: true); MoveWarmBranch(c);
            var (builder, _) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, "captures exact original scalar return ABI");
            builder.ChosenCalls[c.Consumer].Abi.Return = ReturnKind.StructInRegisterPair;
            builder.ChosenCalls[c.Consumer].Abi.ReturnCount = 2;
            builder.ChosenCalls[c.Consumer].Abi.ReturnSize = 16;
            string original = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && original == c.F.IrSnapshot(),
                "acyclic flow cannot replace the scalar return contract or authorize real x1 return overlap"); negative++;
        }
        Console.WriteLine($"UNUSED_METHODINFO_ACYCLIC_SMOKE positive={positive} negative={negative} " +
            $"whole_runtime={runtime} checks={Program.Checks - first}; original_hits_not_claimed");
    }
    // Preserve the original null guard, receiver/real-argument loads and stores,
    // cold initializer and both returns. Only place the warm conditional after
    // their shared suffix, with an explicit jump to the unchanged cold prefix.
    private static void MoveWarmBranch(Case c)
    {
        uint original = c.Image.U32(ConsumerAddress + 8);
        c.Image.Word(ConsumerAddress + 32, RelocateCondition(original, ConsumerAddress + 32, ConsumerAddress + 24));
        c.Image.Word(ConsumerAddress + 36, Branch(ConsumerAddress + 36, ConsumerAddress + 12));
        c.Image.Word(ConsumerAddress + 8, Branch(ConsumerAddress + 8, ConsumerAddress + 32));
    }
    private static uint RelocateCondition(uint word, ulong from, ulong to) =>
        (word & ~0x00FFFFE0u) | ((unchecked((uint)(((long)to - (long)from) / 4)) & 0x7FFFFu) << 5);
    private static uint Branch(ulong from, ulong to) =>
        0x14000000u | (unchecked((uint)(((long)to - (long)from) / 4)) & 0x03FFFFFFu);
}
