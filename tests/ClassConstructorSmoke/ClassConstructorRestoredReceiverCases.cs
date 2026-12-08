using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

// Constructed MIR with exact direct branches and complete native consumers.
// Both physical helper results cross the guard: x0 as a stale receiver and x1
// as MethodInfo. The real builder must select HArg(-1) itself. No HIR marker,
// semantic cache, native proof outcome or normalization result is injected.
internal static class ClassConstructorRestoredReceiverCases
{
    internal static void Run(JsonElement frozen)
    {
        foreach (bool boolean in new[] { false, true })
        {
            var good = new Case(frozen, boolean);
            var (firstBuilder, before) = good.FirstBuild();
            HCall invocation = good.Invocation(before);
            Program.Check(invocation.This is HArg { Index: -1 } &&
                ReferenceEquals(invocation.ReceiverIndependentTarget, good.Seed.Fixture.After) &&
                before.UnidentifiedNativeCalls.Count == 1 && good.Consumer.In.Length == 2,
                "restored receiver: the real build retains both physical lanes and selects its own exact receiver");
            Program.Check(firstBuilder.PlanUnusedMethodInfoInputs().Count == 1,
                "restored receiver: actual consumer capture proves GP0 and hidden GP1 independently");
            HMethod after = good.BuildCore();
            Program.Check(good.Consumer.In is [var goodReceiver] && ReferenceEquals(goodReceiver, good.Self) &&
                ((CallInfo)good.Consumer.Aux!).Slots.SequenceEqual(new[] { new ArgSlot(ArgSlotKind.IntReg, 0) }) &&
                good.Low.Dead && good.High.Dead && good.LowPhi.Dead && good.HighPhi.Dead && good.Flag.Dead,
                "restored receiver: actual BuildCore commits receiver plus metadata transaction, then ordinary DCE");
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "restored receiver: production rebuild has no invented helper result or guard value");
            good.AssertEffects(after, converted: true);

            foreach (int read in new[] { 0, 1 })
            {
                var bad = new Case(frozen, boolean, readRegister: read);
                var (builder, _) = bad.FirstBuild();
                Node[] inputs = [.. bad.Consumer.In];
                if (read == 1)
                    Program.Check(builder.PlanUnusedMethodInfoInputs().Count == 0,
                        "restored receiver: actual callee hidden-GP1 read refuses the combined capture");
                HMethod body = bad.BuildCore();
                Program.Check(ReferenceEquals(bad.Consumer.In[0], inputs[0]) && !bad.Low.Dead && !bad.Flag.Dead &&
                    (read == 0 || bad.Consumer.In.SequenceEqual(inputs) && !bad.High.Dead),
                    $"restored receiver: GP{read} observation keeps the receiver result and original guard");
                // If the real build cannot restore an observed GP0, the old
                // independent metadata-only proof may still remove GP1. That
                // does not authorize rebinding GP0 or converting its producer.
                bad.AssertEffects(body, converted: false);
            }
            foreach (int retained in new[] { 0, 1 })
            {
                var live = new Case(frozen, boolean, retainedLane: retained);
                _ = live.FirstBuild(); HMethod body = live.BuildCore();
                Program.Check(live.Consumer.In is [var liveReceiver] && ReferenceEquals(liveReceiver, live.Self) &&
                    live.Store is { Dead: false } && (retained == 0 ? !live.Low.Dead : !live.High.Dead) &&
                    !live.Flag.Dead,
                    "restored receiver: real native memory observation keeps its physical result and original guard");
                live.AssertEffects(body, converted: false);
            }
        }

        var noKill = new Case(frozen, boolean: false);
        noKill.Seed.Image.Word(Case.ConsumerPc, 0xD503201FU);
        var (noKillBuilder, noKillBody) = noKill.FirstBuild();
        Program.Check(noKill.Invocation(noKillBody).This is HArg { Index: -1 } &&
            noKillBuilder.PlanUnusedMethodInfoInputs().Count == 0,
            "restored receiver: an untouched GP0 at logical-void RET is not an actual native kill");
        Node[] noKillInputs = [.. noKill.Consumer.In];
        HMethod noKillAfter = noKill.BuildCore();
        Program.Check(noKill.Consumer.In.SequenceEqual(noKillInputs) && !noKill.Low.Dead && !noKill.High.Dead,
            "restored receiver: void signature alone cannot remove either retained physical capture");
        noKill.AssertEffects(noKillAfter, converted: false);

        foreach (var (name, change) in new (string, Action<Case, HCall>)[]
        {
            ("callee GP0 bytes", (c, _) => c.Seed.Image.Word(Case.ConsumerPc, 0xF9400009U)),
            ("callee GP1 bytes", (c, _) => c.Seed.Image.Word(Case.ConsumerPc + 4, 0xAA0103E9U)),
            ("native direct BL", (c, _) => c.Seed.Image.Word(c.Consumer.Addr, 0xD503201FU)),
            ("receiver marker identity", (c, h) => h.ReceiverIndependentTarget = c.Seed.Fixture.Before),
            ("selected receiver expression", (c, h) => h.This = new HConst(null, c.Seed.Fixture.Owner.Sig)),
            ("original incoming Param", (c, _) => c.Self.Imm = 1),
            ("exception scope", (c, _) => c.Consumer.Block!.Scope = 0),
        })
        {
            var c = new Case(frozen, boolean: true); var (builder, body) = c.FirstBuild();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": capture real positive before changing its witness");
            Node[] array = c.Consumer.In; var info = c.Consumer.Aux;
            change(c, c.Invocation(body));
            Program.Check(UnusedMethodInfoInput.Trim(c.Seed.Fixture.Function, proofs) == 0 &&
                ReferenceEquals(c.Consumer.In, array) && ReferenceEquals(c.Consumer.Aux, info),
                name + ": stale proof refuses atomically without changing either input container");
        }
        Console.WriteLine("CLASS_INIT_RESTORED_RECEIVER_CASES_COMPLETE");
    }

    private sealed class Case
    {
        internal const ulong ConsumerPc = ClassConstructorMethodInfoCaptureCases.Case.AfterPc;
        private const ulong Start = ClassConstructorMethodInfoCaptureCases.Case.Root;
        private const ulong Memory = Start + 0x700;
        internal readonly ClassConstructorMethodInfoCaptureCases.Case Seed;
        internal readonly Node Producer, Consumer, Self, Low, High, LowPhi, HighPhi, Flag;
        internal readonly Node? Store;
        private readonly ProgramAnalysis _analysis;
        private readonly MethodPipeline _pipeline;
        private readonly LiftedMethod _lifted;

        internal Case(JsonElement frozen, bool boolean, int readRegister = -1, int retainedLane = -1)
        {
            Seed = new ClassConstructorMethodInfoCaptureCases.Case(frozen);
            ClassInitFixture f = Seed.Fixture; Function function = f.Function;
            f.Caller.Flags &= unchecked((ushort)~MethodDef.Static);
            f.After.Flags = 1; // private, nonvirtual, same owner
            if (boolean) f.After.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
            Self = function.NewNode(Op.Param, VT.I64, null); Self.Imm = 0; function.Params[0] = Self;
            Block head = function.Blocks.Single(); Node[] original = head.Nodes.ToArray();
            Producer = Seed.Producer; Consumer = Seed.Consumer;
            Node klass = Producer.In.Single();
            int producerAt = Array.IndexOf(original, Producer);
            var cold = new Block { Id = 1, Start = Start + 24, End = Start + 32 };
            var join = new Block { Id = 2, Start = Start + 32, End = Start + 52 };
            head.Start = Start; head.End = Start + 24;
            head.Nodes.Clear(); head.Nodes.AddRange(original[..producerAt]);
            foreach (Node node in head.Nodes) { node.Block = head; node.Addr = Start; }
            // The entry native BL still has original GP0 in its unused hidden
            // metadata lane. Retain that real Param use through the first DCE;
            // a bare Param is deliberately outside the metadata source witness.
            head.Nodes.Single(node => node.Aux is CallInfo { Target: ClassConstructorMethodInfoCaptureCases.Case.BeforePc })
                .In = [Self];
            klass.Addr = Start + 8;
            Node warmMetadata = Constant(head, 0, VT.I64, Start + 12);
            Node offset = Constant(head, Program.Layout().CctorFinished, VT.I64, Start + 16);
            Node address = Add(head, Op.Add, VT.I64, Start + 16, klass, offset);
            Flag = Add(head, Op.Load, VT.I32, Start + 16, address);
            Node zero = Constant(head, 0, VT.I32, Start + 20);
            Node condition = Add(head, Op.CmpNe, VT.I1, Start + 20, Flag, zero);
            Add(head, Op.Branch, VT.None, Start + 20, condition);
            Producer.Block = cold; Producer.Addr = cold.Start; ((CallInfo)Producer.Aux!).Target = Program.Tail;
            cold.Nodes.Add(Producer);
            Low = Add(cold, Op.Proj, VT.I64, Producer.Addr, Producer); Low.Imm = CallResult.IntReturn;
            High = Add(cold, Op.Proj, VT.I64, Producer.Addr, Producer); High.Imm = CallResult.IntReturn2;
            Add(cold, Op.Jump, VT.None, cold.End - 4);
            Link(head, join, cold); Link(cold, join);
            LowPhi = function.NewNode(Op.Phi, VT.I64, join, klass, Low); LowPhi.Addr = join.Start;
            HighPhi = function.NewNode(Op.Phi, VT.I64, join, warmMetadata, High); HighPhi.Addr = join.Start;
            join.Phis.Add(LowPhi); join.Phis.Add(HighPhi);
            if (retainedLane >= 0)
            {
                Node location = Constant(join, (long)Memory, VT.I64, join.Start);
                Store = Add(join, Op.Store, VT.None, join.Start + 8, location, retainedLane == 0 ? LowPhi : HighPhi);
            }
            Consumer.Block = join; Consumer.Addr = join.Start + 12; Consumer.In = [LowPhi, HighPhi];
            ((CallInfo)Consumer.Aux!).Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)];
            join.Nodes.Add(Consumer);
            function.Blocks.Clear(); function.Blocks.AddRange([head, cold, join]);
            if (boolean)
            {
                Node result = Add(join, Op.Proj, VT.I64, Consumer.Addr, Consumer); result.Imm = CallResult.IntReturn;
                Node narrowed = Add(join, Op.Trunc, VT.I32, Start + 48, result);
                Node one = Constant(join, 1, VT.I32, Start + 48);
                Node masked = Add(join, Op.And, VT.I32, Start + 48, narrowed, one);
                Node branch = Add(join, Op.CmpEq, VT.I1, Start + 48, masked, zero);
                Add(join, Op.Branch, VT.None, Start + 48, branch);
                var yes = new Block { Id = 3, Start = Start + 52, End = Start + 64 };
                var no = new Block { Id = 4, Start = Start + 64, End = Start + 68 };
                Node metadata = Constant(yes, 0, VT.I64, yes.Start);
                Node effect = Add(yes, Op.Call, VT.None, yes.Start + 4, metadata);
                effect.Aux = new CallInfo { Target = f.Before.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
                Add(yes, Op.Return, VT.None, yes.Start + 8); Add(no, Op.Return, VT.None, no.Start);
                Link(join, no, yes); function.Blocks.AddRange([yes, no]);
            }
            else Add(join, Op.Return, VT.None, Start + 48);
            function.Address = Start; function.End = Start + (boolean ? 68UL : 52UL);
            uint[] code = Enumerable.Repeat(0xD503201FU, checked((int)((function.End - Start) / 4))).ToArray();
            void Word(ulong pc, uint word) => code[checked((int)((pc - Start) / 4))] = word;
            Word(Start, Program.Branch(Start, f.Before.Address, true));
            Word(Start + 4, Adrp(Start + 4, 0x5000)); Word(Start + 8, 0xF9400000U);
            Word(Start + 12, 0xAA1F03E1U); Word(Start + 16, 0xB940E008U);
            Word(Start + 20, 0x35000068U);
            Word(Producer.Addr, Program.Branch(Producer.Addr, Program.Tail, true));
            Word(cold.End - 4, Program.Branch(cold.End - 4, join.Start));
            if (retainedLane >= 0)
            {
                Word(join.Start, Adrp(join.Start, Memory) | 9U);
                Word(join.Start + 4, 0x91000129U | ((uint)Memory & 0xFFFU) << 10);
                Word(join.Start + 8, 0xF9000120U | (uint)retainedLane);
            }
            Word(Consumer.Addr, Program.Branch(Consumer.Addr, ConsumerPc, true));
            Word(Start + 48, boolean ? 0x36000080U : 0xD65F03C0U);
            if (boolean)
            {
                Word(Start + 52, 0xAA1F03E0U);
                Word(Start + 56, Program.Branch(Start + 56, f.Before.Address, true));
                Word(Start + 60, 0xD65F03C0U); Word(Start + 64, 0xD65F03C0U);
            }
            Replace(Start, code);
            Replace(f.Before.Address, [0x90000009U, 0x910C0129U, 0xB900013FU, 0xD65F03C0U]);
            Replace(ConsumerPc,
            [
                readRegister == 0 ? 0xF9400009U : 0xAA1F03E0U,
                readRegister == 1 ? 0xAA0103E9U : 0x90000009U,
                0x910C0129U, 0xB900013FU,
                boolean ? 0x52800020U : 0xD503201FU, 0xD65F03C0U,
            ]);
            _analysis = new ProgramAnalysis(f.Model, Seed.Analysis.Helpers);
            _pipeline = new MethodPipeline(_analysis);
            var normalizer = (Normalizer)typeof(MethodPipeline).GetField("_normalizer", Program.Private)!.GetValue(_pipeline)!;
            NormalizeResult normalized = normalizer.Run(function); DeadCode.Run(function);
            _lifted = new LiftedMethod { Method = f.Caller, Abi = _analysis.Abi.For(f.Caller, [], []),
                Function = function, Normalization = normalized };

            Node Add(Block block, Op op, VT type, ulong pc, params Node[] inputs)
            { Node node = function.NewNode(op, type, block, inputs); node.Addr = pc; block.Nodes.Add(node); return node; }
            Node Constant(Block block, long value, VT type, ulong pc)
            { Node node = Add(block, Op.Const, type, pc); node.Imm = value; return node; }
            void Replace(ulong at, uint[] words)
            {
                Seed.Image.FunctionTable.RemoveAll(range => range.Start == at);
                Seed.Image.Sections.RemoveAll(section => section.Va == at); Seed.Image.Add(at, words);
            }
        }

        internal (HirBuilder Builder, HMethod Body) FirstBuild()
        { var builder = new HirBuilder(_analysis, _lifted); return (builder, builder.Build()); }
        internal HMethod BuildCore() => (HMethod)typeof(MethodPipeline).GetMethod("BuildCoreOf", Program.Private)!
            .Invoke(_pipeline, [_lifted])!;
        internal HCall Invocation(HMethod body) => Program.Expressions(body).OfType<HCall>()
            .Single(call => ReferenceEquals(call.Method, Seed.Fixture.After));
        internal void AssertEffects(HMethod body, bool converted)
        {
            Program.Check(!Producer.Dead && !Consumer.Dead && Producer.Op == Op.Call && Consumer.Op == Op.Call &&
                Producer.Block!.Scope == -1 && Consumer.Block!.Scope == -1 &&
                Producer.Aux is CallInfo { Target: Program.Tail, NoReturn: false } &&
                Consumer.Aux is CallInfo { Target: ConsumerPc, NoReturn: false },
                "restored receiver: both original calls, targets and scopes survive");
            HCall[] calls = Program.Expressions(body).OfType<HCall>().ToArray();
            Program.Check(calls.Count(call => ReferenceEquals(call.Method, Seed.Fixture.After)) == 1 &&
                calls.Count(call => ReferenceEquals(call.Method, Seed.Fixture.Run)) == (converted ? 1 : 0) &&
                body.UnidentifiedNativeCalls.Count == (converted ? 0 : 1),
                "restored receiver: the managed consumer and justified helper representation each execute once");
        }
        private static void Link(Block from, params Block[] targets)
        { foreach (Block target in targets) { from.Succs.Add(target); target.Preds.Add(from); } }
        private static uint Adrp(ulong pc, ulong target)
        {
            uint pages = (uint)(((long)(target & ~0xFFFUL) - (long)(pc & ~0xFFFUL)) >> 12) & 0x1FFFFF;
            return 0x90000000U | (pages & 3) << 29 | (pages >> 2) << 5;
        }
    }
}
