using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Runtime;

// Reuse the complete native helper and real unused-MethodInfo consumer fixture.
// Exercise the production post-lift BuildCoreOf stage, including its ordinary
// HirBuilder.Build -> PlanUnusedMethodInfoInputs -> Trim -> DCE transaction.
// No semantic cache, proof list, return-lane permission or guard result is set.
// This is constructed MIR with exact guard/call-site bytes, not a full lifter
// replay; the additional live-result Return/Phi is a defensive refusal case.
internal static class ClassConstructorMethodInfoGuardRetryCases
{
    internal static void Run(JsonElement frozen)
    {
        foreach (bool zeroBranch in new[] { false, true })
        {
            var good = new GuardCase(frozen, zeroBranch);
            HMethod before = good.FirstBuild();
            Program.Check(before.UnidentifiedNativeCalls.Count == 1 &&
                !good.Flag.Dead && good.Branch.Op == Op.Branch && good.Consumer.In.Length == 1,
                "class-init retry: the real metadata Phi initially keeps the physical result and guard live");
            HMethod body = good.BuildCore();
            Program.Check(good.Consumer.In.Length == 0 && good.Result.Dead && good.Phi.Dead && good.Flag.Dead,
                "class-init retry: the actual consumer proof and DCE expose the existing strict guard proof");
            Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(body).OfType<HOpaque>().Any() &&
                !body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().Any(),
                "class-init retry: the production rebuild has neither an invented flag nor an unresolved native effect");
            good.AssertEffects(body, converted: true);

            var reads = new GuardCase(frozen, zeroBranch, readsMetadata: true);
            _ = reads.FirstBuild();
            Node input = reads.Consumer.In.Single();
            HMethod readsBody = reads.BuildCore();
            Program.Check(reads.Consumer.In is [var retained] && ReferenceEquals(retained, input) &&
                !reads.Flag.Dead && reads.Branch.Op == Op.Branch && !reads.Result.Dead,
                "class-init retry: a real callee metadata read cannot trigger the post-trim retry");
            reads.AssertEffects(readsBody, converted: false);

            var live = new GuardCase(frozen, zeroBranch, liveResult: true);
            _ = live.FirstBuild();
            HMethod liveBody = live.BuildCore();
            Program.Check(live.Consumer.In.Length == 0 && !live.Result.Dead && !live.Phi.Dead &&
                !live.Flag.Dead && live.Branch.Op == Op.Branch,
                "class-init retry: successful hidden-input trimming does not authorize dropping a real result use");
            live.AssertEffects(liveBody, converted: false);
        }
        Console.WriteLine("CLASS_INIT_METHODINFO_GUARD_RETRY_CASES_COMPLETE");
    }

    private sealed class GuardCase
    {
        private readonly ClassConstructorMethodInfoCaptureCases.Case _seed;
        private readonly MethodPipeline _pipeline;
        private readonly LiftedMethod _lifted;
        private readonly ProgramAnalysis _analysis;
        private readonly int _scope;
        internal readonly Node Producer, Consumer, Result, Phi, Flag, Branch;

        internal GuardCase(JsonElement frozen, bool zeroBranch, bool readsMetadata = false, bool liveResult = false)
        {
            _seed = new ClassConstructorMethodInfoCaptureCases.Case(frozen, readsMetadata);
            ClassInitFixture fixture = _seed.Fixture;
            Function function = fixture.Function;
            Block head = function.Blocks.Single();
            Node[] original = head.Nodes.ToArray();
            Producer = _seed.Producer; Consumer = _seed.Consumer;
            Node klass = Producer.In.Single();
            Node returned = original.Single(n => n.Op == Op.Return);
            int producerAt = Array.IndexOf(original, Producer);
            int consumerAt = Array.IndexOf(original, Consumer);
            const ulong start = ClassConstructorMethodInfoCaptureCases.Case.Root;
            ulong coldAt = zeroBranch ? start + 28 : start + 20;
            ulong joinAt = zeroBranch ? start + 20 : start + 28;
            var cold = new Block { Id = 1, Start = coldAt, End = coldAt + 8 };
            var join = new Block { Id = 2, Start = joinAt, End = joinAt + 8 };
            head.Start = start; head.End = start + 20;
            head.Nodes.Clear(); head.Nodes.AddRange(original[..producerAt]);
            foreach (Node node in head.Nodes) { node.Block = head; node.Addr = start; }
            klass.Addr = start + 8;
            Producer.Block = cold; Producer.Addr = coldAt;
            ((CallInfo)Producer.Aux!).Target = Program.Tail;
            cold.Nodes.Add(Producer);
            // Case's legacy HIR-only projection was allocated outside NewNode.
            // Replace it here before allocating the new guard graph so every
            // owned node belongs to the real function's unique ID sequence.
            Result = function.NewNode(Op.Proj, VT.I64, cold, Producer);
            Result.Imm = CallResult.IntReturn; Result.Addr = Producer.Addr;
            cold.Nodes.Add(Result);
            join.Nodes.AddRange(original[(consumerAt - 1)..]);
            foreach (Node node in join.Nodes) { node.Block = join; node.Addr = joinAt; }
            returned.Addr = joinAt + 4;
            Node offset = Constant(head, Program.Layout().CctorFinished, VT.I64, start + 12);
            Node address = Add(head, Op.Add, VT.I64, start + 12, klass, offset);
            Flag = Add(head, Op.Load, VT.I32, start + 12, address);
            Node zero = Constant(head, 0, VT.I32, start + 16);
            Node condition = Add(head, zeroBranch ? Op.CmpEq : Op.CmpNe, VT.I1, start + 16, Flag, zero);
            Branch = Add(head, Op.Branch, VT.None, start + 16, condition);
            Add(cold, Op.Jump, VT.None, cold.End - 4);
            if (zeroBranch) Link(head, cold, join); else Link(head, join, cold);
            Link(cold, join);
            Phi = function.NewNode(Op.Phi, VT.I64, join, klass, Result);
            Phi.Addr = joinAt; join.Phis.Add(Phi);
            Consumer.In = [Phi];
            if (liveResult)
            {
                fixture.Caller.ReturnType = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
                returned.In = [Phi];
            }
            function.Blocks.Clear(); function.Blocks.AddRange([head, cold, join]);
            function.Address = start; function.End = Math.Max(cold.End, join.End);
            uint[] code = Enumerable.Repeat(0xD503201FU, checked((int)((function.End - start) / 4))).ToArray();
            void Word(ulong at, uint word) => code[checked((int)((at - start) / 4))] = word;
            Word(start, Program.Branch(start, fixture.Before.Address, link: true));
            Word(start + 4, Adrp(start + 4, 0x5000));
            Word(start + 8, 0xF9400000U);
            Word(Flag.Addr, 0xB940E008U);
            ulong taken = zeroBranch ? cold.Start : join.Start;
            Word(Branch.Addr, (zeroBranch ? 0x34000000U : 0x35000000U) |
                (((uint)(((long)taken - (long)Branch.Addr) / 4) & 0x7FFFFU) << 5) | 8);
            Word(Producer.Addr, Program.Branch(Producer.Addr, Program.Tail, link: true));
            Word(cold.End - 4, Program.Branch(cold.End - 4, join.Start));
            Word(Consumer.Addr, Program.Branch(Consumer.Addr, fixture.After.Address, link: true));
            Word(returned.Addr, 0xD65F03C0U);
            _seed.Image.FunctionTable.RemoveAll(range => range.Start == start);
            _seed.Image.Sections.RemoveAll(section => section.Va == start);
            _seed.Image.Add(start, code);
            _analysis = new ProgramAnalysis(fixture.Model, _seed.Analysis.Helpers);
            _pipeline = new MethodPipeline(_analysis);
            var normalizer = (Normalizer)typeof(MethodPipeline).GetField("_normalizer", Program.Private)!
                .GetValue(_pipeline)!;
            NormalizeResult normalized = normalizer.Run(function);
            DeadCode.Run(function);
            _lifted = new LiftedMethod { Method = fixture.Caller, Function = function,
                Abi = _analysis.Abi.For(fixture.Caller, [], []), Normalization = normalized };
            _scope = Producer.Block!.Scope;

            Node Add(Block block, Op op, VT type, ulong at, params Node[] inputs)
            {
                Node node = function.NewNode(op, type, block, inputs);
                node.Addr = at; block.Nodes.Add(node); return node;
            }
            Node Constant(Block block, long value, VT type, ulong at)
            { Node node = Add(block, Op.Const, type, at); node.Imm = value; return node; }
        }

        internal HMethod FirstBuild()
        {
            string before = Snapshot(_lifted.Function);
            HMethod body = new HirBuilder(_analysis, _lifted).Build();
            Program.Check(before == Snapshot(_lifted.Function),
                "class-init retry: the first real HIR build does not rewrite the input graph");
            return body;
        }

        internal HMethod BuildCore() => (HMethod)typeof(MethodPipeline)
            .GetMethod("BuildCoreOf", Program.Private)!.Invoke(_pipeline, [_lifted])!;

        internal void AssertEffects(HMethod body, bool converted)
        {
            Program.Check(!Producer.Dead && Producer.Op == Op.Call &&
                !Consumer.Dead && Consumer.Op == Op.Call && Producer.Block!.Scope == _scope &&
                Producer.Aux is CallInfo { Target: Program.Tail, NoReturn: false } &&
                Consumer.Aux is CallInfo { Target: ClassConstructorMethodInfoCaptureCases.Case.AfterPc, NoReturn: false },
                "class-init retry: both original effects and the initializer's exception scope remain");
            HStmt[] statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
            int managedInitializers = statements.Count(s => s.Address == Producer.Addr &&
                s is HEval { Expression: HCall call } && ReferenceEquals(call.Method, _seed.Fixture.Run));
            int nativeInitializers = Program.Expressions(body).OfType<HOpaque>()
                .Count(e => e.Text == $"native_0x{Program.Tail:X}");
            Program.Check(converted ? managedInitializers == 1 && nativeInitializers == 0 :
                managedInitializers == 0 && nativeInitializers == 1 && body.UnidentifiedNativeCalls.Count == 1,
                "class-init retry: the initializer is retained exactly once in the justified representation");
            Program.Check(statements.Count(s => s.Address == Consumer.Addr &&
                s is HEval { Expression: HCall call } && ReferenceEquals(call.Method, _seed.Fixture.After)) == 1,
                "class-init retry: the proven consumer still executes once at its original PC");
        }

        private static void Link(Block from, params Block[] to)
        { foreach (Block block in to) { from.Succs.Add(block); block.Preds.Add(from); } }

        private static uint Adrp(ulong pc, ulong target)
        {
            uint pages = (uint)(((long)(target & ~0xFFFUL) - (long)(pc & ~0xFFFUL)) >> 12) & 0x1FFFFF;
            return 0x90000000U | (pages & 3) << 29 | (pages >> 2) << 5;
        }

        private static string Snapshot(Function function) => string.Join(";", function.Blocks.Select(block =>
            $"B{block.Id}/{block.Start}/{block.End}/{block.Scope}/" +
            string.Join(',', block.Preds.Select(b => b.Id)) + "/" + string.Join(',', block.Succs.Select(b => b.Id)) + ":" +
            string.Join('|', block.Phis.Concat(block.Nodes).Select(node =>
                $"{node.Id}/{node.Op}/{node.Type}/{node.Imm}/{node.Addr}/{node.Dead}/{node.Block?.Id}/" +
                string.Join(',', node.In.Select(n => n.Id)) + (node.Aux is CallInfo call
                    ? $"/{call.Target}/{call.Indirect}/{call.Intrinsic}/{call.NoReturn}/" + string.Join(',', call.Slots)
                    : $"/{node.Aux}")))));
    }
}
