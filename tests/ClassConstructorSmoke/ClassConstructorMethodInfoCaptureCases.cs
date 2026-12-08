using Rewind.Analysis;
using Rewind.Analysis.Abi;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ClassConstructorMethodInfoCaptureCases
{
    internal sealed class Case
    {
        internal const ulong Root = 0x1C5A100, BeforePc = Root + 0x100, AfterPc = Root + 0x120;
        internal readonly ClassInitImage Image;
        internal readonly ClassInitFixture Fixture;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Node Producer, Consumer, Result;
        internal Case(JsonElement frozen, bool readsMetadata = false, bool liveResult = false,
            bool booleanBranch = false, bool negateBranch = true)
        {
            Image = new ClassInitImage(frozen);
            var helpers = new Helpers(); Arm64ClassConstructorShape.Add(Image, Program.Layout(), _ => false, helpers);
            Fixture = new ClassInitFixture(Image, helpers, liveResult ? "live-x0" : "plain");
            // The old HIR-only template did not need vtable-slot metadata.
            // These direct static declarations enter the full exact-signature
            // proof, where default ushort zero means a real slot, not no slot.
            Fixture.Caller.Slot = Fixture.Before.Slot = Fixture.After.Slot = MethodDef.InvalidSlot;
            Function function = Fixture.Function; Block block = function.Blocks.Single();
            function.Address = Root; function.End = block.End = Root + (ulong)block.Nodes.Count * 4;
            block.Start = Root; Fixture.Caller.Address = Root;
            Fixture.Model.MethodsByAddress[Root] = [Fixture.Caller];
            Fixture.Model.MethodsByAddress.Remove(Fixture.Before.Address);
            Fixture.Model.MethodsByAddress.Remove(Fixture.After.Address);
            Fixture.Before.Address = BeforePc; Fixture.After.Address = AfterPc;
            Fixture.Model.MethodsByAddress[BeforePc] = [Fixture.Before];
            Fixture.Model.MethodsByAddress[AfterPc] = [Fixture.After];
            uint[] words = Enumerable.Repeat(0xD503201FU, block.Nodes.Count).ToArray();
            for (int i = 0; i < block.Nodes.Count; i++)
            {
                Node node = block.Nodes[i]; node.Addr = Root + (ulong)i * 4;
                if (node.Aux is CallInfo info)
                {
                    if (info.Target == 0x7000) info.Target = BeforePc;
                    if (info.Target == 0x7100) info.Target = AfterPc;
                    words[i] = Program.Branch(node.Addr, info.Target, true);
                }
                if (node.Op == Op.Return) words[i] = 0xD65F03C0U;
            }
            Producer = Fixture.ConstructorCalls.Single();
            Consumer = block.Nodes.Single(n => n.Aux is CallInfo { Target: AfterPc });
            Result = liveResult ? block.Nodes.Single(n => n.Op == Op.Proj) : booleanBranch
                ? function.NewNode(Op.Proj, VT.I64, block, Producer) : new Node
            {
                Id = block.Nodes.Max(n => n.Id) + 1, Op = Op.Proj, Type = VT.I64,
                In = [Producer], Imm = CallResult.IntReturn, Block = block,
            };
            Result.Addr = Producer.Addr;
            if (!liveResult) block.Nodes.Insert(block.Nodes.IndexOf(Producer) + 1, Result);
            Consumer.In = [Result];
            if (booleanBranch)
            {
                Program.Check(!liveResult, "nested fixture has only the consumer's boolean return");
                TypeSig boolean = Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
                Fixture.Caller.ReturnType = Fixture.After.ReturnType = boolean;
                Node oldReturn = block.Nodes[^1]; block.Nodes.RemoveAt(block.Nodes.Count - 1);
                ulong branchPc = oldReturn.Addr;
                Node Add(Op op, VT type, params Node[] inputs)
                {
                    Node node = function.NewNode(op, type, block, inputs); node.Addr = branchPc;
                    block.Nodes.Add(node); return node;
                }
                Node returned = Add(Op.Proj, VT.I64, Consumer);
                returned.Imm = CallResult.IntReturn; returned.Addr = Consumer.Addr;
                Node narrowed = Add(Op.Trunc, VT.I32, returned);
                Node one = function.NewNode(Op.Const, VT.I32, null); one.Imm = 1;
                Node zero = function.NewNode(Op.Const, VT.I32, null);
                Node masked = Add(Op.And, VT.I32, narrowed, one);
                Node condition = Add(negateBranch ? Op.CmpEq : Op.CmpNe, VT.I1, masked, zero);
                Add(Op.Branch, VT.None, condition);
                Block Arm(int id, ulong start, long value)
                {
                    var arm = new Block { Id = id, Start = start, End = start + 8 };
                    Node constant = function.NewNode(Op.Const, VT.I64, arm); constant.Imm = value; constant.Addr = start;
                    Node ret = function.NewNode(Op.Return, VT.None, arm, constant); ret.Addr = start + 4;
                    arm.Nodes.Add(constant); arm.Nodes.Add(ret); arm.Preds.Add(block); function.Blocks.Add(arm);
                    return arm;
                }
                Block whenTrue = Arm(1, Root + 0x60, 1), whenFalse = Arm(2, branchPc + 4, 0);
                block.Succs.Add(whenTrue); block.Succs.Add(whenFalse); block.End = branchPc + 4;
                function.End = whenTrue.End;
                int originalLength = words.Length;
                Array.Resize(ref words, checked((int)((function.End - Root) / 4)));
                Array.Fill(words, 0xD503201FU, originalLength, words.Length - originalLength);
                words[(branchPc - Root) / 4] = (negateBranch ? 0x36000000U : 0x37000000U) |
                    ((uint)((whenTrue.Start - branchPc) / 4) & 0x3FFFU) << 5;
                words[(whenTrue.Start - Root) / 4] = 0x52800020U; // MOV W0,#1
                words[(whenTrue.Start + 4 - Root) / 4] = 0xD65F03C0U;
                words[(whenFalse.Start - Root) / 4] = 0x52800000U; // MOV W0,#0
                words[(whenFalse.Start + 4 - Root) / 4] = 0xD65F03C0U;
            }
            Image.Add(Root, words);
            Image.Add(BeforePc, [0xD65F03C0U]);
            // The negative reads x0 as an address. A no-argument signature alone
            // must never authorize erasing this real metadata observation.
            // An effectful constant-address store prevents empty-method folding
            // from removing the very HCall whose metadata edge is under review.
            // ADRP X9,page; ADD X9,X9,#0x300; STR WZR,[X9]; RET. The
            // negative substitutes a real LDR X9,[X0] at the first instruction.
            uint[] consumerWords = booleanBranch
                ? [readsMetadata ? 0xF9400009U : 0x90000009U, 0x910C0129U, 0xB900013FU, 0x52800020U, 0xD65F03C0U]
                : [readsMetadata ? 0xF9400009U : 0x90000009U, 0x910C0129U, 0xB900013FU, 0xD65F03C0U];
            Image.Add(AfterPc, consumerWords);
            // Construct the analysis after every model address and native range is
            // final; never depend on stale lazy range/copy caches from the template.
            Analysis = new ProgramAnalysis(Fixture.Model, helpers);
        }
        internal (HirBuilder Builder, HMethod Body) Build()
        {
            var builder = new HirBuilder(Analysis, new LiftedMethod
            {
                Method = Fixture.Caller, Abi = Analysis.Abi.For(Fixture.Caller, [], []),
                Function = Fixture.Function, Normalization = new NormalizeResult(),
            });
            return (builder, builder.Build());
        }
    }

    internal static void Run()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        JsonElement frozen = json.RootElement;
        var good = new Case(frozen); var (builder, before) = good.Build();
        Program.Check(before.UnidentifiedNativeCalls.Count == 1,
            "class-init x0: retained metadata capture leaves the original helper refusal visible");
        var stages = new List<string>();
        var previousSink = UnusedMethodInfoInput.DiagnosticSink;
        IReadOnlyList<UnusedMethodInfoInput> proofs;
        try
        {
            UnusedMethodInfoInput.DiagnosticSink = (_, _, _, call, _, _, _, _, stage) =>
            {
                if (ReferenceEquals(call, good.Consumer)) stages.Add(stage);
            };
            proofs = builder.PlanUnusedMethodInfoInputs();
        }
        finally { UnusedMethodInfoInput.DiagnosticSink = previousSink; }
        Program.Check(proofs.Count == 1,
            "class-init x0: complete effectful native consumer proves one unused hidden input; capture=" +
            string.Join(" -> ", stages));
        Program.Check(UnusedMethodInfoInput.Trim(good.Fixture.Function, proofs) == 1,
            "class-init x0: captured consumer proof commits its exact input transaction");
        Program.Check(!good.Producer.Dead && !good.Consumer.Dead && good.Consumer.In.Length == 0,
            "class-init x0: only the proved consumer input disappears; both effects survive");
        DeadCode.Run(good.Fixture.Function); var (_, after) = good.Build();
        Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
            Program.Expressions(after).OfType<HCall>().Count(c => ReferenceEquals(c.Method, good.Fixture.Run)) == 1,
            "class-init x0: the ordinary void-return gate restores the initializer after real DCE");

        var reads = new Case(frozen, readsMetadata: true); var (readsBuilder, _) = reads.Build();
        string readsBefore = reads.Fixture.Snapshot();
        Program.Check(readsBuilder.PlanUnusedMethodInfoInputs().Count == 0 && readsBefore == reads.Fixture.Snapshot(),
            "class-init x0: real callee hidden-slot consumption rejects a same-signature shortcut");
        var stale = new Case(frozen); var (staleBuilder, _) = stale.Build();
        var staleProofs = staleBuilder.PlanUnusedMethodInfoInputs();
        Program.Check(staleProofs.Count == 1, "class-init x0: capture genuine positive proof before native change");
        stale.Image.Word(Case.AfterPc, 0xF9400009U);
        Program.Check(UnusedMethodInfoInput.Trim(stale.Fixture.Function, staleProofs) == 0 && stale.Consumer.In.Length == 1,
            "class-init x0: changed callee bytes invalidate the existing proof");

        var live = new Case(frozen, liveResult: true); var (liveBuilder, _) = live.Build();
        Program.Check(UnusedMethodInfoInput.Trim(live.Fixture.Function, liveBuilder.PlanUnusedMethodInfoInputs()) == 1,
            "class-init x0: one unused metadata edge may be removed independently of the real return");
        DeadCode.Run(live.Fixture.Function); var (_, liveBody) = live.Build();
        Program.Check(!live.Result.Dead && liveBody.UnidentifiedNativeCalls.Count == 1 &&
            !Program.Expressions(liveBody).OfType<HCall>().Any(c => ReferenceEquals(c.Method, live.Fixture.Run)),
            "class-init x0: an actual surviving x0 return keeps the initializer unconverted");
        var badBranch = new Case(frozen); badBranch.Image.Word(badBranch.Producer.Addr, 0xD503201FU);
        var (badBuilder, _) = badBranch.Build();
        Program.Check(badBuilder.PlanUnusedMethodInfoInputs().Count == 0,
            "class-init x0: caller MIR cannot substitute for the actual native direct branch");
        Console.WriteLine("CLASS_INIT_METHODINFO_CAPTURE_PASS positive=1 negative=4");
        ClassConstructorMethodInfoBranchCases.Run(frozen);
        ClassConstructorMethodInfoGuardRetryCases.Run(frozen);
        ClassConstructorRestoredReceiverCases.Run(frozen);
    }
}
