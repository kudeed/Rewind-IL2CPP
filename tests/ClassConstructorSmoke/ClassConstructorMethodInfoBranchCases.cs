using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Case = ClassConstructorMethodInfoCaptureCases.Case;

internal static class ClassConstructorMethodInfoBranchCases
{
    internal static void Run(JsonElement frozen)
    {
        // Reuse the reviewed full RuntimeClassConstructor helper and the real
        // native unused-input proof. Only the caller/result shape is new.
        foreach (bool negate in new[] { false, true })
        {
            var sample = new Case(frozen, booleanBranch: true, negateBranch: negate);
            var (builder, body) = sample.Build();
            (HBranch branch, HCall invocation) = Nested(body, sample);
            Program.Check(branch.Address != sample.Consumer.Addr &&
                (negate ? branch.Condition is HUnary { Op: HUnaryOp.LogicalNot } : ReferenceEquals(branch.Condition, invocation)) &&
                !body.Blocks.SelectMany(b => b.Statements).Any(s => s.Address == sample.Consumer.Addr &&
                    (s is HEval { Expression: HCall } || s is HAssign { Value: HCall })),
                "nested bool: ordinary Build has already placed the exact call in its branch before planning");
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && UnusedMethodInfoInput.Trim(sample.Fixture.Function, proofs) == 1 &&
                sample.Consumer.In.Length == 0 && !sample.Consumer.Dead && !sample.Producer.Dead,
                "nested bool: trim only the native-proved hidden input, retaining both effects");
            DeadCode.Run(sample.Fixture.Function);
            var (_, after) = sample.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                Calls(after).Count(c => ReferenceEquals(c.Method, sample.Fixture.Run)) == 1 &&
                Calls(after).Count(c => ReferenceEquals(c.Method, sample.Fixture.After)) == 1,
                "nested bool: initializer recovery keeps the conditional call and its single evaluation");
        }

        var compared = new Case(frozen, booleanBranch: true);
        var (comparedBuilder, comparedBody) = compared.Build();
        var (comparedBranch, comparedCall) = Nested(comparedBody, compared);
        var constant = new HConst(false, compared.Fixture.After.ReturnType);
        comparedBranch.Condition = new HCompare(HCompareOp.Eq, comparedCall, constant) { Type = constant.Type };
        var comparedProofs = comparedBuilder.PlanUnusedMethodInfoInputs();
        Program.Check(comparedProofs.Count == 1, "nested bool: an equivalent exact boolean comparison is a bounded position");
        constant.Value = true;
        Program.Check(UnusedMethodInfoInput.Trim(compared.Fixture.Function, comparedProofs) == 0,
            "nested bool: changed comparison truth value invalidates the retained position");

        Reject("real hidden-slot read", sample => { }, readsMetadata: true);
        Reject("wrong GP return lane", sample =>
            sample.Fixture.Function.Blocks[0].Nodes.Single(n => n.Op == Op.Proj &&
                n.In.Length == 1 && ReferenceEquals(n.In[0], sample.Consumer)).Imm = CallResult.IntReturn2);
        Reject("integer return is not the bool contract", sample =>
            sample.Fixture.After.ReturnType = sample.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4));

        RejectHir("same method is not the same invocation", (_, sample, branch, invocation) =>
            branch.Condition = new HCall { Method = invocation.Method, Type = invocation.Type,
                DeclaringType = invocation.DeclaringType, Arguments = invocation.Arguments });
        RejectHir("conditional/multiple invocation is outside the position proof", (_, sample, branch, invocation) =>
            branch.Condition = new HSelect(new HConst(true, sample.Fixture.After.ReturnType), invocation, invocation)
                { Type = sample.Fixture.After.ReturnType });
        RejectHir("duplicated exact HCall object", (body, _, _, invocation) =>
            body.Blocks[0].Statements.Insert(0, new HEval(invocation) { Address = 0 }));
        RejectHir("intervening native effect", (_, sample, _, _) =>
        {
            Function function = sample.Fixture.Function; Block block = sample.Consumer.Block!;
            Node address = function.NewNode(Op.Const, VT.I64, null); address.Imm = (long)Case.Root + 0x300;
            Node value = function.NewNode(Op.Const, VT.I32, null);
            Node store = function.NewNode(Op.Store, VT.None, block, address, value); store.Addr = block.Terminator!.Addr;
            block.Nodes.Insert(block.Nodes.Count - 1, store);
        });

        Stale("branch PC", (_, branch, _) => branch.Address += 4);
        Stale("branch CFG target", (_, branch, _) => (branch.WhenTrue, branch.WhenFalse) = (branch.WhenFalse, branch.WhenTrue));
        Stale("branch native bytes", (sample, branch, _) => sample.Image.Word(branch.Address, 0xD503201FU));
        Console.WriteLine("CLASS_INIT_NESTED_METHODINFO_BRANCH_PASS positive=3 negative=11");

        void Reject(string name, Action<Case> edit, bool readsMetadata = false)
        {
            var sample = new Case(frozen, readsMetadata: readsMetadata, booleanBranch: true); edit(sample);
            var (builder, _) = sample.Build(); string before = sample.Fixture.Snapshot();
            Program.Check(builder.PlanUnusedMethodInfoInputs().Count == 0 && before == sample.Fixture.Snapshot(),
                "nested bool: " + name + " rejects without mutation");
        }
        void RejectHir(string name, Action<HMethod, Case, HBranch, HCall> edit)
        {
            var sample = new Case(frozen, booleanBranch: true); var (builder, body) = sample.Build();
            var (branch, invocation) = Nested(body, sample); edit(body, sample, branch, invocation);
            Program.Check(builder.PlanUnusedMethodInfoInputs().Count == 0 && sample.Consumer.In.Length == 1,
                "nested bool: " + name + " cannot replace an exact emitted position");
        }
        void Stale(string name, Action<Case, HBranch, HCall> edit)
        {
            var sample = new Case(frozen, booleanBranch: true); var (builder, body) = sample.Build();
            var (branch, invocation) = Nested(body, sample); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, "nested bool: capture before " + name + " change");
            edit(sample, branch, invocation);
            Program.Check(UnusedMethodInfoInput.Trim(sample.Fixture.Function, proofs) == 0 && sample.Consumer.In.Length == 1,
                "nested bool: stale " + name + " invalidates the exact invocation proof");
        }
    }

    private static IEnumerable<HCall> Calls(HMethod body)
    {
        var calls = new List<HCall>();
        foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
            FinallyFolding.Visit(statement, expression => { if (expression is HCall call) calls.Add(call); });
        return calls;
    }

    private static (HBranch Branch, HCall Invocation) Nested(HMethod body, Case sample)
    {
        HCall invocation = Calls(body).Single(c => ReferenceEquals(c.Method, sample.Fixture.After));
        HBranch branch = body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().Single();
        return (branch, invocation);
    }
}
