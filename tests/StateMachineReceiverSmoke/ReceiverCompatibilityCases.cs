using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Regression for the exclusion guard, not a new proof of a runtime downcast.
// The three production false positives were widened phi receivers on paths
// already selected by a type test or by merged virtual dispatch.
internal static class ReceiverCompatibilityCases
{
    internal static void Run()
    {
        var fixture = new ReceiverFixture(Shape.NoGuard);
        fixture.Normalize();
        var builder = new HirBuilder(fixture.Analysis, new LiftedMethod
        {
            Method = fixture.Caller, Abi = fixture.Analysis.Abi.For(fixture.Caller, [], []),
            Function = fixture.Function, Normalization = fixture.Normalization!
        });
        MethodInfo require = typeof(HirBuilder).GetMethod("RequireCompatibleInstanceReceiver",
            BindingFlags.Instance | BindingFlags.NonPublic)!;
        var body = (HMethod)typeof(HirBuilder).GetField("_h",
            BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(builder)!;
        int nextIndex = 10;
        TypeDef Class(string name, TypeDef parent)
        {
            var type = new TypeDef
            {
                Index = nextIndex++, Assembly = fixture.Owner.Assembly, Namespace = "CompatibilityFixture",
                Name = name, Flags = 1, BaseType = parent.Sig
            };
            type.Sig = fixture.Model.Sigs.TypeDef(type);
            return type;
        }
        TypeDef member = Class("MemberInfo", fixture.ObjectType);
        TypeDef methodBase = Class("MethodBase", member);
        TypeDef methodInfo = Class("MethodInfo", methodBase);
        TypeDef graphic = Class("MaskableGraphic", fixture.ObjectType);
        TypeDef tmp = Class("TMP_Text", graphic);
        TypeDef tmpUi = Class("TextMeshProUGUI", tmp);
        TypeDef text = Class("Text", graphic);

        void Case(string name, HExpr receiver, TypeDef target, bool retained)
        {
            var method = new MethodDef
            {
                Index = 100 + nextIndex++, DeclaringType = target, Name = "Consume", Flags = 6,
                ReturnType = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.Void)
            };
            fixture.Call.Addr += 4;
            int problems = body.Problems.Count, sites = body.SiteProblems.Count;
            HExpr result = (HExpr)require.Invoke(builder, [fixture.Call, method, target.Sig, receiver])!;
            if (retained)
            {
                Program.Check(ReferenceEquals(result, receiver), name + ": preserve original expression, no fabricated cast or receiver");
                Program.Check(body.Problems.Count == problems && body.SiteProblems.Count == sites,
                    name + ": static widening alone is not an incompatibility finding");
            }
            else
            {
                Program.Check(result is HOpaque { Text: "unproven_receiver", Remark: false } marker &&
                    marker.Operands.Length == 1 && ReferenceEquals(marker.Operands[0], receiver),
                    name + ": unrelated receiver still has explicit original-value witness");
                Program.Check(body.Problems.Count == problems + 1 && body.SiteProblems.Count == sites + 1,
                    name + ": unrelated classes retain their reported gap");
            }
        }
        Case("MemberInfo phi -> MethodBase", new HArg(0) { Type = member.Sig }, methodBase, true);
        Case("MaskableGraphic phi -> TMP_Text", new HArg(0) { Type = graphic.Sig }, tmp, true);
        Case("MaskableGraphic phi -> Text", new HArg(0) { Type = graphic.Sig }, text, true);
        Case("MemberInfo -> indirect MethodInfo descendant", new HArg(0) { Type = member.Sig }, methodInfo, true);
        Case("derived TextMeshProUGUI -> TMP_Text", new HArg(0) { Type = tmpUi.Sig }, tmp, true);
        Case("same class", new HArg(0) { Type = text.Sig }, text, true);
        var merged = new HVar { Index = 0, Name = "mergedGraphic", Type = graphic.Sig };
        var mergedUse = new HLocal(merged) { Type = merged.Type };
        Case("widened HLocal snapshot", mergedUse, tmp, true);
        Program.Check(ReferenceEquals(mergedUse.Variable, merged) && ReferenceEquals(merged.Type, graphic.Sig),
            "the merged local and its original type remain untouched");
        var checkedReceiver = new HTypeExpr(HTypeOp.CastClass, methodInfo.Sig,
            new HArg(0) { Type = member.Sig }) { Type = methodInfo.Sig };
        Case("existing checked cast", checkedReceiver, methodBase, true);
        Program.Check(checkedReceiver.Op == HTypeOp.CastClass && checkedReceiver.Operand is HArg,
            "existing cast and its null/invalid-cast behavior remain intact");
        Case("sibling UI classes", new HArg(0) { Type = text.Sig }, tmp, false);
        Case("unrelated reflection/UI", new HArg(0) { Type = member.Sig }, tmp, false);
        Case("state-machine this -> captured owner", new HArg(-1) { Type = fixture.StateMachine.Sig }, fixture.Owner, false);
        var unrelatedLocal = new HVar { Index = 1, Name = "wrongReceiver", Type = fixture.StateMachine.Sig };
        Case("unrelated local snapshot", new HLocal(unrelatedLocal) { Type = unrelatedLocal.Type }, fixture.Owner, false);
        Program.Check(body.Blocks.Count == 0 && body.Locals.Count == 0,
            "argument checks add no statements, locals, effect movement, or receiver rereads");

        Pipeline("base-typed receiver", direction: 1, rejected: false);
        Pipeline("derived-typed receiver", direction: -1, rejected: false);
        Pipeline("unrelated state-machine receiver", direction: 0, rejected: true);
    }

    private static void Pipeline(string name, int direction, bool rejected)
    {
        var fixture = new ReceiverFixture(Shape.NoGuard);
        if (direction > 0) fixture.Owner.BaseType = fixture.StateMachine.Sig;
        if (direction < 0) fixture.StateMachine.BaseType = fixture.Owner.Sig;
        HMethod body = fixture.Build();
        List<HExpr> expressions = Program.Expressions(body);
        HCall[] targets = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, fixture.Callee)).ToArray();
        Program.Check(targets.Length == 1, name + ": public HIR pipeline retains one original target call");
        Program.Check(ReferenceEquals(fixture.Call.In[0], fixture.Stale),
            name + ": compatibility check does not rewrite the original SSA receiver");
        Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Before)) == 1 &&
            expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.After)) == 1,
            name + ": receiver-producing and following effects are each retained once");
        Program.Check(body.Problems.Any(p => p.StartsWith("unproven instance receiver at ", StringComparison.Ordinal)) == rejected,
            name + ": only unrelated class relationship gets the new exclusion diagnostic");
        if (rejected)
            Program.Check(targets[0].This is HOpaque { Text: "unproven_receiver", Remark: false },
                name + ": stale state-machine this is never silently accepted");
        else
        {
            Program.Check(ReferenceEquals(targets[0].This?.Type?.Definition, fixture.StateMachine),
                name + ": preserve the original static receiver type, no invented narrowing proof");
            Program.Check(!expressions.OfType<HOpaque>().Any() && !expressions.OfType<HTypeExpr>().Any(t => t.Op == HTypeOp.CastClass),
                name + ": guard adds neither opaque replacement nor an unchecked cast");
        }
    }
}
