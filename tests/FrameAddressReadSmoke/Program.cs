using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private static int _checks;
    internal static void Check(bool condition, string message)
    {
        _checks++;
        if (!condition) throw new InvalidOperationException(message);
    }
    private static void Main(string[] args)
    {
        if (args.Length != 0) throw new ArgumentException("No arguments are accepted.");
        int positive = 0, negative = 0, runtime = 0;
        foreach (bool reversedAndShifted in new[] { false, true })
        foreach (bool mixedStatic in new[] { false, true })
        foreach (bool changeAfterMerge in new[] { false, true })
        {
            var graph = new FrameReadGraph(mixedStatic, changeAfterMerge,
                reversedAndShifted ? -208 : -80, reversedAndShifted, globalMetadata: reversedAndShifted);
            string native = graph.F.IrSnapshot(); HMethod body = graph.Build();
            Check(native == graph.F.IrSnapshot(), "typed address recovery must leave MIR unchanged");
            Check(body.Problems.Count == 0 && !Expressions(body).OfType<HOpaque>().Any(),
                "load-only frame/static phi is completely typed: " + string.Join("; ", body.Problems));
            Check(body.Locals.Any(v => v.Type is ByRefSig { ElementType: PrimitiveSig p } &&
                p.Element == Il2CppTypeEnum.R4), "the selected storage remains a ref float until the read");
            runtime += RuntimeChecks.Verify(graph, body);
            positive++;
        }
        foreach (var (name, change) in new (string, Action<FrameReadGraph>)[]
        {
            ("null-address", g => g.AddressPhi.In[0] = g.F.Constant(g.Left, 0)),
            ("partial-field-read", g => g.Read.Type = VT.I16),
            ("cross-field-read", g => g.Read.Type = VT.I64),
            ("different-field-types", g => g.Y.Type = g.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4)),
            ("overlapping-fields", g => g.Y.Offset = 16),
            ("different-exception-scope", g => g.Right.Scope = 2),
            ("unknown-address-use", g => g.EscapeAddress()),
            ("store-through-merged-address", g => g.StoreThroughAddress()),
            ("conflicting-load-widths", g => g.AddWideRead())
        })
        {
            var graph = new FrameReadGraph(false, false); change(graph);
            string before = graph.F.IrSnapshot(); HMethod body = graph.Build();
            Check(before == graph.F.IrSnapshot(), name + ": refusal does not rewrite the native program");
            Check(body.Problems.Count != 0 || Expressions(body).OfType<HOpaque>().Any(),
                name + ": insufficient provenance remains explicit");
            negative++;
        }

        var nonDominating = new FrameReadGraph(true, false);
        nonDominating.MakeStaticRootNonDominating();
        string nonDominatingNative = nonDominating.F.IrSnapshot();
        HMethod nonDominatingBody = nonDominating.Build();
        Check(nonDominating.F.IrSnapshot() == nonDominatingNative &&
            (nonDominatingBody.Problems.Count != 0 || Expressions(nonDominatingBody).OfType<HOpaque>().Any()),
            "a static data load cannot certify a metadata root from another branch");
        negative++;

        foreach (bool globalLiteral in new[] { false, true })
        {
            var selected = new SelectedFrameGraph(globalLiteral);
            string selectedNative = selected.F.IrSnapshot(); HMethod selectedBody = selected.Build();
            Check(selectedNative == selected.F.IrSnapshot(), "selected read retains original native effects");
            Check(selectedBody.Problems.Count == 0 && !Expressions(selectedBody).OfType<HOpaque>().Any(),
                "metadata string cell and out-local are selected at their original load: " +
                string.Join("; ", selectedBody.Problems) + "; frames=" +
                string.Join(", ", selectedBody.FrameTypes.Select(p => p.Key + ":" + p.Value.Key)));
            runtime += RuntimeChecks.Verify(selected, selectedBody);
            positive++;
        }
        foreach (var (name, change) in new (string, Action<SelectedFrameGraph>)[]
        {
            ("raw-address-is-not-metadata", g => g.Literal.Imm += 8),
            ("null-pointer-arm", g => g.Literal.Imm = 0),
            ("partial-reference-read", g => g.Read.Type = VT.I32),
            ("intervening-write", g => g.InterposeWrite()),
            ("escaping-selected-address", g => g.EscapeAddress()),
            ("nonboolean-condition", g => g.Choice.In[0].Type = VT.I64)
        })
        {
            var graph = new SelectedFrameGraph(); change(graph);
            string before = graph.F.IrSnapshot(); HMethod body = graph.Build();
            Check(before == graph.F.IrSnapshot(), name + ": refusal keeps native effects and pointers");
            Check(body.Problems.Count != 0 || Expressions(body).OfType<HOpaque>().Any(),
                name + ": the selected read is not guessed");
            negative++;
        }
        Console.WriteLine($"FRAME_ADDRESS_READ_PASS positive={positive} negative={negative} clr={runtime} checks={_checks} original_hits_claimed=0");
    }
    internal static IEnumerable<HExpr> Expressions(HMethod body) =>
        body.Blocks.SelectMany(b => b.Statements).SelectMany(Expressions);
    private static IEnumerable<HExpr> Expressions(HStmt statement) => statement switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } value } => Walk(value), HBranch b => Walk(b.Condition),
        HThrow { Exception: { } value } => Walk(value), HSwitch s => Walk(s.Value), _ => []
    };
    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HCall c => (c.This is { } receiver ? new[] { receiver } : []).Concat(c.Arguments),
            HField { Object: { } owner } => [owner], HConv c => [c.Operand], HUnary u => [u.Operand],
            HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right], HOpaque o => o.Operands,
            HAddressOf a => [a.Target], HTypeExpr { Operand: { } value } => [value],
            HDeref d => [d.Pointer], HSelect s => [s.Condition, s.WhenTrue, s.WhenFalse], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr item in Walk(child)) yield return item;
    }
}
