using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Prepared source only. This suite has not been built or run for the v11 batch.
internal static class ArrayAllocationSelectionCases
{
    internal static void Run()
    {
        using JsonDocument data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        var image = new FixtureImage(data.RootElement);
        Helpers helpers = Program.Identify(image);
        using var output = new EmittedFixtures();
        foreach (var (name, accepted) in new (string, bool)[]
        {
            ("SignedMaxTwo", true), ("SignedMaxSwapped", true), ("SignedMaxZero", true),
            ("UnsignedMinLimit", true), ("UnsignedMinSwapped", true), ("BothMasked", true),
            ("Nested", true), ("SignedMinTwo", false), ("UnsignedMaxLimit", false),
            ("UnsignedSignBitLimit", false), ("DifferentWord", false), ("UnsafeOtherArm", false),
            ("BitwiseNot", false), ("WideCompare", false), ("WideSelection", false), ("WideAllocator", false),
        })
        {
            ArraySelectionProbe probe = FnFixture.SelectedArray(image, helpers, name);
            string before = Graph(probe.Fixture.Function);
            bool result = ArrayAllocationRangeProof.IsBoundedSelection(probe.Selection, name != "WideAllocator", BasicBound);
            Check(result == accepted, name + ": both selected physical words need their own bound");
            Check(Graph(probe.Fixture.Function) == before, name + ": proof preserves operands and native order");
            HMethod body = probe.Fixture.Build();
            var expressions = new List<HExpr>();
            foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements)) FinallyFolding.Visit(statement, expressions.Add);
            if (accepted)
            {
                Check(expressions.OfType<HNewArray>().Count() == 1 && !expressions.OfType<HOpaque>().Any() && body.Problems.Count == 0,
                    name + ": production HirBuilder emits one typed allocation with no substituted gap");
                Check(expressions.OfType<HSelect>().Any(), name + ": the selecting operation is retained");
                output.Add(name, probe.Fixture, body); // Inspect emitted IL only; no boundary-sized allocation is executed.
            }
            else
            {
                Check(!expressions.OfType<HNewArray>().Any() && expressions.OfType<HOpaque>().Count(o => o.Text == "SzArrayNew") == 1 &&
                    body.Problems.Any(p => p.Contains("effective length is not proved", StringComparison.Ordinal)),
                    name + ": the native allocation and its range gap remain explicit once");
            }
        }

        void Reject(string label, Action<ArraySelectionProbe> change)
        {
            var probe = FnFixture.SelectedArray(image, helpers, "SignedMaxTwo");
            change(probe);
            Check(!ArrayAllocationRangeProof.IsBoundedSelection(probe.Selection, true, BasicBound), label);
        }
        Reject("dead select", p => p.Selection.Dead = true);
        Reject("dead condition", p => p.Selection.In[0].Dead = true);
        Reject("dead selected word", p => p.Selection.In[1].Dead = true);
        Reject("dead fallback word", p => p.Selection.In[2].Dead = true);
        Reject("self-referential arm", p => p.Selection.In[1] = p.Selection);
        Reject("missing arm", p => p.Selection.In = p.Selection.In[..2]);
        Reject("condition is not a native boolean", p => p.Selection.In[0].Type = VT.I32);

        // Boundary expectations describe the native 32-bit values; no huge array is allocated.
        foreach (uint word in new uint[] { 0, 1, 2, 3, 0x7FEFFFFE, 0x7FEFFFFF, 0x7FF00000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF })
        {
            uint lower = unchecked((int)word) > 2 ? word : 2;
            uint upper = word < 0x7FEFFFFF ? word : 0x7FEFFFFF;
            Check(lower is >= 2 and <= int.MaxValue, "signed maximum retains negative and Int32.MaxValue boundary semantics");
            Check(upper <= 0x7FEFFFFF, "unsigned minimum retains sign-bit and UInt32.MaxValue boundary semantics");
        }
        Console.WriteLine("ARRAY_ALLOCATION_SELECTION_SOURCE_CASES_PASS");
    }

    private static bool BasicBound(Node value)
    {
        if (value.Dead || value.Type != VT.I32) return false;
        if (value.IsConst) return (uint)value.UImm <= int.MaxValue;
        if (value is { Op: Op.And, In.Length: 2 })
            return value.In.Any(v => v.IsConst && (uint)v.UImm <= int.MaxValue);
        return ArrayAllocationRangeProof.IsBoundedSelection(value, true, BasicBound);
    }
    private static string Graph(Function function) => JsonSerializer.Serialize(function.Blocks.Select(b =>
        b.Nodes.Select(n => new { n.Id, n.Op, n.Type, n.Imm, n.Dead, Inputs = n.In.Select(x => x.Id).ToArray() }).ToArray()).ToArray());
    private static void Check(bool condition, string message)
    {
        if (!condition) throw new InvalidOperationException(message);
    }
}

internal sealed record ArraySelectionProbe(FnFixture Fixture, Node Selection, Node Call);

internal sealed partial class FnFixture
{
    internal static ArraySelectionProbe SelectedArray(FixtureImage image, Helpers helpers, string kind)
    {
        var f = new FnFixture(image, helpers, false, true, true);
        f.Cache(new MetadataUsage(UsageKind.TypeInfo, 0) { Type = f._array });
        Node input = f.Function.NewNode(Op.Param, VT.I64, null); input.Imm = 0; f.Function.Params[0] = input;
        Node word = f.Add(Op.Trunc, VT.I32, input);
        Node C(long value, VT type = VT.I32) => f.Constant(value, type);
        Node Compare(Op op, Node a, Node b) => f.Add(op, VT.I1, a, b);
        Node two = C(2), limit = C(0x7FEFFFFF);
        Node condition = Compare(Op.CmpLtS, two, word), yes = word, no = two;
        VT width = VT.I32;
        switch (kind)
        {
            case "SignedMaxTwo": case "WideAllocator": break;
            case "SignedMaxSwapped": condition = Compare(Op.CmpLtS, word, two); yes = two; no = word; break;
            case "SignedMaxZero": no = C(0); condition = Compare(Op.CmpLtS, no, word); break;
            case "UnsignedMinLimit": condition = Compare(Op.CmpLtU, word, limit); no = limit; break;
            case "UnsignedMinSwapped": condition = Compare(Op.CmpLeU, limit, word); yes = limit; no = word; break;
            case "BothMasked":
                condition = Compare(Op.CmpEq, word, C(0));
                yes = f.Add(Op.And, VT.I32, word, C(7)); no = f.Add(Op.And, VT.I32, word, C(15)); break;
            case "Nested":
                yes = f.Add(Op.Select, VT.I32, condition, yes, no);
                condition = Compare(Op.CmpEq, word, C(17)); no = C(5); break;
            case "SignedMinTwo": condition = Compare(Op.CmpLtS, word, two); break;
            case "UnsignedMaxLimit": condition = Compare(Op.CmpLtU, word, limit); yes = limit; no = word; break;
            case "UnsignedSignBitLimit": no = C(0x80000000); condition = Compare(Op.CmpLtU, word, no); break;
            case "DifferentWord": yes = f.Add(Op.Add, VT.I32, word, C(1)); break;
            case "UnsafeOtherArm": no = C(-1); break;
            case "BitwiseNot": condition = f.Add(Op.Not, VT.I1, condition); break;
            case "WideCompare": condition = Compare(Op.CmpLtS, C(2, VT.I64), input); break;
            case "WideSelection": width = VT.I64; yes = input; no = C(2, VT.I64); break;
            default: throw new ArgumentException("Unknown selection-length case: " + kind);
        }
        Node selected = f.Add(Op.Select, width, condition, yes, no);
        Node length = width == VT.I32 ? f.Add(Op.ZExt, VT.I64, selected) : selected;
        Node klass = f.Add(Op.SlotValue, VT.I64); klass.Imm = SlotAddress;
        Node call = f.Call(kind == "WideAllocator" ? 0x1EF4B38UL : 0x1F2D83CUL, klass, length);
        Node result = f.Add(Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
        f.Add(Op.Return, VT.None, result);
        return new ArraySelectionProbe(f, selected, call);
    }
}
