using System.Reflection;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Prepared source only: do not build or run before the centralized v11 batch gate.
internal static class ArrayAllocationPhiCases
{
    internal static void Run()
    {
        using JsonDocument data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        var image = new FixtureImage(data.RootElement);
        Helpers helpers = Program.Identify(image);
        using var output = new EmittedFixtures();
        foreach (var (name, accepted) in new (string, bool)[]
        {
            ("ArrayLengthPhi32", true), ("ArrayLengthPhi64", true),
            ("NegativeFallback", false), ("UncheckedLengthPlusOne", false), ("WideAllocator", false),
        })
        {
            ArrayPhiProbe probe = FnFixture.PhiArray(image, helpers, name);
            HMethod body = probe.Fixture.Build();
            var expressions = new List<HExpr>();
            foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements))
                FinallyFolding.Visit(statement, expressions.Add);
            if (accepted)
            {
                Program.Check(expressions.OfType<HNewArray>().Count() == 1 &&
                    !expressions.OfType<HOpaque>().Any() && body.Problems.Count == 0,
                    name + ": only the allocation range gap closes; the guarded original array read remains");
                output.Add(name, probe.Fixture, body);
            }
            else
            {
                Program.Check(!expressions.OfType<HNewArray>().Any() &&
                    expressions.OfType<HOpaque>().Count(value => value.Text == "SzArrayNew") == 1 &&
                    body.Problems.Any(problem => problem.Contains("effective length is not proved", StringComparison.Ordinal)),
                    name + ": the unsafe or unproved allocation remains explicit once");
            }
        }

        bool Constants(Node value) => value.IsConst && (uint)value.UImm <= int.MaxValue;
        ArrayPhiProbe valid = FnFixture.PhiArray(image, helpers, "BothConstants");
        string Graph(Function function) => JsonSerializer.Serialize(function.Blocks.Select(block => new
        {
            block.Id, Preds = block.Preds.Select(value => value.Id).ToArray(), Succs = block.Succs.Select(value => value.Id).ToArray(),
            Nodes = block.Phis.Concat(block.Nodes).Select(value => new
            {
                value.Id, value.Op, value.Type, value.Imm, value.Dead, Inputs = value.In.Select(input => input.Id).ToArray()
            }).ToArray()
        }).ToArray());
        string before = Graph(valid.Fixture.Function);
        Program.Check(ArrayAllocationRangeProof.IsBoundedMerge(valid.Fixture.Function, new Cfg(valid.Fixture.Function), valid.Phi, true, Constants),
            "two independently bounded constants merge without rewriting the branch or producers");
        Program.Check(before == Graph(valid.Fixture.Function), "range proof does not mutate SSA, branch, read, or allocation order");

        void Reject(string label, Action<ArrayPhiProbe> change, bool low32 = true)
        {
            ArrayPhiProbe probe = FnFixture.PhiArray(image, helpers, "BothConstants");
            var cfg = new Cfg(probe.Fixture.Function);
            change(probe);
            Program.Check(!ArrayAllocationRangeProof.IsBoundedMerge(probe.Fixture.Function, cfg, probe.Phi, low32, Constants), label);
        }
        Reject("size_t does not inherit uint32 proof", _ => { }, false);
        Reject("dead phi", probe => probe.Phi.Dead = true);
        Reject("missing phi ownership", probe => probe.Join.Phis.Clear());
        Reject("phi incorrectly placed in ordinary node list", probe => probe.Join.Nodes.Insert(0, probe.Phi));
        Reject("wrong predecessor arity", probe => probe.Join.Preds.RemoveAt(1));
        Reject("duplicate predecessor", probe => probe.Join.Preds[1] = probe.Join.Preds[0]);
        Reject("dead incoming jump", probe => probe.Left.Terminator!.Dead = true);
        Reject("dead incoming value", probe => probe.Phi.In[0].Dead = true);
        Reject("mixed physical widths", probe => probe.Phi.In[1].Type = VT.I32);
        Reject("unowned incoming definition", probe => probe.Left.Nodes.Remove(probe.Phi.In[0]));
        Reject("value from wrong incoming edge", probe => (probe.Phi.In[0], probe.Phi.In[1]) = (probe.Phi.In[1], probe.Phi.In[0]));
        Reject("self-referential phi", probe => probe.Phi.In[0] = probe.Phi);
        Reject("nonreciprocal edge", probe => probe.Left.Succs.Clear());
        Reject("cyclic incoming edge", probe =>
        {
            probe.Join.Succs.Add(probe.Left);
            probe.Left.Preds.Add(probe.Join);
        });
        ArrayPhiProbe unreachable = FnFixture.PhiArray(image, helpers, "BothConstants");
        unreachable.Fixture.Function.Entry.Succs.Remove(unreachable.Left);
        unreachable.Left.Preds.Clear();
        Program.Check(!ArrayAllocationRangeProof.IsBoundedMerge(unreachable.Fixture.Function,
            new Cfg(unreachable.Fixture.Function), unreachable.Phi, true, Constants), "unreachable incoming predecessor");
        output.RunArrayPhiOracle();
        Console.WriteLine("ARRAY_ALLOCATION_PHI_SOURCE_CASES_PASS");
    }
}

internal sealed record ArrayPhiProbe(FnFixture Fixture, Node Phi, Block Left, Block Right, Block Join);

internal sealed partial class FnFixture
{
    internal static ArrayPhiProbe PhiArray(FixtureImage image, Helpers helpers, string kind)
    {
        var fixture = new FnFixture(image, helpers, true, true, true);
        fixture.Cache(new MetadataUsage(UsageKind.TypeInfo, 0) { Type = fixture._array });
        Function function = fixture.Function;
        fixture._block.End = 0x1040;
        var left = new Block { Id = 1, Start = 0x1040, End = 0x1080 };
        var right = new Block { Id = 2, Start = 0x1080, End = 0x10C0 };
        var join = new Block { Id = 3, Start = 0x10C0, End = 0x1100 };
        function.Blocks.AddRange([left, right, join]);
        Node At(Block block, Op op, VT type, params Node[] inputs)
        {
            Node value = function.NewNode(op, type, block, inputs);
            value.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(value);
            return value;
        }
        Node Constant(Block block, long value, VT type)
        {
            Node node = At(block, Op.Const, type); node.Imm = value; return node;
        }
        Node source = function.NewNode(Op.Param, VT.I64, null); source.Imm = 0; function.Params[0] = source;
        Node condition = fixture.Add(Op.CmpNe, VT.I1, source, fixture.Constant(0));
        fixture.Add(Op.Branch, VT.None, condition);
        fixture._block.Succs.AddRange([left, right]); left.Preds.Add(fixture._block); right.Preds.Add(fixture._block);
        VT width = kind == "ArrayLengthPhi32" ? VT.I32 : VT.I64;
        Node yes;
        if (kind == "BothConstants") yes = Constant(left, 2, width);
        else
        {
            Node address = At(left, Op.Add, VT.I64, source, Constant(left, 0x18, VT.I64));
            Node length = At(left, Op.Load, VT.I32, address);
            if (kind == "UncheckedLengthPlusOne") length = At(left, Op.Add, VT.I32, length, Constant(left, 1, VT.I32));
            yes = width == VT.I64 ? At(left, Op.ZExt, VT.I64, length) : length;
        }
        Node no = Constant(right, kind == "NegativeFallback" ? -1 : kind == "BothConstants" ? 3 : 1, width);
        At(left, Op.Jump, VT.None); At(right, Op.Jump, VT.None);
        left.Succs.Add(join); right.Succs.Add(join); join.Preds.AddRange([left, right]);
        Node phi = function.NewNode(Op.Phi, width, join, yes, no); join.Phis.Add(phi);
        Node effectiveLength = width == VT.I32 ? At(join, Op.ZExt, VT.I64, phi) : phi;
        Node klass = At(join, Op.SlotValue, VT.I64); klass.Imm = SlotAddress;
        Node call = At(join, Op.Call, VT.None, klass, effectiveLength);
        call.Aux = new CallInfo { Target = kind == "WideAllocator" ? 0x1EF4B38UL : 0x1F2D83CUL,
            Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
        Node result = At(join, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
        At(join, Op.Return, VT.None, result);
        return new ArrayPhiProbe(fixture, phi, left, right, join);
    }
}

internal sealed partial class EmittedFixtures
{
    internal void RunArrayPhiOracle()
    {
        using var stream = new MemoryStream(); _assembly.Write(stream);
        Type host = Assembly.Load(stream.ToArray()).GetType("Fixture.Host", true)!;
        foreach (string name in _names)
        {
            MethodInfo method = host.GetMethod(name)!;
            foreach (object[]? source in new object[]?[] { null, [], new object[1], new object[3] })
            {
                object[] first = (object[])method.Invoke(null, [source])!;
                object[] second = (object[])method.Invoke(null, [source])!;
                int expected = source?.Length ?? 1;
                Program.Check(first.Length == expected && second.Length == expected &&
                    !ReferenceEquals(first, second) && first.All(value => value == null),
                    name + ": null fallback, true array length, fresh allocation and zero initialization survive emitted IL");
            }
        }
    }
}
