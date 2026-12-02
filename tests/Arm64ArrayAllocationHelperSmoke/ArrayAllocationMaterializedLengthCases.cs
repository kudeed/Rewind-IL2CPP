using System.Reflection;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Prepared source only: do not build or run before the centralized v11 batch gate.
internal static class ArrayAllocationMaterializedLengthCases
{
    internal static void Run()
    {
        using JsonDocument data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        var image = new FixtureImage(data.RootElement);
        Helpers helpers = Program.Identify(image);
        using var output = new EmittedFixtures();
        foreach (var (name, accepted) in new (string, bool)[]
        {
            ("MaterializedArrayLength64", true), ("MaterializedArrayLength32", true),
            ("MaterializedSizeTLength64", false), ("MaterializedUnknownWord64", false),
            ("MaterializedUncheckedPlusOne64", false),
        })
        {
            FnFixture fixture = FnFixture.MaterializedArrayLength(image, helpers, name);
            HMethod body = fixture.Build();
            var expressions = new List<HExpr>();
            foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements))
                FinallyFolding.Visit(statement, expressions.Add);
            if (accepted)
            {
                Program.Check(expressions.OfType<HNewArray>().Count() == 1 &&
                    !expressions.OfType<HOpaque>().Any() && body.Problems.Count == 0,
                    name + ": the original array length supports exactly one allocation");
                HAssign? snapshot = body.Blocks.SelectMany(block => block.Statements).OfType<HAssign>()
                    .FirstOrDefault(assign => assign.Value is HArrayLength);
                Program.Check(snapshot?.Target is HLocal,
                    name + ": exercise a materialized length, not the direct HArrayLength fallback");
                HExpr allocationLength = expressions.OfType<HNewArray>().Single().Length;
                Program.Check(allocationLength is HConv { Kind: HConvKind.U4 }, name + ": preserve the native uint32 conversion");
                HExpr argument = ((HConv)allocationLength).Operand;
                if (argument is HConv { Kind: HConvKind.U8 } extended) argument = extended.Operand;
                Program.Check(argument is HLocal local && snapshot!.Target is HLocal saved && ReferenceEquals(local.Variable, saved.Variable),
                    name + ": allocation consumes the saved length with the native uint32 conversion");
                output.Add(name, fixture, body);
            }
            else
            {
                Program.Check(!expressions.OfType<HNewArray>().Any() &&
                    expressions.OfType<HOpaque>().Count(value => value.Text == "SzArrayNew") == 1 &&
                    body.Problems.Any(problem => problem.Contains("effective length is not proved", StringComparison.Ordinal)),
                    name + ": an unproved native length remains an explicit allocation gap");
            }
        }
        output.RunMaterializedArrayLengthOracle();
        Console.WriteLine("ARRAY_ALLOCATION_MATERIALIZED_LENGTH_SOURCE_CASES_PASS");
    }
}

internal sealed partial class FnFixture
{
    internal static FnFixture MaterializedArrayLength(FixtureImage image, Helpers helpers, string kind)
    {
        var fixture = new FnFixture(image, helpers, kind != "MaterializedUnknownWord64", true, true);
        fixture.Cache(new MetadataUsage(UsageKind.TypeInfo, 0) { Type = fixture._array });
        Function function = fixture.Function;
        fixture._block.End = 0x1040;
        var read = new Block { Id = 1, Start = 0x1040, End = 0x1080 };
        var allocate = new Block { Id = 2, Start = 0x1080, End = 0x10C0 };
        var empty = new Block { Id = 3, Start = 0x10C0, End = 0x1100 };
        function.Blocks.AddRange([read, allocate, empty]);
        Node At(Block block, Op op, VT type, params Node[] inputs)
        {
            Node value = function.NewNode(op, type, block, inputs);
            value.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(value);
            return value;
        }
        Node Constant(Block block, long value, VT type = VT.I64)
        {
            Node node = At(block, Op.Const, type); node.Imm = value; return node;
        }
        Node source = function.NewNode(Op.Param, VT.I64, null); source.Imm = 0; function.Params[0] = source;
        Node present = fixture.Add(Op.CmpNe, VT.I1, source, fixture.Constant(0));
        fixture.Add(Op.Branch, VT.None, present);
        fixture._block.Succs.AddRange([read, empty]); read.Preds.Add(fixture._block); empty.Preds.Add(fixture._block);
        Node address = At(read, Op.Add, VT.I64, source, Constant(read, 0x18));
        VT width = kind == "MaterializedArrayLength32" ? VT.I32 : VT.I64;
        Node length = At(read, Op.Load, width, address);
        if (kind == "MaterializedUncheckedPlusOne64")
            length = At(read, Op.Add, VT.I64, length, Constant(read, 1));
        Node nonempty = At(read, Op.CmpNe, VT.I1, length, Constant(read, 0, width));
        At(read, Op.Branch, VT.None, nonempty);
        read.Succs.AddRange([allocate, empty]); allocate.Preds.Add(read); empty.Preds.Add(read);
        Node klass = At(allocate, Op.SlotValue, VT.I64); klass.Imm = SlotAddress;
        Node effectiveLength = width == VT.I32 ? At(allocate, Op.ZExt, VT.I64, length) : length;
        Node call = At(allocate, Op.Call, VT.None, klass, effectiveLength);
        call.Aux = new CallInfo { Target = kind == "MaterializedSizeTLength64" ? 0x1EF4B38UL : 0x1F2D83CUL,
            Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
        Node result = At(allocate, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
        At(allocate, Op.Return, VT.None, result);
        At(empty, Op.Return, VT.None, Constant(empty, 0));
        return fixture;
    }
}

internal sealed partial class EmittedFixtures
{
    internal void RunMaterializedArrayLengthOracle()
    {
        using var stream = new MemoryStream(); _assembly.Write(stream);
        Type host = Assembly.Load(stream.ToArray()).GetType("Fixture.Host", true)!;
        foreach (string name in _names)
        {
            MethodInfo method = host.GetMethod(name)!;
            foreach (object[]? source in new object[]?[] { null, [], [new object()], [new object(), new object(), new object()] })
            {
                object[]? first = (object[]?)method.Invoke(null, [source]);
                object[]? second = (object[]?)method.Invoke(null, [source]);
                if (source == null || source.Length == 0)
                    Program.Check(first == null && second == null, name + ": null and empty branches bypass allocation and retain their result");
                else
                    Program.Check(first != null && second != null && first.Length == source.Length && second.Length == source.Length &&
                        !ReferenceEquals(first, second) && !ReferenceEquals(first, source) && first.All(value => value == null),
                        name + ": the saved length, fresh allocation, zero initialization and original guard order survive emitted IL");
            }
        }
    }
}
