using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class FloatAggregateInterfaceReturnCases
{
    private sealed record CallFixture(Function Function, Node Call, Node[] Used, Dictionary<int, Node> Captured);

    internal static void Run()
    {
        var f = new Fixture();
        var floatType = AddHfaType(f, "FloatPair", Il2CppTypeEnum.R4, 2);
        f.Invoke.ReturnType = floatType.Sig;
        f.Implementation.ReturnType = floatType.Sig;
        MethodAbi abi = f.Analysis.Abi.For(f.Invoke, [], []);
        var layouts = new LayoutCalculator(f.Model);
        TypeLayout layout = layouts.Of(floatType.Sig);
        Program.Check(abi.Return == ReturnKind.FloatAggregate && abi.ReturnCount == 2 &&
            !abi.ReturnIsDouble && abi.ReturnSize == 8, "AAPCS64 classifies two-float interface result as HFA");
        Program.Check(FloatAggregateInterfaceReturn.SupportedAbi(abi) &&
            FloatAggregateInterfaceReturn.ProvesLayout(abi, layout), "exact two-float HFA layout accepted");

        CallFixture good = Make(abi, [CallResult.FloatLane0, CallResult.Float1Lane0]);
        Program.Check(FloatAggregateInterfaceReturn.Proves(good.Function, good.Call, abi, good.Used, good.Captured),
            "both used float HFA members map to v0.s0 and v1.s0");

        CallFixture x0 = Make(abi, [CallResult.IntReturn]);
        Program.Check(!FloatAggregateInterfaceReturn.Proves(x0.Function, x0.Call, abi, x0.Used, x0.Captured),
            "integer x0 is not an HFA result lane");
        CallFixture extra = Make(abi, [CallResult.FloatLane0, CallResult.Float1Lane0, CallResult.Float2Lane0]);
        Program.Check(!FloatAggregateInterfaceReturn.Proves(extra.Function, extra.Call, abi, extra.Used, extra.Captured),
            "v2 is outside a two-member HFA");
        CallFixture wrongType = Make(abi, [CallResult.FloatLane0, CallResult.Float1Lane0], VT.I64);
        Program.Check(!FloatAggregateInterfaceReturn.Proves(wrongType.Function, wrongType.Call, abi,
            wrongType.Used, wrongType.Captured), "wide integer projections are not FP member lanes");
        CallFixture separated = Make(abi, [CallResult.FloatLane0, CallResult.Float1Lane0], separator: true);
        Program.Check(!FloatAggregateInterfaceReturn.Proves(separated.Function, separated.Call, abi,
            separated.Used, separated.Captured), "non-contiguous projection window is refused");

        var doubleFixture = new Fixture();
        var doubleType = AddHfaType(doubleFixture, "DoublePair", Il2CppTypeEnum.R8, 2);
        doubleFixture.Invoke.ReturnType = doubleType.Sig;
        doubleFixture.Implementation.ReturnType = doubleType.Sig;
        MethodAbi doubleAbi = doubleFixture.Analysis.Abi.For(doubleFixture.Invoke, [], []);
        Program.Check(doubleAbi.Return == ReturnKind.FloatAggregate && doubleAbi.ReturnCount == 2 &&
            doubleAbi.ReturnIsDouble && doubleAbi.ReturnSize == 16 &&
            FloatAggregateInterfaceReturn.ProvesLayout(doubleAbi, new LayoutCalculator(doubleFixture.Model).Of(doubleType.Sig)),
            "two-double HFA ABI and layout are exact");
        CallFixture doubles = Make(doubleAbi, [CallResult.FloatLane0, CallResult.FloatLane1,
            CallResult.Float1Lane0, CallResult.Float1Lane1]);
        Program.Check(FloatAggregateInterfaceReturn.Proves(doubles.Function, doubles.Call, doubleAbi,
            doubles.Used, doubles.Captured), "both 64-bit lanes of v0 and v1 are accepted for double HFA");
        CallFixture missingHigh = Make(doubleAbi, [CallResult.FloatLane0, CallResult.FloatLane1,
            CallResult.Float1Lane0, CallResult.Float1Lane1]);
        missingHigh.Captured.Remove(CallResult.FloatLane1);
        Program.Check(!FloatAggregateInterfaceReturn.Proves(missingHigh.Function, missingHigh.Call, doubleAbi,
            missingHigh.Used, missingHigh.Captured), "a used high half must have its exact captured projection");

        var gap = new TypeLayout { Known = true, Size = 8, DataSize = 8, Align = 4,
            Fields = [new FieldSlot(floatType.Fields[0], floatType.Fields[0].Type, 0, 4),
                new FieldSlot(floatType.Fields[1], floatType.Fields[1].Type, 5, 4)] };
        Program.Check(!FloatAggregateInterfaceReturn.ProvesLayout(abi, gap), "interior layout gap is not an HFA");
        Console.WriteLine("FLOAT_AGGREGATE_INTERFACE_RETURN_PASS positive=4 negative=6");
    }

    private static TypeDef AddHfaType(Fixture fixture, string name, Il2CppTypeEnum element, int count)
    {
        int scalar = element == Il2CppTypeEnum.R8 ? 8 : 4;
        var type = new TypeDef { Index = fixture.Model.Types.Length, Namespace = "Fixture", Name = name,
            Assembly = fixture.Pair.Assembly, Flags = TypeDef.SequentialLayout | TypeDef.Sealed };
        type.IsValueType = true;
        type.Sizes = new RawTypeSizes((uint)(16 + scalar * count), scalar * count, 0, 0);
        type.Sig = fixture.Model.Sigs.TypeDef(type);
        TypeSig scalarType = fixture.Model.Sigs.Primitive(element);
        var fields = Enumerable.Range(0, count).Select(i => new FieldDef
        {
            Index = fixture.Model.Fields.Length + i, DeclaringType = type, Name = "V" + i,
            Type = scalarType, Offset = 16 + i * scalar, Attrs = 6,
        }).ToArray();
        type.Fields = fields;
        fixture.Model.Types = [.. fixture.Model.Types, type];
        fixture.Model.Fields = [.. fixture.Model.Fields, .. fields];
        return type;
    }

    private static CallFixture Make(MethodAbi abi, int[] lanes, VT projectionType = VT.I32, bool separator = false)
    {
        var function = new Function { Address = 0x10000, End = 0x10400, Regs = RegisterModel.Arm64 };
        var block = new Block { Id = 0, Start = 0x10000, End = 0x10400 };
        function.Blocks.Add(block);
        Node target = function.NewNode(Op.Param, VT.I64, null); target.Imm = 8; function.Params.Add(8, target);
        var call = function.NewNode(Op.Call, VT.None, block, target);
        call.Addr = 0x10020;
        call.Aux = new CallInfo { Indirect = true, Target = 0, NoReturn = false,
            Slots = [new ArgSlot(ArgSlotKind.Target, 0)] };
        block.Nodes.Add(call);
        var used = new List<Node>(); var captured = new Dictionary<int, Node>();
        for (int i = 0; i < lanes.Length; i++)
        {
            if (separator && i == 1)
            {
                var nop = function.NewNode(Op.Const, VT.I32, block); nop.Addr = call.Addr; block.Nodes.Add(nop);
            }
            var projection = function.NewNode(Op.Proj, projectionType, block, call);
            projection.Imm = lanes[i]; projection.Addr = call.Addr;
            block.Nodes.Add(projection); used.Add(projection); captured.Add(lanes[i], projection);
        }
        return new CallFixture(function, call, used.ToArray(), captured);
    }
}
