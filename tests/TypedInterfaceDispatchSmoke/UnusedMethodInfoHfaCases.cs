using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class UnusedMethodInfoHfaCases
{
    internal const ulong ObserveAddress = 0x8400;
    internal static readonly long[] FloatLanes = [CallResult.FloatLane0, CallResult.Float1Lane0,
        CallResult.Float2Lane0, CallResult.Float3Lane0];

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (int count in new[] { 1, 2, 3, 4 })
        foreach (bool chain in new[] { false, true })
        {
            var c = new Case(count, chain); Fixture f = c.Original.F;
            var (builder, before) = c.Build();
            Program.Check(before.Problems.Count != 0 && builder.TypedInterfaceSearchCollapses.Count == 0 &&
                Program.Expressions(before).OfType<HOpaque>().Any(o => o.Text == "unknown_call_return_x1"),
                "real hidden metadata input initially blocks the interface proof");
            MethodAbi abi = builder.ChosenCalls[c.Original.Consumer].Abi;
            Program.Check(abi.Return == ReturnKind.FloatAggregate && abi.ReturnCount == count &&
                abi.ReturnSize == count * 4 && !abi.ReturnIsDouble,
                "original R4 aggregate is independently classified as the expected HFA");
            Program.Check(ReturnAssignment(c, before).Target is HLocal { Variable.AddressTaken: true },
                "FinishRegisterStruct creates the actual address-taken aggregate return local");
            Node[] originalInputs = c.Original.Consumer.In.ToArray(), observerInputs = c.Observer.In.ToArray();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && UnusedMethodInfoInput.Trim(f.Function, proofs) == 1,
                "only unused GP MethodInfo input is removed while genuine FP aggregate returns remain");
            Program.Check(c.Original.Consumer.In.SequenceEqual(originalInputs[..^1]) &&
                c.Observer.In.SequenceEqual(observerInputs) && c.Lanes.All(n => !n.Dead &&
                    n.Type == VT.I32 && ReferenceEquals(n.In[0], c.Original.Consumer)) &&
                c.Lanes.Select(n => n.Imm).SequenceEqual(FloatLanes.Take(count)) &&
                !c.Original.Consumer.Dead && !c.Observer.Dead && !f.Dispatch.Dead && !f.Argument.In[0].Dead,
                "all actual FP32 lanes and effectful calls retain their exact original identities");
            Program.Check(UnusedMethodInfoInput.Trim(f.Function, proofs) == 0, "HFA metadata snapshot is consumed once");
            DeadCode.Run(f.Function);
            var (typed, _) = c.Build();
            Program.Check(f.Second.Dead && typed.TypedInterfaceSearchCollapses.Count == 1 &&
                TypedInterfaceSearchCollapse.Fold(f.Function, typed.TypedInterfaceSearchCollapses,
                    f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 1,
                "ordinary DCE drops only the unused producer GP lane and unlocks the original interface proof");
            DeadCode.Run(f.Function);
            var (_, after) = c.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(), "whole HFA caller rebuilds without suppressing diagnostics");
            HCall[] calls = Program.Expressions(after).OfType<HCall>().ToArray();
            Program.Check(calls.Count(x => ReferenceEquals(x.Method, c.Original.ConsumerMethod)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, c.ObserverMethod)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, f.Invoke)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, f.Stage)) == 1 &&
                c.Lanes.All(n => !n.Dead) && c.Observer.In.Take(count).SequenceEqual(c.Lanes),
                "the complete returned HFA reaches the downstream observer once through all original lanes");
            if (count == 3) runtime += UnusedMethodInfoHfaRuntime.Verify(c, after);
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Case, HirBuilder, HMethod>)[]
        {
            ("metadata read before overwrite", (c, _, _) => c.Word(4, 0xAA0103F3)),
            ("metadata pointer dereference", (c, _, _) => c.Word(36, 0xBD400020)),
            ("unknown native indirect child", (c, _, _) => c.Word(20, 0xD63F0100)),
            ("wrong native callsite", (c, _, _) => c.Original.Image.Word(c.Original.Consumer.Addr, 0xD63F0100)),
            ("not an HFA return bank", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.Return = ReturnKind.StructInRegisterPair),
            ("zero HFA members", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnCount = 0),
            ("more than four HFA members", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnCount = 5),
            ("wrong HFA byte size", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnSize = 16),
            ("double HFA is outside R4 proof", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnIsDouble = true),
            ("wrong return declaration", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnType = c.Original.F.Long),
            ("fully shared return buffer", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.UsesFullySharedReturnBuffer = true),
            ("fully shared runtime", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.UsesFullySharedRuntime = true),
            ("raw member becomes double", (c, _, _) => c.Fields[1].Type = c.Original.F.Model.Sigs.Primitive(Il2CppTypeEnum.R8)),
            ("raw member becomes integral", (c, _, _) => c.Fields[1].Type = c.Original.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4)),
            ("raw member offset disagrees with cached layout", (c, _, _) => c.Fields[1].Offset += 4),
            ("raw original size changes", (c, _, _) => c.Original.F.Pair.Sizes = new RawTypeSizes(32, 16, 0, 0)),
            ("unregistered original aggregate", (c, _, _) => c.Original.F.Pair.Index = -1),
            ("cached layout changes", (c, _, _) => c.Original.F.Analysis.Layouts.Of(c.Returned).DataSize--),
            ("aggregate target annotation disagrees", (c, _, body) => ReturnAssignment(c, body).Target.Type = c.Original.F.Long),
            ("missing active returned lane", (c, _, _) => c.Lanes[2].Dead = true),
            ("duplicate returned FP lane", (c, _, _) => c.Lanes[2].Imm = c.Lanes[1].Imm),
            ("FP lane outside declared count", (c, _, _) => c.Lanes[2].Imm = CallResult.Float3Lane0),
            ("wrong FP projection bank", (c, _, _) => c.Lanes[2].Imm = CallResult.IntReturn2),
            ("double-width projection", (c, _, _) => c.Lanes[1].Type = VT.I64),
            ("projection outside call result window", (c, _, _) => c.Original.F.Insert(c.Lanes[2], Op.Add, VT.I64,
                c.Original.F.Argument, c.Original.F.Argument)),
            ("additional live GP return cannot be erased", (c, _, _) => c.AddLiveGpReturn()),
        })
        {
            var c = new Case(3, true); var (builder, body) = c.Build(); change(c, builder, body);
            string original = c.Original.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.Original.F.Function, builder.PlanUnusedMethodInfoInputs()) == 0 &&
                c.Original.F.IrSnapshot() == original, name + ": refuse without changing the original MIR"); negative++;
        }

        foreach (var (name, change) in new (string, Action<Case, HirBuilder, HMethod>)[]
        {
            ("native bytes changed after capture", (c, _, _) => c.Word(40, 0xBD400020)),
            ("native child changed after capture", (c, _, _) => c.Original.Image.Word(UnusedMethodInfoChainCases.InnerAddress, 0xAA0103F3)),
            ("original range changed", (c, _, _) => c.Original.Image.FunctionTable[0] =
                new(UnusedMethodInfoInterfaceCases.ConsumerAddress, UnusedMethodInfoInterfaceCases.ConsumerAddress + 60, 0)),
            ("captured HFA count changed", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnCount = 2),
            ("captured HFA precision changed", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnIsDouble = true),
            ("captured member layout changed", (c, _, _) => c.Fields[2].Offset++),
            ("captured field array replaced", (c, _, _) => c.Original.F.Pair.Fields = c.Original.F.Pair.Fields.ToArray()),
            ("captured field type changed", (c, _, _) => c.Fields[2].Type = c.Original.F.Long),
            ("cached layout alignment changed", (c, _, _) => c.Original.F.Analysis.Layouts.Of(c.Returned).Align = 8),
            ("returned local replaced", (c, _, body) => ReturnAssignment(c, body).Target = new HConst(null, c.Returned)),
            ("returned local declaration changed", (c, _, body) => ((HLocal)ReturnAssignment(c, body).Target).Variable.Type = c.Original.F.Long),
            ("aggregate address-taken state changed", (c, _, body) => ((HLocal)ReturnAssignment(c, body).Target).Variable.AddressTaken = false),
            ("FP lane moved", (c, _, _) => { c.Original.Final.Nodes.Remove(c.Lanes[0]); c.Original.Final.Nodes.Add(c.Lanes[0]); }),
            ("actual downstream FP use changed", (c, _, _) => c.Observer.In[2] = c.Lanes[0]),
            ("new live GP return after capture", (c, _, _) => c.AddLiveGpReturn()),
        })
        {
            var c = new Case(3, true); var (builder, body) = c.Build();
            var proofs = builder.PlanUnusedMethodInfoInputs(); Program.Check(proofs.Count == 1, name + ": snapshot exists");
            change(c, builder, body); string original = c.Original.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.Original.F.Function, proofs) == 0 &&
                c.Original.F.IrSnapshot() == original, name + ": stale snapshot preserves every original input/lane"); negative++;
        }
        Console.WriteLine($"UNUSED_METHODINFO_HFA_SMOKE positive={positive} negative={negative} whole_runtime={runtime} checks={Program.Checks - first}");
    }

    private static HAssign ReturnAssignment(Case c, HMethod body) => body.Blocks.SelectMany(b => b.Statements)
        .OfType<HAssign>().Single(a => a.Value is HCall call && ReferenceEquals(call.Method, c.Original.ConsumerMethod));

    internal sealed class Case
    {
        internal readonly UnusedMethodInfoInterfaceCases.Case Original;
        internal readonly TypeSig Returned;
        internal readonly FieldDef[] Fields;
        internal readonly int Count;
        internal readonly MethodDef ObserverMethod;
        internal readonly Node[] Lanes;
        internal readonly Node Observer;
        internal Case(int count = 3, bool chain = true)
        {
            if (count is < 1 or > 4) throw new ArgumentOutOfRangeException(nameof(count));
            Count = count; Original = new(nativeChain: chain); Fixture f = Original.F;
            f.Pair.Name = "Vector" + count; f.Pair.Sizes = new RawTypeSizes((uint)(16 + count * 4), count * 4, 0, 0);
            TypeSig single = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4);
            string[] names = ["X", "Y", "Z", "W"];
            Fields = Enumerable.Range(0, count).Select(i => new FieldDef { Index = i, DeclaringType = f.Pair,
                Name = names[i], Type = single, Offset = 16 + i * 4, Attrs = 6 }).ToArray();
            f.Pair.Fields = Fields; f.Model.Fields = Fields; Returned = f.Pair.Sig;
            Original.ConsumerMethod.Name = "ProduceVector"; Original.ConsumerMethod.ReturnType = Returned;
            ObserverMethod = new MethodDef { Index = f.Model.Methods.Length, Name = "ObserveVector", DeclaringType = f.Host,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = f.Long, Address = ObserveAddress,
                Parameters = [new ParamDef { Position = 0, Name = "value", Type = Returned }] };
            f.Host.Methods = [.. f.Host.Methods, ObserverMethod]; f.Model.Methods = [.. f.Model.Methods, ObserverMethod];
            f.Model.MethodsByAddress[ObserveAddress] = [ObserverMethod];
            Original.Image.FunctionTable.Add(new(ObserveAddress, ObserveAddress + 4, 0));
            Original.Image.FunctionTable.Sort((a, b) => a.Start.CompareTo(b.Start)); Original.Image.Word(ObserveAddress, 0xD65F03C0);
            Node returned = Original.Final.Terminator!; Original.Final.Nodes.Remove(returned);
            Lanes = Enumerable.Range(0, count).Select(i =>
            {
                Node lane = f.Add(Original.Final, Op.Proj, VT.I32, Original.Consumer);
                lane.Imm = FloatLanes[i]; lane.Addr = Original.Consumer.Addr; return lane;
            }).ToArray();
            Observer = f.Add(Original.Final, Op.Call, VT.None, [.. Lanes, f.Constant(Original.Final, 0)]);
            Observer.Aux = new CallInfo { Target = ObserveAddress, Slots = [.. Enumerable.Range(0, count)
                .Select(i => new ArgSlot(ArgSlotKind.FloatReg, i * 4)), new(ArgSlotKind.IntReg, 0)] };
            Original.Image.Word(Observer.Addr, Bl(Observer.Addr, ObserveAddress));
            Node observed = f.Add(Original.Final, Op.Proj, VT.I64, Observer); observed.Imm = CallResult.IntReturn; observed.Addr = Observer.Addr;
            returned.In = [f.Add(Original.Final, Op.Add, VT.I64, returned.In[0], observed)]; Original.Final.Nodes.Add(returned);
            // A complete native R4 HFA producer. Its warm path need not overwrite x1:
            // that GP metadata lane is never read and is not one of the FP results.
            Word(0, 0xA9BF7BF3); Word(4, 0xAA0003F3); Word(8, 0xB40001B3); Word(12, 0xB9401268);
            Word(16, 0x34000088);
            Word(20, chain ? Bl(UnusedMethodInfoInterfaceCases.ConsumerAddress + 20, UnusedMethodInfoChainCases.WrapperAddress) : 0xD503201Fu);
            Word(24, 0x14000003); Word(28, 0xD503201F); Word(32, 0xD503201F);
            uint[] loads = [0xBD401260, 0xBD401661, 0xBD401A62, 0xBD401E63];
            for (int i = 0; i < 4; i++) Word(36 + 4 * i, i < count ? loads[i] : 0xD503201Fu);
            Word(52, 0xA8C17BF3); Word(56, 0xD65F03C0);
            Word(60, Bl(UnusedMethodInfoInterfaceCases.ConsumerAddress + 60, UnusedMethodInfoInterfaceCases.ThrowAddress));
        }
        internal (HirBuilder Builder, HMethod Body) Build() => Original.Build();
        internal void Word(int offset, uint word) => Original.Image.Word(UnusedMethodInfoInterfaceCases.ConsumerAddress + (ulong)offset, word);
        internal void AddLiveGpReturn()
        {
            Fixture f = Original.F;
            Node gp = f.Insert(Lanes[0], Op.Proj, VT.I64, Original.Consumer); gp.Imm = CallResult.IntReturn; gp.Addr = Original.Consumer.Addr;
            f.Insert(Observer, Op.Store, VT.None, f.PayloadNode, gp);
        }
        private static uint Bl(ulong from, ulong to) => 0x94000000u |
            (unchecked((uint)(((long)to - (long)from) / 4)) & 0x03FFFFFFu);
    }
}
