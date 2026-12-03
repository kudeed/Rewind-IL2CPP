using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class UnusedMethodInfoPairCases
{
    internal const ulong ObserveAddress = 0x8400;
    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (bool generic in new[] { false, true })
            foreach (bool chain in new[] { false, true })
            {
                var c = new Case(generic, chain); Fixture f = c.Original.F;
                var (builder, before) = c.Build();
                Program.Check(before.Problems.Count != 0 && builder.TypedInterfaceSearchCollapses.Count == 0 &&
                    Program.Expressions(before).OfType<HOpaque>().Any(o => o.Text == "unknown_call_return_x1"),
                    "original metadata input keeps strict interface result diagnostics");
                MethodAbi abi = builder.ChosenCalls[c.Original.Consumer].Abi;
                Program.Check(abi.Return == ReturnKind.StructInRegisterPair && abi.ReturnSize == 16 && abi.ReturnCount == 1 &&
                    !Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCallsAcyclic(f.Analysis.Context,
                        UnusedMethodInfoInterfaceCases.ConsumerAddress, UnusedMethodInfoInterfaceCases.ConsumerAddress + 64,
                        f.Analysis.RangeOf, 1, 3), "old outside-return entry still rejects a genuine x1 result lane");
                Node[] originalInputs = c.Original.Consumer.In.ToArray(); Node[] observerInputs = c.Observer.In.ToArray();
                var proofs = builder.PlanUnusedMethodInfoInputs();
                Program.Check(proofs.Count == 1 && UnusedMethodInfoInput.Trim(f.Function, proofs) == 1,
                    "actual root overwrite plus complete closed pair ABI removes one metadata input");
                Program.Check(c.Original.Consumer.In.SequenceEqual(originalInputs[..^1]) &&
                    c.Observer.In.SequenceEqual(observerInputs) && !c.Low.Dead && !c.High.Dead &&
                    ReferenceEquals(c.Low.In[0], c.Original.Consumer) && ReferenceEquals(c.High.In[0], c.Original.Consumer) &&
                    !c.Original.Consumer.Dead && !c.Observer.Dead && !f.Dispatch.Dead && !f.Argument.In[0].Dead,
                    "both real returned lanes, complete consumer and all original effectful calls remain identical");
                Program.Check(UnusedMethodInfoInput.Trim(f.Function, proofs) == 0, "pair metadata proof is consumed once");
                DeadCode.Run(f.Function);
                var (typed, _) = c.Build();
                Program.Check(f.Second.Dead && typed.TypedInterfaceSearchCollapses.Count == 1 &&
                    TypedInterfaceSearchCollapse.Fold(f.Function, typed.TypedInterfaceSearchCollapses,
                        f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 1,
                    "ordinary DCE retires only producer's unused extra x1 and the original lookup proof succeeds");
                DeadCode.Run(f.Function);
                var (_, after) = c.Build();
                Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                    !Program.Expressions(after).OfType<HOpaque>().Any(), "whole pair body rebuilds without diagnostic suppression");
                HCall[] calls = Program.Expressions(after).OfType<HCall>().ToArray();
                Program.Check(calls.Count(x => ReferenceEquals(x.Method, c.Original.ConsumerMethod)) == 1 &&
                    calls.Count(x => ReferenceEquals(x.Method, c.ObserverMethod)) == 1 &&
                    calls.Count(x => ReferenceEquals(x.Method, f.Invoke)) == 1 &&
                    calls.Count(x => ReferenceEquals(x.Method, f.Stage)) == 1 &&
                    !c.Low.Dead && !c.High.Dead && c.Observer.In.Take(2).SequenceEqual(new[] { c.Low, c.High }),
                    "complete original pair is passed to the downstream call with both native lanes still live");
                runtime += UnusedMethodInfoPairRuntime.Verify(c, after); positive++;
            }

        foreach (var (name, change) in new (string, Action<Case, HirBuilder, HMethod>)[]
        {
            ("warm path retains incoming x1", (c, _, _) => c.Word(32, 0xD65F03C0)),
            ("root reads x1 before overwrite", (c, _, _) => c.Word(4, 0xAA0103F3)),
            ("root stores real metadata", (c, _, _) => c.Word(4, 0xF9000261)),
            ("partial root MOVK", (c, _, _) => c.Word(32, 0xF2800021)),
            ("ordinary child RET is no overwrite", (c, _, _) => c.Original.Image.Word(UnusedMethodInfoChainCases.InnerAddress, 0xD65F03C0)),
            ("unknown indirect child", (c, _, _) => c.Word(20, 0xD63F0100)),
            ("wrong declared pair size", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnSize = 8),
            ("ReturnCount cannot be confused with GP lane count", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnCount = 2),
            ("HFA policy is not a pair", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.Return = ReturnKind.FloatAggregate),
            ("fully shared return buffer", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.UsesFullySharedReturnBuffer = true),
            ("fully shared runtime", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.UsesFullySharedRuntime = true),
            ("wrong return declaration identity", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnType = c.Original.F.Long),
            ("raw source field offset changed before capture", (c, _, _) => c.Original.F.PairFields[0].Offset += 8),
            ("raw source owner layout grew before capture", (c, _, _) => c.Original.F.Pair.Sizes = new RawTypeSizes(40, 24, 0, 0)),
            ("unbound raw return type", (c, _, _) => c.Original.F.Pair.Index = -1),
            ("raw variable belongs to another lexical owner", (c, _, _) =>
            {
                var foreign = new GenericParam { Index = 999, Position = 0, OwnerType = c.Original.F.Host };
                c.Original.F.Host.GenericParameters = [foreign];
                c.Original.F.PairFields[0].Type = c.Original.F.Model.Sigs.GenericParam(foreign);
            }),
            ("old intern key cannot hide changed closed arguments", (c, _, _) =>
                ((GenericInstSig)c.Returned).Arguments[0] = c.Original.F.Model.Sigs.Primitive(Il2CppTypeEnum.I8)),
            ("used pair layout mutated before capture", (c, _, _) => c.Original.F.Analysis.Layouts.Of(c.Returned).DataSize--),
            ("captured pair local is no longer the actual returned type", (c, _, body) =>
                PairAssignment(c, body).Target.Type = c.Original.F.Long),
            ("one actual return lane has no live use", (c, _, _) => c.Observer.In[1] = c.Low),
            ("live secondary projection is an FP lane", (c, _, _) => c.High.Imm = CallResult.FloatLane0),
            ("duplicate live integer return lane", (c, _, _) => c.High.Imm = CallResult.IntReturn),
            ("projection moved outside the contiguous call result window", (c, _, _) =>
                c.Original.F.Insert(c.High, Op.Add, VT.I64, c.Low, c.Low)),
        })
        {
            bool recordedLayout = name is "raw source field offset changed before capture" or
                "raw source owner layout grew before capture";
            var c = new Case(generic: !recordedLayout, chain: true); var (builder, body) = c.Build();
            change(c, builder, body); string original = c.Original.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.Original.F.Function, builder.PlanUnusedMethodInfoInputs()) == 0 &&
                c.Original.F.IrSnapshot() == original, name + ": refuse without changing original MIR"); negative++;
        }

        foreach (var (name, change) in new (string, Action<Case, HirBuilder, HMethod>)[]
        {
            ("native root bytes after its kill", (c, _, _) => c.Word(40, 0x79404661)),
            ("native child overwrite", (c, _, _) => c.Original.Image.Word(UnusedMethodInfoChainCases.InnerAddress, 0x52800041)),
            ("root range changed", (c, _, _) => c.Original.Image.FunctionTable[0] =
                new(UnusedMethodInfoInterfaceCases.ConsumerAddress, UnusedMethodInfoInterfaceCases.ConsumerAddress + 60, 0)),
            ("native BL changed", (c, _, _) => c.Original.Image.Word(c.Original.Consumer.Addr, 0xD63F0100)),
            ("pair ABI count changed", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.ReturnCount = 2),
            ("pair return buffer added", (c, b, _) => b.ChosenCalls[c.Original.Consumer].Abi.Params.Add(
                new AbiParam(ParamRole.ReturnBuffer, -1, c.Returned, PassKind.Integer, 8, false, 8))),
            ("raw generic arguments changed with stale key", (c, _, _) =>
                ((GenericInstSig)c.Returned).Arguments[0] = c.Original.F.Long),
            ("generic parameter ownership", (c, _, _) => c.Original.F.Pair.GenericParameters[0].OwnerType = c.Original.F.Host),
            ("raw source field type", (c, _, _) => c.Original.F.PairFields[0].Type = c.Original.F.Long),
            ("raw token field offset", (c, _, _) => c.Original.F.PairFields[1].Offset++),
            ("raw sibling field attributes", (c, _, _) => c.Original.F.PairFields[1].Attrs |= FieldDef.Static),
            ("raw field array replaced", (c, _, _) => c.Original.F.Pair.Fields = c.Original.F.Pair.Fields.ToArray()),
            ("raw generic parameter array replaced", (c, _, _) => c.Original.F.Pair.GenericParameters = c.Original.F.Pair.GenericParameters.ToArray()),
            ("raw packing changed", (c, _, _) => c.Original.F.Pair.PackingSize = 1),
            ("raw instance size changed", (c, _, _) => c.Original.F.Pair.Sizes = new RawTypeSizes(40, 24, 0, 0)),
            ("source reference becomes a value type", (c, _, _) => c.Original.F.Payload.IsValueType = true),
            ("cached field array changed", (c, _, _) => c.Original.F.Analysis.Layouts.Of(c.Returned).Fields =
                c.Original.F.Analysis.Layouts.Of(c.Returned).Fields.ToArray()),
            ("cached layout alignment changed", (c, _, _) => c.Original.F.Analysis.Layouts.Of(c.Returned).Align = 1),
            ("pair destination replaced", (c, _, body) => PairAssignment(c, body).Target = new HConst(null, c.Returned)),
            ("pair local type changed", (c, _, body) => ((HLocal)PairAssignment(c, body).Target).Variable.Type = c.Original.F.Long),
            ("second returned lane changed", (c, _, _) => c.High.Imm = CallResult.FloatLane0),
            ("first returned lane moved", (c, _, _) => { c.Original.Final.Nodes.Remove(c.Low); c.Original.Final.Nodes.Add(c.Low); }),
            ("actual high lane consumer changed", (c, _, _) => c.Observer.In[1] = c.Low),
            ("extra high lane effect user", (c, _, _) => c.Original.F.Insert(c.Observer, Op.Store, VT.None, c.Original.F.PayloadNode, c.High)),
        })
        {
            var c = new Case(generic: true, chain: true); var (builder, body) = c.Build();
            var proofs = builder.PlanUnusedMethodInfoInputs(); Program.Check(proofs.Count == 1, name + ": initial proof exists");
            change(c, builder, body); string original = c.Original.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.Original.F.Function, proofs) == 0 && c.Original.F.IrSnapshot() == original,
                name + ": stale proof cannot remove input or return lanes"); negative++;
        }
        Console.WriteLine($"UNUSED_METHODINFO_PAIR_SMOKE positive={positive} negative={negative} whole_runtime={runtime} checks={Program.Checks - first}");
    }

    private static HAssign PairAssignment(Case c, HMethod body) => body.Blocks.SelectMany(b => b.Statements)
        .OfType<HAssign>().Single(a => a.Value is HCall call && ReferenceEquals(call.Method, c.Original.ConsumerMethod));

    internal sealed class Case
    {
        internal readonly UnusedMethodInfoInterfaceCases.Case Original;
        internal readonly TypeSig Returned;
        internal readonly bool Generic;
        internal readonly MethodDef ObserverMethod;
        internal readonly Node Low, High, Observer;
        internal Case(bool generic = false, bool chain = true)
        {
            Generic = generic; Original = new(nativeChain: chain); Fixture f = Original.F;
            f.PairFields[0].Name = "Source"; f.PairFields[1].Name = "Token";
            f.PairFields[0].Type = f.Payload.Sig; f.PairFields[1].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
            if (generic)
            {
                f.Pair.Name = "Carrier`1";
                var parameter = new GenericParam { Index = 701, Position = 0, OwnerType = f.Pair, Name = "T" };
                f.Pair.GenericParameters = [parameter]; f.PairFields[0].Type = f.Model.Sigs.GenericParam(parameter);
                Returned = f.Model.Sigs.GenericInst(f.Pair, [f.Payload.Sig]);
            }
            else Returned = f.Pair.Sig;
            Original.ConsumerMethod.Name = generic ? "ProduceGeneric" : "ProducePair";
            Original.ConsumerMethod.ReturnType = Returned;
            ObserverMethod = new MethodDef
            {
                Index = f.Model.Methods.Length, Name = generic ? "ObserveGeneric" : "ObservePair", DeclaringType = f.Host,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = f.Long, Address = ObserveAddress,
                Parameters = [new ParamDef { Position = 0, Name = "value", Type = Returned }],
            };
            f.Host.Methods = [.. f.Host.Methods, ObserverMethod]; f.Model.Methods = [.. f.Model.Methods, ObserverMethod];
            f.Model.MethodsByAddress[ObserveAddress] = [ObserverMethod];
            Original.Image.FunctionTable.Add(new(ObserveAddress, ObserveAddress + 4, 0));
            Original.Image.FunctionTable.Sort((a, b) => a.Start.CompareTo(b.Start)); Original.Image.Word(ObserveAddress, 0xD65F03C0);
            Node returned = Original.Final.Terminator!; Original.Final.Nodes.Remove(returned);
            Low = f.Add(Original.Final, Op.Proj, VT.I64, Original.Consumer); Low.Imm = CallResult.IntReturn; Low.Addr = Original.Consumer.Addr;
            High = f.Add(Original.Final, Op.Proj, VT.I64, Original.Consumer); High.Imm = CallResult.IntReturn2; High.Addr = Original.Consumer.Addr;
            Observer = f.Add(Original.Final, Op.Call, VT.None, Low, High, f.Constant(Original.Final, 0));
            Observer.Aux = new CallInfo { Target = ObserveAddress,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            Original.Image.Word(Observer.Addr, Bl(Observer.Addr, ObserveAddress));
            Node observed = f.Add(Original.Final, Op.Proj, VT.I64, Observer); observed.Imm = CallResult.IntReturn; observed.Addr = Observer.Addr;
            returned.In = [f.Add(Original.Final, Op.Add, VT.I64, returned.In[0], observed)]; Original.Final.Nodes.Add(returned);
            Word(0, 0xA9BF7BF3); Word(4, 0xAA0003F3); // save x19/LR and retain the original receiver
            Word(8, 0xB4000173); Word(12, 0xB9401268); // null throws; receiver chooses warm/cold path
            Word(16, 0x34000088);
            Word(20, chain ? Bl(UnusedMethodInfoInterfaceCases.ConsumerAddress + 20, UnusedMethodInfoChainCases.WrapperAddress) : 0xAA1F03E1u);
            Word(24, 0x14000003); Word(28, 0xD503201F); Word(32, 0xAA1F03E1);
            Word(36, 0xF9400E60); Word(40, 0x79404261); // source x0 and token x1 remain real returned fields
            Word(44, 0xA8C17BF3); Word(48, 0xD65F03C0);
            Word(52, Bl(UnusedMethodInfoInterfaceCases.ConsumerAddress + 52, UnusedMethodInfoInterfaceCases.ThrowAddress));
            Word(56, 0xD503201F); Word(60, 0xD503201F);
        }
        internal (HirBuilder Builder, HMethod Body) Build() => Original.Build();
        internal void Word(int offset, uint word) => Original.Image.Word(UnusedMethodInfoInterfaceCases.ConsumerAddress + (ulong)offset, word);
        private static uint Bl(ulong from, ulong to) => 0x94000000u |
            (unchecked((uint)(((long)to - (long)from) / 4)) & 0x03FFFFFFu);
    }
}
