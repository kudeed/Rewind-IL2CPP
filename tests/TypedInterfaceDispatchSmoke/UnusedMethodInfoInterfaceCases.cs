using System.Buffers.Binary;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal static class UnusedMethodInfoInterfaceCases
{
    internal enum ConsumerKind { Void, WithArgument, Integer, StaticInteger, SingleFloating }
    internal const ulong ConsumerAddress = 0x8000, ThrowAddress = 0x8100;

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, retained = 0, runtime = 0;
        foreach (var (kind, isVoid) in new[]
        {
            (ConsumerKind.Void, false), (ConsumerKind.WithArgument, false),
            (ConsumerKind.Void, true), (ConsumerKind.Integer, false),
        })
        {
            var c = new Case(kind, isVoid);
            var (builder, before) = c.Build();
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 0 && before.Problems.Count != 0 &&
                Program.Expressions(before).OfType<HOpaque>().Any(o => o.Text == "unknown_call_return_x1"),
                "live metadata x1 keeps the original strict interface return-lane gap");
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Node[] original = c.Consumer.In.ToArray(); ArgSlot[] slots = ((CallInfo)c.Consumer.Aux!).Slots.ToArray();
            Node producer = c.F.Argument.In[0]; ulong pc = c.Consumer.Addr;
            int trimmed = proofs.Count == 1 ? UnusedMethodInfoInput.Trim(c.F.Function, proofs) : 0;
            Program.Check(proofs.Count == 1 && trimmed == 1,
                "complete direct native/metadata/emitted-call contract removes exactly one metadata edge; " +
                (proofs.Count == 1 && trimmed == 1 ? "" : UnusedMethodInfoInterfaceDiagnostic.Describe(c, builder, before, proofs.Count, trimmed)));
            Program.Check(c.Consumer.In.SequenceEqual(original[..^1]) &&
                ((CallInfo)c.Consumer.Aux!).Slots.SequenceEqual(slots[..^1]) && c.Consumer.Addr == pc &&
                c.Consumer.Op == Op.Call && !c.Consumer.Dead && !producer.Dead && !c.F.Dispatch.Dead,
                "original target, receiver, real arguments and all effectful producers remain identical");
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0, "consumed metadata witness cannot run twice");
            DeadCode.Run(c.F.Function);
            var (typed, _) = c.Build();
            Program.Check(c.F.Second.Dead && typed.TypedInterfaceSearchCollapses.Count == 1,
                "ordinary DCE retires only unused x1 and the unchanged interface return guard then succeeds");
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.F.Function, typed.TypedInterfaceSearchCollapses,
                c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt) == 1, "complete original lookup is folded by the existing proof");
            DeadCode.Run(c.F.Function);
            var (_, after) = c.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "fresh whole HIR has no diagnostic suppression: " + string.Join("; ", after.Problems));
            HCall[] calls = Program.Expressions(after).OfType<HCall>().ToArray();
            Program.Check(calls.Count(x => ReferenceEquals(x.Method, c.F.Invoke)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, c.ConsumerMethod)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, c.F.Stage)) == 1,
                "one original producer, one interface invocation and one consumer remain");
            runtime += UnusedMethodInfoInterfaceRuntime.Verify(c, after);
            positive++;
        }

        foreach (var (name, create, change) in new (string, Func<Case>, Action<Case>)[]
        {
            ("metadata x0 overlaps integer return", () => new(ConsumerKind.StaticInteger), _ => { }),
            ("native metadata copy", () => new(), c => c.Image.Word(ConsumerAddress, 0xAA0103E8)),
            ("native metadata load", () => new(), c => c.Image.Word(ConsumerAddress, 0xF9400028)),
            ("native metadata store", () => new(), c => c.Image.Word(ConsumerAddress, 0xF90003E1)),
            ("native metadata MOVK", () => new(), c => c.Image.Word(ConsumerAddress, 0xF2800021)),
            ("unknown native BLR before kill", () => new(), c => c.Image.Word(ConsumerAddress, 0xD63F0100)),
            ("unknown throw contract", () => new(), c => c.F.Analysis.Helpers.Add(ThrowAddress,
                new HelperInfo(HelperKind.None, 0, true, false, "unknown"))),
            ("throw takes an argument", () => new(), c => c.F.Analysis.Helpers.Add(ThrowAddress,
                new HelperInfo(HelperKind.ThrowNullReference, 1, true, false, "not argumentless"))),
            ("consumer live secondary return", () => new(ConsumerKind.Integer), c => c.AddConsumerSecondaryReturn()),
            ("source includes deferred load", () => new(), c =>
            {
                Node read = c.F.Insert(c.F.Join.Terminator!, Op.Load, VT.I64, c.F.PayloadNode);
                c.FirstPhi.In[1] = read;
            }),
            ("source arithmetic is outside pure Phi proof", () => new(), c =>
            {
                Node add = c.F.Insert(c.Consumer, Op.Add, VT.I64, c.Metadata, c.F.Constant(c.Final, 0));
                c.Consumer.In[^1] = add;
            }),
            ("projection outside original call window", () => new(), c =>
            {
                c.F.Join.Nodes.Remove(c.F.Second);
                c.F.Join.Nodes.Insert(c.F.Join.Nodes.Count - 1, c.F.Second);
            }),
        })
        {
            Case c = create(); change(c);
            var (builder, _) = c.Build(); string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, builder.PlanUnusedMethodInfoInputs()) == 0 &&
                before == c.F.IrSnapshot(), name + ": refuse without altering the native graph");
            negative++;
        }

        foreach (var (name, change) in new (string, Action<Case, HirBuilder, HMethod>)[]
        {
            ("call input array", (c, _, _) => c.Consumer.In = c.Consumer.In.ToArray()),
            ("call descriptor", (c, _, _) => c.Consumer.Aux = new CallInfo
                { Target = ConsumerAddress, Slots = ((CallInfo)c.Consumer.Aux!).Slots.ToList() }),
            ("call target", (c, _, _) => ((CallInfo)c.Consumer.Aux!).Target += 4),
            ("call native PC", (c, _, _) => c.Consumer.Addr += 4),
            ("original BL changed", (c, _, _) => c.Image.Word(c.Consumer.Addr, 0xD63F0100)),
            ("callee byte change after kill", (c, _, _) => c.Image.Word(ConsumerAddress + 36, 0xAA0103E0)),
            ("callee native range", (c, _, _) => c.Image.FunctionTable[0] = new(ConsumerAddress, ConsumerAddress + 32, 0)),
            ("throw byte change", (c, _, _) => c.Image.Word(ThrowAddress, 0xD65F03C0)),
            ("throw identity replaced", (c, _, _) => c.F.Analysis.Helpers.Add(ThrowAddress,
                new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "replacement contract"))),
            ("throw becomes returning", (c, _, _) => c.F.Analysis.Helpers.Add(ThrowAddress,
                new HelperInfo(HelperKind.ThrowNullReference, 0, false, false, "returns"))),
            ("consumer method flags", (c, _, _) => c.ConsumerMethod.Flags ^= MethodDef.Static),
            ("consumer metadata identity", (c, _, _) => c.F.Model.Methods[c.ConsumerMethod.Index] = c.F.Stage),
            ("consumer native definition pointer", (c, _, _) => c.ConsumerMethod.Address += 4),
            ("shared native definition", (c, _, _) => c.F.Model.MethodsByAddress[ConsumerAddress].Add(c.F.Stage)),
            ("owner flag", (c, _, _) => c.F.Payload.Flags ^= TypeDef.Sealed),
            ("parameter metadata", (c, _, _) => c.ConsumerMethod.Parameters[0].Attrs ^= ParamDef.Out),
            ("parameter type", (c, _, _) => c.ConsumerMethod.Parameters[0].Type = c.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4)),
            ("parameter array", (c, _, _) => c.ConsumerMethod.Parameters = c.ConsumerMethod.Parameters.ToArray()),
            ("selected ABI", (c, b, _) => b.ChosenCalls[c.Consumer].Abi.ReturnCount++),
            ("selection changed", (c, b, _) => b.ChosenCalls.Remove(c.Consumer)),
            ("actual HIR receiver", (c, _, h) => Invocation(c, h).This = new HConst(null, c.F.Payload.Sig)),
            ("actual HIR argument", (c, _, h) => Invocation(c, h).Arguments[0] = new HConst(99L, c.F.Long)),
            ("HIR virtual dispatch", (c, _, h) => Invocation(c, h).Virtual = true),
            ("HIR statement moved", (c, _, h) =>
            {
                HBlock block = h.Blocks.Single(b => b.Statements.Any(s => s.Address == c.Consumer.Addr));
                HStmt statement = block.Statements.Single(s => s.Address == c.Consumer.Addr);
                block.Statements.Remove(statement); block.Statements.Add(statement);
            }),
            ("Phi source changed", (c, _, _) => c.FirstPhi.In[1] = c.F.Second),
            ("native scope changed", (c, _, _) => c.Final.Scope = 0),
        })
        {
            var c = new Case(ConsumerKind.WithArgument);
            var (builder, body) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": valid source before mutation");
            change(c, builder, body); string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && before == c.F.IrSnapshot(),
                name + ": stale witness refuses without changing any remaining input");
            negative++;
        }

        // Other users are deliberately not licensed away. Removing the unused
        // metadata edge must leave a real store or real argument use of x1 live.
        foreach (bool store in new[] { false, true })
        {
            var c = new Case(ConsumerKind.WithArgument);
            Node? originalStore = null;
            if (store)
                originalStore = c.F.Insert(c.F.Join.Terminator!, Op.Store, VT.None, c.F.PayloadNode, c.F.Second);
            else c.Consumer.In[1] = c.F.Second;
            var (builder, _) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 1,
                "only the independently unused metadata edge is eligible");
            DeadCode.Run(c.F.Function);
            var (after, body) = c.Build();
            Program.Check(!c.F.Second.Dead && after.TypedInterfaceSearchCollapses.Count == 0 &&
                body.Problems.Count != 0 && (originalStore == null || !originalStore.Dead && originalStore.Op == Op.Store),
                "real x1 use retains its diagnostic and original effect instead of inventing a result");
            retained++;
        }
        Console.WriteLine($"UNUSED_METHODINFO_INTERFACE_SMOKE positive={positive} negative={negative} " +
            $"retained={retained} whole_runtime={runtime} checks={Program.Checks - first}");
    }

    private static HCall Invocation(Case c, HMethod body) => Program.Expressions(body).OfType<HCall>()
        .Single(x => ReferenceEquals(x.Method, c.ConsumerMethod));

    internal sealed class Case
    {
        internal readonly ConsumerImage Image;
        internal readonly Fixture F;
        internal readonly ConsumerKind Kind;
        internal readonly bool VoidInterface;
        internal readonly MethodDef ConsumerMethod;
        internal readonly Node Consumer, FirstPhi, Metadata;
        internal readonly Block Final;

        internal Case(ConsumerKind kind = ConsumerKind.Void, bool voidInterface = false, bool nativeChain = false)
        {
            Kind = kind; VoidInterface = voidInterface; Image = new ConsumerImage(kind);
            if (nativeChain) Image.UseMetadataCallChain(kind);
            F = new Fixture(voidInterface ? Result.Void : Result.Scalar, image: Image);
            F.Caller.Parameters[0].Type = F.Interface.Sig;
            F.Host.Methods = [F.Caller, F.Stage];
            bool returns = kind is ConsumerKind.Integer or ConsumerKind.StaticInteger;
            ConsumerMethod = new MethodDef
            {
                Index = F.Model.Methods.Length, Name = kind switch
                {
                    ConsumerKind.WithArgument => "ConsumeWith", ConsumerKind.Integer => "ConsumeValue",
                    ConsumerKind.StaticInteger => "StaticValue", ConsumerKind.SingleFloating => "ConsumeSingle", _ => "Consume",
                },
                DeclaringType = F.Payload, Flags = (ushort)(6 | MethodDef.HideBySig |
                    (kind == ConsumerKind.StaticInteger ? MethodDef.Static : 0)), Slot = MethodDef.InvalidSlot,
                ReturnType = returns ? F.Long : F.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Address = ConsumerAddress,
                Parameters = kind is ConsumerKind.WithArgument or ConsumerKind.SingleFloating
                    ? [new ParamDef { Position = 0, Name = "number", Type = kind == ConsumerKind.SingleFloating
                        ? F.Model.Sigs.Primitive(Il2CppTypeEnum.R4) : F.Long }] : [],
            };
            F.Payload.Methods = [ConsumerMethod]; F.Model.Methods = [.. F.Model.Methods, ConsumerMethod];
            F.Model.MethodsByAddress[ConsumerAddress] = [ConsumerMethod];
            F.Analysis.Helpers.Add(ThrowAddress, new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "fixture exact throw"));
            Node returned = F.Join.Terminator!; F.Join.Nodes.Remove(returned);
            Block take = Block(6), bypass = Block(7), merge = Block(8); Final = Block(9);
            Node test = F.Add(F.Join, Op.CmpNe, VT.I1, F.Function.Params[1], F.Constant(F.Join, 0));
            F.Add(F.Join, Op.Branch, VT.None, test); Link(F.Join, take, bypass);
            F.Add(take, Op.Jump, VT.None); F.Add(bypass, Op.Jump, VT.None); Link(take, merge); Link(bypass, merge);
            var incoming = new Node { Id = F.Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = 3 };
            F.Function.Params[3] = incoming;
            FirstPhi = F.Function.NewNode(Op.Phi, VT.I64, merge, F.Second, incoming); merge.Phis.Add(FirstPhi);
            F.Add(merge, Op.Jump, VT.None); Link(merge, Final);
            Metadata = F.Function.NewNode(Op.Phi, VT.I64, Final, FirstPhi); Final.Phis.Add(Metadata);
            Node argument = kind == ConsumerKind.SingleFloating
                ? F.Add(Final, Op.FToBits, VT.I32, F.Add(Final, Op.SIntToF, VT.F32, F.Argument)) : F.Argument;
            Node[] inputs = kind == ConsumerKind.StaticInteger ? [Metadata] :
                kind is ConsumerKind.WithArgument or ConsumerKind.SingleFloating
                    ? [F.PayloadNode, argument, Metadata] : [F.PayloadNode, Metadata];
            Consumer = F.Add(Final, Op.Call, VT.None, inputs);
            Consumer.Aux = new CallInfo { Target = ConsumerAddress, Slots = kind == ConsumerKind.SingleFloating
                ? [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.IntReg, 1)]
                : Enumerable.Range(0, inputs.Length).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            Image.Word(Consumer.Addr, BranchLink(Consumer.Addr, ConsumerAddress));
            if (returns)
            {
                Node result = F.Add(Final, Op.Proj, VT.I64, Consumer); result.Imm = CallResult.IntReturn; result.Addr = Consumer.Addr;
                // Two real native data uses require one captured consumer result
                // at its original PC. A one-use call may legally be deferred into
                // the return expression and is outside this proof's HCall witness.
                Node incremented = F.Add(Final, Op.Add, VT.I64, result, F.Constant(Final, 3));
                Node combined = F.Add(Final, Op.Add, VT.I64, result, incremented);
                returned.In = [F.Add(Final, Op.Add, VT.I64, returned.In[0], combined)];
            }
            returned.Block = Final; returned.Addr = Final.End - 4; Final.Nodes.Add(returned);
            F.Function.End = Final.End;
        }

        internal (HirBuilder Builder, HMethod Body) Build()
        {
            var builder = new HirBuilder(F.Analysis, new LiftedMethod
            {
                Method = F.Caller, Function = F.Function, Abi = F.Analysis.Abi.For(F.Caller, [], []),
                Normalization = new NormalizeResult(),
            });
            return (builder, builder.Build());
        }

        internal void AddConsumerSecondaryReturn()
        {
            int index = Final.Nodes.IndexOf(Consumer) + 1;
            while (index < Final.Nodes.Count && Final.Nodes[index].Op == Op.Proj) index++;
            Node secondary = F.Function.NewNode(Op.Proj, VT.I64, Final, Consumer);
            secondary.Imm = CallResult.IntReturn2; secondary.Addr = Consumer.Addr; Final.Nodes.Insert(index, secondary);
            Final.Terminator!.In = [secondary];
        }

        private Block Block(int id)
        {
            var block = new Block { Id = id, Start = (ulong)(0x10000 + id * 0x80), End = (ulong)(0x10080 + id * 0x80) };
            F.Function.Blocks.Add(block); return block;
        }
        private static void Link(Block from, params Block[] to)
        { foreach (Block block in to) { from.Succs.Add(block); block.Preds.Add(from); } }
    }

    internal sealed class ConsumerImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal ConsumerImage(ConsumerKind kind)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x11000];
            Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
            FunctionTable.Add(new(ConsumerAddress, ConsumerAddress + 64, 0));
            FunctionTable.Add(new(ThrowAddress, ThrowAddress + 4, 0));
            FunctionTable.Add(new(0x10000, 0x10600, 0));
            for (ulong pc = ConsumerAddress; pc < ConsumerAddress + 64; pc += 4) Word(pc, 0xD503201F);
            Word(ThrowAddress, 0xD4200000);
            Word(ConsumerAddress, 0xB40000E0); // cbz x0, throw
            Word(ConsumerAddress + 4, 0xB9401008); // ldr w8, [x0, #16]
            Word(ConsumerAddress + 8, 0x34000088); // cbz w8, early RET
            if (kind == ConsumerKind.WithArgument) Word(ConsumerAddress + 12, 0xF9000C01); // str real x1, [x0, #24]
            if (kind == ConsumerKind.SingleFloating) Word(ConsumerAddress + 12, 0xBD001800); // str real s0, [x0, #24]
            Word(ConsumerAddress + 16, kind == ConsumerKind.WithArgument ? 0xAA1F03E2u : 0xAA1F03E1u);
            Word(ConsumerAddress + 20, 0xD65F03C0); Word(ConsumerAddress + 24, 0xD65F03C0);
            Word(ConsumerAddress + 28, BranchLink(ConsumerAddress + 28, ThrowAddress));
            if (kind == ConsumerKind.Integer)
            { Word(ConsumerAddress + 4, 0xF9400800); Word(ConsumerAddress + 8, 0xD65F03C0); }
            if (kind == ConsumerKind.StaticInteger)
            { Word(ConsumerAddress, 0xD28000E0); Word(ConsumerAddress + 4, 0xD65F03C0); }
        }
        internal void UseMetadataCallChain(ConsumerKind kind)
        {
            byte register = kind == ConsumerKind.WithArgument ? (byte)2 : (byte)1;
            ulong wrapper = UnusedMethodInfoChainCases.WrapperAddress, inner = UnusedMethodInfoChainCases.InnerAddress;
            FunctionTable.Add(new(wrapper, wrapper + 20, 0));
            FunctionTable.Add(new(inner, inner + 8, 0));
            FunctionTable.Sort((a, b) => a.Start.CompareTo(b.Start));
            Word(wrapper, 0xF81F0FFE);
            Word(wrapper + 4, BranchLink(wrapper + 4, inner));
            Word(wrapper + 8, 0xD5033BBF);
            Word(wrapper + 12, 0xF84107FE);
            Word(wrapper + 16, 0xD65F03C0);
            Word(inner, 0x52800020u | register); // full W-register overwrite
            Word(inner + 4, 0xD65F03C0);
            Word(ConsumerAddress + 16, BranchLink(ConsumerAddress + 16, wrapper));
            if (kind == ConsumerKind.Integer)
                Word(ConsumerAddress + 8, 0xB4000080); // warm return of x0 or cold metadata chain
        }
        internal void Word(ulong address, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(
            Memory.AsSpan(checked((int)(address - MemoryBase)), 4), word);
    }

    private static uint BranchLink(ulong from, ulong to) => 0x94000000u |
        (unchecked((uint)(((long)to - (long)from) >> 2)) & 0x03FFFFFFu);
}
