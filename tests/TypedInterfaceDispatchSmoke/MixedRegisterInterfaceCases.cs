using System.Collections.Concurrent;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// MotionPath's real slot-two tail uses s0 + x1/x2 managed out pointers.
// Vary ABI banks independently of metadata order and return kind.
internal static class MixedRegisterInterfaceCases
{
    internal sealed record Case(Fixture Fixture, string Order, TypeSig[] ClassArguments,
        Dictionary<ArgSlot, Node> Arguments, int[] CallerIndices, bool Tail);
    private sealed record Built(HirBuilder Builder, HMethod Body);

    internal static void Run()
    {
        int before = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (name, c) in new[]
        {
            ("original-slot-two-float-and-two-struct-out-tail", Create(tail: true)),
            ("float-argument-with-integer-return", Create(result: 'G')),
            ("float-argument-with-float-return", Create(result: 'F')),
            ("float-argument-with-double-return", Create(result: 'D')),
            ("double-argument-with-void-return", Create("DPP")),
            ("double-argument-with-float-return", Create("DGP", result: 'F')),
            ("interleaved-banks", Create("GFDPO", result: 'D')),
            ("metadata-order-changes-each-bank-independently", Create("DFOGP", result: 'G', reverse: true)),
            ("incoming-s7-forwarded-to-s0", Create(incomingFp: 7, reverse: true)),
            ("incoming-d5-forwarded-to-d0", Create("DPP", incomingFp: 5)),
            ("closed-owner-T-is-float", Create(genericFloat: true)),
            ("closed-owner-T-is-double", Create("DPP", genericFloat: true)),
            ("nested-closed-generic-out-pointee", Create(nested: true)),
            ("computed-float-before-search", Create(arithmetic: true)),
            ("computed-double-before-search", Create("DPP", arithmetic: true)),
            ("floating-phi-in-real-join-phi-list", Create(throughPhi: true)),
            ("floating-phi-reversed-search-predecessors", Create(reverse: true, throughPhi: true)),
            ("computed-float-phi-with-normal-type-feedback", Create(arithmetic: true, throughPhi: true)),
            ("six-GP-and-eight-FP-arguments", Create("GFGDGFGDGFGDFF", result: 'G')),
            ("tail-float-argument-and-double-return", Create(result: 'D', tail: true)),
        })
        {
            Complete(c, name); positive++;
        }
        Case oracle = Create("FGDP", result: 'D', primitiveRefs: true);
        runtime += MixedRegisterInterfaceRuntime.Verify(oracle.Fixture, Complete(oracle, "emitted-mixed-bank-method"));
        positive++;

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("FP-value-is-unknown", c => Set(c, new(ArgSlotKind.FloatReg, 0),
                c.Fixture.Insert(c.Fixture.Dispatch, Op.Undef, VT.I32))),
            ("unregistered-FP-parameter", c => Set(c, new(ArgSlotKind.FloatReg, 0),
                new Node { Id = c.Fixture.Function.NextId++, Op = Op.Param, Type = VT.I32,
                    Imm = c.Fixture.Function.Regs.FloatLane(0, 0) })),
            ("FP-parameter-in-GP-bank", c => ChangeAbi(c, 1, p => p with { Pass = PassKind.Integer, Position = 1 })),
            ("FP-position-counts-metadata-arguments", c => ChangeAbi(c, 1, p => p with { Position = 17 })),
            ("single-mislabeled-as-double", c => ChangeAbi(c, 1, p => p with { IsDouble = true, Size = 8 })),
            ("incorrect-FP-size", c => ChangeAbi(c, 1, p => p with { Size = 8 })),
            ("MethodInfo-counts-FP-as-GP", c =>
                ChangeAbi(c, c.Fixture.Invoke.Parameters.Length + 1, p => p with { Position = 4 })),
            ("floating-register-slot-duplicated", c =>
            {
                var info = (CallInfo)c.Fixture.Dispatch.Aux!;
                int at = info.Slots.IndexOf(new(ArgSlotKind.FloatReg, 1));
                info.Slots[at] = new(ArgSlotKind.FloatReg, 0);
            }),
            ("floating-lane-missing", c => Remove(c, new(ArgSlotKind.FloatReg, 0))),
            ("callee-declared-double-caller-supplies-single", c =>
                c.Fixture.Invoke.Parameters[0].Type = c.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.R8)),
            ("wrong-entry-descriptor", c => c.Fixture.Descriptor.In[0].In[0] = c.Fixture.FastEntry),
            ("unknown-closed-receiver", c => c.Fixture.Caller.Parameters[0].Type = c.Fixture.Object.Sig),
        })
        {
            Case c = Create(); mutate(c); Rejected(c, name); negative++;
        }
        Case missing = Create("DPP"); Remove(missing, new(ArgSlotKind.FloatReg, 1));
        Rejected(missing, "double-high-word-missing"); negative++;
        Case mismatch = Create("DDP");
        Set(mismatch, new(ArgSlotKind.FloatReg, 1), mismatch.Arguments[new(ArgSlotKind.FloatReg, 5)]);
        Rejected(mismatch, "double-words-from-different-original-arguments"); negative++;
        Case lowTwice = Create("DPP");
        Set(lowTwice, new(ArgSlotKind.FloatReg, 1), lowTwice.Arguments[new(ArgSlotKind.FloatReg, 0)]);
        Rejected(lowTwice, "double-low-word-used-as-high-word"); negative++;
        Case spill = Create();
        ChangeAbi(spill, 1, p => p with { Position = 32 });
        Rejected(spill, "stack-FP-parameter-needs-a-different-proof"); negative++;
        Case hfa = Create();
        ChangeAbi(hfa, 1, p => p with { Count = 2 });
        Rejected(hfa, "HFA-is-not-a-scalar-FP-parameter"); negative++;
        Case wrongReturn = Create(result: 'D');
        Node ret = wrongReturn.Fixture.Join.Terminator!;
        Node observedGp = wrongReturn.Fixture.Insert(wrongReturn.Fixture.First, Op.Proj, VT.I64,
            wrongReturn.Fixture.Dispatch);
        observedGp.Imm = CallResult.IntReturn; observedGp.Addr = wrongReturn.Fixture.Dispatch.Addr;
        ret.In = [observedGp];
        Rejected(wrongReturn, "floating-argument-does-not-authorize-an-integer-return-lane"); negative++;

        foreach (var (name, mutate) in new (string, Action<Case, Built>)[]
        {
            ("caller-FP-signature-changed", (c, _) => c.Fixture.Caller.Parameters[c.CallerIndices[0]].Type =
                c.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.R8)),
            ("callee-FP-signature-changed", (c, _) => c.Fixture.Invoke.Parameters[0].Type =
                c.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.R8)),
            ("native-FP-argument-identity-changed", (c, _) => Set(c, new(ArgSlotKind.FloatReg, 0),
                c.Fixture.Insert(c.Fixture.Dispatch, Op.Undef, VT.I32))),
            ("original-native-FP-parameter-unregistered", (c, _) =>
                c.Fixture.Function.Params.Remove(c.Fixture.Function.Regs.FloatLane(0, 0))),
            ("semantic-FP-argument-index-changed", (c, b) =>
            {
                var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!
                    .GetValue(b.Builder)!;
                ((HArg)((SVal)semantics[c.Arguments[new(ArgSlotKind.FloatReg, 0)]]).Expr).Index++;
            }),
        })
        {
            Case c = Create(); Built built = Build(c.Fixture);
            Program.Check(built.Builder.TypedInterfaceSearchCollapses.Count == 1, name + ": capture original complete witness");
            mutate(c, built); string native = c.Fixture.IrSnapshot();
            Program.Check(TypedInterfaceFloatingSnapshot.Trim(c.Fixture.Function,
                built.Builder.TypedInterfaceFloatingSnapshots) == 0 && native == c.Fixture.IrSnapshot(),
                name + ": stale argument evidence cannot authorize even an unused FP capture cut");
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function, built.Builder.TypedInterfaceSearchCollapses,
                c.Fixture.Analysis.Klass, c.Fixture.Analysis.Helpers.KindAt) == 0 && native == c.Fixture.IrSnapshot(),
                name + ": stale semantic/native/metadata evidence cannot collapse a lookup");
            negative++;
        }
        foreach (bool append in new[] { false, true })
        {
            Case c = Create(throughPhi: true); Built built = Build(c.Fixture);
            HLocal used = Program.Expressions(built.Body).OfType<HCall>()
                .Single(call => ReferenceEquals(call.Method, c.Fixture.Invoke)).Arguments[0] as HLocal ??
                throw new InvalidOperationException("the original FP Phi must retain a typed local");
            HAssign write = built.Body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .First(a => a.Target is HLocal l && ReferenceEquals(l.Variable, used.Variable));
            if (append) built.Body.Blocks[0].Statements.Add(new HAssign(new HLocal(used.Variable) { Type = used.Variable.Type },
                new HConst(61.25f, used.Variable.Type)));
            else write.Value = new HConst(-17.5f, used.Variable.Type);
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function, built.Builder.TypedInterfaceSearchCollapses,
                c.Fixture.Analysis.Klass, c.Fixture.Analysis.Helpers.KindAt) == 0,
                append ? "a new write to an FP dependency stales the proof" : "a changed FP dependency definition stales the proof");
            negative++;
        }
        foreach (bool scopeChange in new[] { false, true })
        {
            Case c = Create(throughPhi: true); Built built = Build(c.Fixture);
            HLocal used = (HLocal)Program.Expressions(built.Body).OfType<HCall>()
                .Single(call => ReferenceEquals(call.Method, c.Fixture.Invoke)).Arguments[0];
            var definitions = built.Body.Blocks.SelectMany(block => block.Statements.OfType<HAssign>()
                .Where(a => a.Target is HLocal local && ReferenceEquals(local.Variable, used.Variable))
                .Select(write => (block, write))).ToArray();
            bool Effect(HStmt statement) => statement switch
            {
                HAssign assign => assign.Target is not HLocal || !HirBuilder.IsPure(assign.Value),
                HEval evaluate => !HirBuilder.IsPure(evaluate.Expression),
                _ => false,
            };
            var definition = definitions.First(pair => scopeChange ||
                pair.block.Statements.Any(statement => !ReferenceEquals(statement, pair.write) && Effect(statement)));
            if (scopeChange) definition.block.Scope = 3;
            else
            {
                HStmt effect = definition.block.Statements.First(statement =>
                    !ReferenceEquals(statement, definition.write) && Effect(statement));
                bool effectPrecedes = definition.block.Statements.IndexOf(effect) < definition.block.Statements.IndexOf(definition.write);
                definition.block.Statements.Remove(effect);
                int at = definition.block.Statements.IndexOf(definition.write);
                definition.block.Statements.Insert(effectPrecedes ? at + 1 : at, effect);
            }
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function, built.Builder.TypedInterfaceSearchCollapses,
                c.Fixture.Analysis.Klass, c.Fixture.Analysis.Helpers.KindAt) == 0,
                scopeChange ? "HIR-only dependency scope change stales the witness" :
                    "an original observable helper effect cannot cross an FP dependency assignment");
            negative++;
        }
        foreach (bool readPrecedes in new[] { false, true })
        {
            var (c, field) = FieldReadArguments(readPrecedes);
            Built built = Build(c.Fixture);
            Program.Check(built.Builder.TypedInterfaceSearchCollapses.Count == 1,
                "real field inputs complete the mixed invocation before the HIR-only order mutation");
            HCall call = Program.Expressions(built.Body).OfType<HCall>()
                .Single(call => ReferenceEquals(call.Method, c.Fixture.Invoke));
            HLocal fp = call.Arguments[0] as HLocal ??
                throw new InvalidOperationException("the materialized float field input must retain a local");
            HAssign read = built.Body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Single(a => a.Value is HField value && ReferenceEquals(value.Field, field));
            HBlock owner = built.Body.Blocks.Single(b => b.Statements.Contains(read));
            HAssign definition = owner.Statements.OfType<HAssign>()
                .Single(a => a.Target is HLocal local && ReferenceEquals(local.Variable, fp.Variable));
            Program.Check(HirBuilder.IsPure(read.Value) &&
                (owner.Statements.IndexOf(read) < owner.Statements.IndexOf(definition)) == readPrecedes,
                "the existing field read demonstrates why global IsPure cannot certify the order proof");
            owner.Statements.Remove(read);
            int at = owner.Statements.IndexOf(definition);
            owner.Statements.Insert(readPrecedes ? at + 1 : at, read);
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function, built.Builder.TypedInterfaceSearchCollapses,
                c.Fixture.Analysis.Klass, c.Fixture.Analysis.Helpers.KindAt) == 0,
                "a real mutable and potentially throwing field read cannot cross the unique FP dependency definition");
            negative++;
        }
        {
            var (c, _) = FieldReadArguments(readPrecedes: false);
            Built built = Build(c.Fixture);
            HCall call = Program.Expressions(built.Body).OfType<HCall>()
                .Single(call => ReferenceEquals(call.Method, c.Fixture.Invoke));
            HLocal fp = (HLocal)call.Arguments[0];
            HBlock owner = built.Body.Blocks.Single(b => b.Statements.OfType<HAssign>()
                .Any(a => a.Target is HLocal local && ReferenceEquals(local.Variable, fp.Variable)));
            int at = owner.Statements.FindIndex(s => s is HAssign a &&
                a.Target is HLocal local && ReferenceEquals(local.Variable, fp.Variable));
            TypeSig integer = c.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            owner.Statements.Insert(at + 1, new HEval(new HBinary(HBinaryOp.Add,
                new HConst(9, integer), new HConst(12, integer)) { Type = integer }));
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function, built.Builder.TypedInterfaceSearchCollapses,
                c.Fixture.Analysis.Klass, c.Fixture.Analysis.Helpers.KindAt) == 1,
                "unrelated total numeric work between the FP definition and real field read does not stale their order proof");
            positive++;
        }
        Case unrelated = Create(throughPhi: true); Built original = Build(unrelated.Fixture);
        original.Body.Blocks[0].Statements.Add(new HEval(new HConst(1, unrelated.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4))));
        Program.Check(TypedInterfaceSearchCollapse.Fold(unrelated.Fixture.Function, original.Builder.TypedInterfaceSearchCollapses,
            unrelated.Fixture.Analysis.Klass, unrelated.Fixture.Analysis.Helpers.KindAt) == 1,
            "an unrelated appended HIR statement does not freeze out a valid FP dependency proof");
        positive++;
        PhysicalOnly(); positive++;
        Console.WriteLine($"MIXED_REGISTER_INTERFACE_SOURCE_CASES_PASS positive={positive} negative={negative} " +
            $"whole_body_runtime={runtime} checks={Program.Checks - before}; actual_game_hits_not_claimed");
    }

    internal static Case Create(string order = "FPP", char result = 'V', bool tail = false,
        bool reverse = false, int incomingFp = 0, bool genericFloat = false, bool nested = false,
        bool arithmetic = false, bool throughPhi = false, bool primitiveRefs = false)
    {
        var f = new Fixture(Result.Scalar, slot: 2, indexed: reverse, reversePhi: reverse, wRegisterSlot: reverse);
        TypeSig single = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4), wide = f.Model.Sigs.Primitive(Il2CppTypeEnum.R8);
        TypeSig held = primitiveRefs ? f.Long : f.Pair.Sig;
        if (!primitiveRefs)
        {
            // The original out pointees are a twelve-byte, three-single struct.
            f.Pair.Name = "Vector3";
            f.Pair.Sizes = new RawTypeSizes(28, 12, 0, 0);
            f.Pair.Fields = Enumerable.Range(0, 3).Select(i => new FieldDef { Index = i,
                DeclaringType = f.Pair, Name = "component" + i, Type = single, Offset = 16 + 4 * i, Attrs = 6 }).ToArray();
            f.Model.Fields = f.Pair.Fields;
        }
        if (nested)
        {
            var box = new TypeDef { Index = f.Model.Types.Length, Namespace = "Fixture", Name = "Box" + (char)96 + "1",
                Assembly = f.Host.Assembly, Flags = 1 | TypeDef.Sealed, BaseType = f.Object.Sig };
            box.GenericParameters = [new GenericParam { Index = 9401, Position = 0, Name = "U", OwnerType = box }];
            box.Sig = f.Model.Sigs.TypeDef(box); box.Assembly.Types.Add(box);
            f.Model.Types = [.. f.Model.Types, box];
            held = f.Model.Sigs.GenericInst(box, [f.Model.Sigs.SzArray(f.Pair.Sig)]);
        }
        TypeSig[] types = order.Select(c => c switch
        {
            'F' => single, 'D' => wide, 'P' => f.Model.Sigs.ByRef(held), 'O' => f.Payload.Sig, _ => f.Long
        }).ToArray();
        f.Invoke.Parameters = types.Select((type, i) => new ParamDef { Position = i, Name = "argument" + i,
            Type = type, Attrs = type is ByRefSig ? ParamDef.Out : (ushort)0 }).ToArray();
        TypeSig[] classArguments = [];
        TypeSig receiver = f.Interface.Sig;
        if (genericFloat || nested)
        {
            f.Interface.GenericParameters =
                [new GenericParam { Index = 9400, Position = 0, Name = "T", OwnerType = f.Interface }];
            TypeSig open = f.Model.Sigs.GenericParam(f.Interface.GenericParameters[0]);
            classArguments = [genericFloat ? types.First(t => t is PrimitiveSig { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 }) : held];
            for (int i = 0; i < order.Length; i++)
                if (genericFloat && order[i] is 'F' or 'D') f.Invoke.Parameters[i].Type = open;
                else if (nested && order[i] == 'P') f.Invoke.Parameters[i].Type = f.Model.Sigs.ByRef(open);
            receiver = f.Model.Sigs.GenericInst(f.Interface, classArguments);
            var usage = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
            usage[0x6000] = new MetadataUsage(UsageKind.TypeInfo, f.Interface.Index) { Type = receiver };
        }
        f.Caller.Parameters = new[] { new ParamDef { Position = 0, Name = "receiver", Type = receiver } }
            .Concat(Enumerable.Range(0, incomingFp).Select(i => new ParamDef { Position = i + 1, Name = "unusedFp" + i, Type = single }))
            .Concat(types.Select((type, i) => new ParamDef { Position = i + incomingFp + 1, Name = "value" + i,
                Type = type, Attrs = type is ByRefSig ? ParamDef.Out : (ushort)0 })).ToArray();
        int[] indices = Enumerable.Range(incomingFp + 1, types.Length).ToArray();
        f.Caller.ReturnType = f.Invoke.ReturnType = f.Implementation.ReturnType = result switch
        { 'F' => single, 'D' => wide, 'G' => f.Long, _ => f.Model.Sigs.Primitive(Il2CppTypeEnum.Void) };
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        Node stage = f.Argument.In[0]; stage.Dead = true; f.Argument.Dead = true;
        f.Start.Nodes.Remove(stage); f.Start.Nodes.Remove(f.Argument);
        f.Function.Params.Clear(); f.Function.Params[0] = f.ReceiverNode;
        var actual = new Dictionary<ArgSlot, Node> { [new(ArgSlotKind.IntReg, 0)] = f.ReceiverNode };
        Node Parameter(int register, VT type)
        {
            var node = new Node { Id = f.Function.NextId++, Op = Op.Param, Type = type, Imm = register };
            f.Function.Params.Add(register, node); return node;
        }
        for (int i = 0; i < incomingFp; i++) Parameter(f.Function.Regs.FloatLane(i, 0), VT.I32);
        int gp = 1, fp = 0;
        for (int i = 0; i < types.Length; i++)
        {
            if (order[i] is not ('F' or 'D'))
            {
                actual.Add(new(ArgSlotKind.IntReg, gp), Parameter(gp, VT.I64)); gp++; continue;
            }
            bool isDouble = order[i] == 'D';
            Node low = Parameter(f.Function.Regs.FloatLane(fp + incomingFp, 0), VT.I32);
            Node? high = isDouble ? Parameter(f.Function.Regs.FloatLane(fp + incomingFp, 1), VT.I32) : null;
            if (i == 0 && throughPhi && !arithmetic && !isDouble)
            {
                // The actual A64 register merge is an I32 word, not an artificially
                // annotated F32 node. Its original incoming parameter proves the type.
                Node phi = f.Function.NewNode(Op.Phi, VT.I32, f.Join, low, low);
                f.Join.Phis.Add(phi); low = phi;
            }
            else if (i == 0 && (arithmetic || throughPhi))
            {
                Node bits = isDouble ? f.Insert(f.Klass, Op.Concat, VT.I64, high!, low) : low;
                Node value = f.Insert(f.Klass, Op.BitsToF, isDouble ? VT.F64 : VT.F32, bits);
                if (arithmetic)
                {
                    Node constant = f.Insert(f.Klass, Op.Const, isDouble ? VT.F64 : VT.F32);
                    constant.Imm = isDouble ? BitConverter.DoubleToInt64Bits(2.25) : BitConverter.SingleToInt32Bits(2.25f);
                    value = f.Insert(f.Klass, Op.FAdd, value.Type, value, constant);
                }
                Node before = f.Klass;
                if (throughPhi)
                {
                    Node phi = f.Function.NewNode(Op.Phi, value.Type, f.Join, value, value);
                    f.Join.Phis.Add(phi); value = phi; before = f.Dispatch;
                }
                Node packed = f.Insert(before, Op.FToBits, isDouble ? VT.I64 : VT.I32, value);
                low = isDouble ? f.Insert(before, Op.Trunc, VT.I32, packed) : packed;
                if (isDouble)
                {
                    Node shift = f.Insert(before, Op.Const, VT.I64); shift.Imm = 32;
                    high = f.Insert(before, Op.Trunc, VT.I32, f.Insert(before, Op.ShrU, VT.I64, packed, shift));
                }
            }
            actual.Add(new(ArgSlotKind.FloatReg, fp * 4), low);
            if (isDouble) actual.Add(new(ArgSlotKind.FloatReg, fp * 4 + 1), high!);
            fp++;
        }
        actual.Add(new(ArgSlotKind.IntReg, gp), f.Descriptor);
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        slots.AddRange(Enumerable.Range(0, 16).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2)));
        f.Dispatch.In = slots.Select(slot => slot.Kind == ArgSlotKind.Target ? f.Pointer :
            actual.TryGetValue(slot, out Node? value) ? value :
                f.Insert(f.Dispatch, Op.Undef, slot.Kind == ArgSlotKind.FloatReg ? VT.I32 : VT.I64)).ToArray();
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
        Node ret = f.Join.Terminator!;
        if (tail)
        {
            int at = f.Join.Nodes.IndexOf(f.Dispatch);
            foreach (Node n in f.Join.Nodes.Skip(at + 1)) n.Dead = true;
            f.Join.Nodes.RemoveRange(at + 1, f.Join.Nodes.Count - at - 1);
            f.Dispatch.Op = Op.TailCall;
        }
        else if (result is 'F' or 'D')
        {
            f.First.Type = f.Second.Type = VT.I32;
            f.First.Imm = CallResult.FloatLane0; f.Second.Imm = CallResult.FloatLane1;
            // Exact normalized native return: one s0 word or both d0 words.
            ret.In = result == 'F' ? [f.First] : [f.First, f.Second];
        }
        else ret.In = result == 'V' ? [] : [f.First];
        return new(f, order, classArguments, actual, indices, tail);
    }

    private static (Case Case, FieldDef Observed) FieldReadArguments(bool readPrecedes)
    {
        Case c = Create("FOG");
        Fixture f = c.Fixture;
        TypeSig single = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4);
        var distance = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = f.Payload,
            Name = "Distance", Type = single, Offset = 16, Attrs = 6 };
        var observed = new FieldDef { Index = distance.Index + 1, DeclaringType = f.Payload,
            Name = "Observed", Type = f.Long, Offset = 24, Attrs = 6 };
        f.Payload.Fields = [distance, observed];
        f.Model.Fields = [.. f.Model.Fields, distance, observed];
        Node Read(FieldDef field, VT type)
        {
            Node offset = f.Insert(f.Klass, Op.Const, VT.I64); offset.Imm = field.Offset;
            Node address = f.Insert(f.Klass, Op.Add, VT.I64, f.Function.Params[1], offset);
            return f.Insert(f.Klass, Op.Load, type, address);
        }
        Node? first = readPrecedes ? Read(observed, VT.I64) : null;
        Node fp = Read(distance, VT.I32);
        Node gp = first ?? Read(observed, VT.I64);
        var info = (CallInfo)f.Dispatch.Aux!;
        void Input(ArgSlot slot, Node node) => f.Dispatch.In[info.Slots.IndexOf(slot)] = node;
        Input(new(ArgSlotKind.FloatReg, 0), fp);
        Input(new(ArgSlotKind.IntReg, 2), gp);
        // Each read has a genuine ABI use and an additional snapshot use. The normal
        // materializer must keep both loads at their original read positions.
        Input(new(ArgSlotKind.FloatReg, 4), fp);
        Input(new(ArgSlotKind.IntReg, 4), gp);
        return (c, observed);
    }

    private static MethodAbi Abi(Case c) => c.Fixture.Analysis.Abi.For(c.Fixture.Invoke, c.ClassArguments, []);
    private static void ChangeAbi(Case c, int index, Func<AbiParam, AbiParam> mutate)
    {
        MethodAbi abi = Abi(c); abi.Params[index] = mutate(abi.Params[index]);
    }
    private static void Set(Case c, ArgSlot slot, Node node)
    {
        CallInfo info = (CallInfo)c.Fixture.Dispatch.Aux!;
        c.Fixture.Dispatch.In[info.Slots.IndexOf(slot)] = node;
    }
    private static void Remove(Case c, ArgSlot slot)
    {
        Node call = c.Fixture.Dispatch; CallInfo info = (CallInfo)call.Aux!;
        int at = info.Slots.IndexOf(slot);
        call.In = call.In.Where((_, i) => i != at).ToArray(); info.Slots.RemoveAt(at);
    }
    private static Built Build(Fixture f)
    {
        var lifted = new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() };
        var builder = new HirBuilder(f.Analysis, lifted);
        HMethod body = builder.Build();
        // Use the production BuildRounds feedback boundary for real Phi/local variants.
        for (int round = 0; round < 4 &&
            (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined); round++)
        {
            builder = new HirBuilder(f.Analysis, lifted, builder.PhiTypes,
                builder.RefinedFrameTypes, builder.DispatchPhis);
            body = builder.Build();
        }
        return new(builder, body);
    }
    private static HMethod Complete(Case c, string name)
    {
        Fixture f = c.Fixture;
        var gates = new List<string>();
        Action<HirBuilder, Node, string>? previous = HirBuilder.InterfaceDispatchDiagnosticSink;
        HirBuilder.InterfaceDispatchDiagnosticSink = (_, call, gate) =>
        { if (ReferenceEquals(call, f.Dispatch)) gates.Add(gate); };
        Built built;
        try { built = Build(f); }
        finally { HirBuilder.InterfaceDispatchDiagnosticSink = previous; }
        bool chosen = built.Builder.ChosenCalls.ContainsKey(f.Dispatch);
        if (!chosen || built.Builder.TypedInterfaceSearchCollapses.Count != 1)
            Console.Error.WriteLine($"MIXED_INTERFACE_GATE name={name}; chosen={chosen}; " +
                $"collapse_witnesses={built.Builder.TypedInterfaceSearchCollapses.Count}; gates={string.Join(",", gates)}\n" +
                HirPrinter.Print(built.Body));
        Program.Check(chosen && built.Builder.TypedInterfaceSearchCollapses.Count == 1,
            name + ": native search and exact closed mixed-bank arguments produce a successful invocation witness");
        HCall invocation = Program.Expressions(built.Body).OfType<HCall>().Single(call => ReferenceEquals(call.Method, f.Invoke));
        Program.Check(invocation.Virtual && invocation.Arguments.Length == c.Order.Length &&
            invocation.Arguments.Select((arg, i) => c.Order[i] is 'F' or 'D'
                ? ReferenceEquals(arg.Type ?? (arg as HLocal)?.Variable.Type,
                    f.Model.Sigs.Primitive(c.Order[i] == 'F' ? Il2CppTypeEnum.R4 : Il2CppTypeEnum.R8))
                : true).All(x => x), name + ": argument values remain in metadata order with exact independent FP types");
        if (!c.Tail)
        {
            int requiredFp = c.Arguments.Count(p => p.Key.Kind == ArgSlotKind.FloatReg);
            Program.Check(TypedInterfaceFloatingSnapshot.Trim(f.Function, built.Builder.TypedInterfaceFloatingSnapshots) == 16 - requiredFp,
                name + ": only non-parameter FP captures are removed");
            foreach (var pair in c.Arguments.Where(p => p.Key.Kind == ArgSlotKind.FloatReg))
                Program.Check(ReferenceEquals(InterfaceRegisterParameters.Input(f.Dispatch, pair.Key), pair.Value) && !pair.Value.Dead,
                    name + ": preserve every original scalar FP argument word");
            DeadCode.Run(f.Function); built = Build(f);
            int requiredGp = c.Arguments.Count(p => p.Key.Kind == ArgSlotKind.IntReg);
            Program.Check(TypedInterfaceIntegerSnapshot.Trim(f.Function, built.Builder.TypedInterfaceIntegerSnapshots) == 9 - requiredGp,
                name + ": GP trimming counts only its independent bank including MethodInfo");
            DeadCode.Run(f.Function); built = Build(f);
        }
        Program.Check(TypedInterfaceSearchCollapse.Fold(f.Function, built.Builder.TypedInterfaceSearchCollapses,
            f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 1, name + ": fold the full original helper/search/invocation chain");
        foreach (var pair in c.Arguments.Where(p => p.Key.Kind == ArgSlotKind.FloatReg))
            Program.Check(InterfaceRegisterParameters.Input(f.Dispatch, pair.Key) != null,
                name + ": full folding retains the real FP argument slot");
        DeadCode.Run(f.Function); HMethod after = f.Build();
        Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(after).OfType<HOpaque>().Any() &&
            Program.Expressions(after).OfType<HCall>().Count(call => ReferenceEquals(call.Method, f.Invoke)) == 1,
            name + ": the fresh whole method contains one exact virtual invocation and no gap: " + string.Join("; ", after.Problems));
        return after;
    }

    private static void Rejected(Case c, string name)
    {
        string native = c.Fixture.IrSnapshot(); Built built = Build(c.Fixture);
        Program.Check(!built.Builder.ChosenCalls.ContainsKey(c.Fixture.Dispatch) &&
            TypedInterfaceSearchCollapse.Fold(c.Fixture.Function, built.Builder.TypedInterfaceSearchCollapses,
                c.Fixture.Analysis.Klass, c.Fixture.Analysis.Helpers.KindAt) == 0 && native == c.Fixture.IrSnapshot(),
            name + ": retain the original chain without a guessed argument, result, or descriptor");
    }

    private static void PhysicalOnly()
    {
        Case c = Create("FGDP", result: 'D', primitiveRefs: true); Fixture f = c.Fixture;
        f.Caller.Parameters[0].Type = f.Object.Sig;
        Built first = Build(f);
        Program.Check(!first.Builder.ChosenCalls.ContainsKey(f.Dispatch), "mixed physical ABI does not prove an unknown receiver");
        Program.Check(TypedInterfaceFloatingSnapshot.Trim(f.Function,
            first.Builder.PlanRetainedInterfaceFloatingSnapshots()) == 13,
            "physical mixed ABI preserves s0 and both words of d1 while pruning thirteen unrelated FP captures");
        DeadCode.Run(f.Function); Built second = Build(f);
        Program.Check(TypedInterfaceIntegerSnapshot.Trim(f.Function,
            second.Builder.PlanRetainedInterfaceIntegerSnapshots()) == 5,
            "physical mixed ABI preserves x0, key x1, byref x2 and MethodInfo x3");
        foreach (var pair in c.Arguments)
            Program.Check(ReferenceEquals(InterfaceRegisterParameters.Input(f.Dispatch, pair.Key), pair.Value),
                "every real mixed-bank input survives physical pruning");
        DeadCode.Run(f.Function); Built after = Build(f);
        Program.Check(!after.Builder.ChosenCalls.ContainsKey(f.Dispatch) && f.Function.Blocks.Contains(f.Slow) &&
            !f.Lookup.Dead, "physical bank evidence does not remove the helper or manufacture a managed receiver");
    }
}
