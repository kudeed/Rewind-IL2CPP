using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class SingleArgumentMethodInfoCases
{
    private enum Source { ConvertedProducer, ConvertedField, Parameter }

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (source, narrow) in new[]
        {
            (Source.ConvertedProducer, false), (Source.ConvertedProducer, true),
            (Source.ConvertedField, true), (Source.Parameter, true),
        })
        {
            var sample = new Sample(source, narrow);
            var c = sample.Case;
            var (builder, before) = c.Build();
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 0 &&
                Program.Expressions(before).OfType<HOpaque>().Any(x => x.Text == "unknown_call_return_x1"),
                "real interface x1 is still live before the independently proved metadata trim");
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Node[] inputs = [.. c.Consumer.In]; ArgSlot[] slots = [.. ((CallInfo)c.Consumer.Aux!).Slots];
            Node[] effects = c.F.Function.Blocks.SelectMany(x => x.Nodes)
                .Where(x => x.Op is Op.Call or Op.Load or Op.Store).ToArray();
            int trimmed = proofs.Count == 1 ? UnusedMethodInfoInput.Trim(c.F.Function, proofs) : 0;
            Program.Check(proofs.Count == 1 && trimmed == 1,
                "Single argument with an independently counted GP metadata input has one complete proof; " +
                (proofs.Count == 1 && trimmed == 1 ? "" :
                    UnusedMethodInfoInterfaceDiagnostic.Describe(c, builder, before, proofs.Count, trimmed)));
            Program.Check(c.Consumer.In.SequenceEqual(inputs[..^1]) &&
                ((CallInfo)c.Consumer.Aux!).Slots.SequenceEqual(slots[..^1]) &&
                effects.All(x => !x.Dead && x.Block!.Nodes.Contains(x)) &&
                c.Consumer.Op == Op.Call && !c.F.Dispatch.Dead,
                "the real SIMD input, receiver, direct call, memory reads and effectful producers remain in place");
            DeadCode.Run(c.F.Function);
            var (typed, _) = c.Build();
            Program.Check(c.F.Second.Dead && typed.TypedInterfaceSearchCollapses.Count == 1 &&
                TypedInterfaceSearchCollapse.Fold(c.F.Function, typed.TypedInterfaceSearchCollapses,
                    c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt) == 1,
                "only dead metadata ancestry retires before the unchanged complete interface lookup proof runs");
            DeadCode.Run(c.F.Function);
            var (_, after) = c.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "fresh whole Single-argument HIR has no hidden native gap: " + string.Join("; ", after.Problems));
            Program.Check(Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, c.ConsumerMethod)) == 1 &&
                (sample.FieldRead == null || !sample.FieldRead.Dead && sample.FieldRead.Op == Op.Load),
                "one original consumer and its actual field load survive rebuilding");
            runtime += UnusedMethodInfoInterfaceRuntime.Verify(c, after);
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Sample>)[]
        {
            ("equivalent physical inputs reordered", s =>
            {
                Node[] inputs = s.Case.Consumer.In; (inputs[1], inputs[2]) = (inputs[2], inputs[1]);
                var slots = ((CallInfo)s.Case.Consumer.Aux!).Slots; (slots[1], slots[2]) = (slots[2], slots[1]);
            }),
            ("duplicate GP slot", s => ((CallInfo)s.Case.Consumer.Aux!).Slots[2] = new(ArgSlotKind.IntReg, 0)),
            ("FP operand in GP bank", s => ((CallInfo)s.Case.Consumer.Aux!).Slots[1] = new(ArgSlotKind.IntReg, 1)),
            ("wrong SIMD lane", s => ((CallInfo)s.Case.Consumer.Aux!).Slots[1] = new(ArgSlotKind.FloatReg, 1)),
            ("metadata in SIMD bank", s => ((CallInfo)s.Case.Consumer.Aux!).Slots[2] = new(ArgSlotKind.FloatReg, 4)),
            ("wide SIMD input", s => s.Case.Consumer.In[1].Type = VT.I64),
            ("metadata zero-extension changed to signed", s => s.Extension!.Op = Op.SExt),
            ("metadata zero-extension from wide input", s => s.Narrow!.Type = VT.I64),
            ("metadata source read", s =>
            {
                Node load = s.Case.F.Insert(s.Extension!, Op.Load, VT.I32, s.Case.F.PayloadNode);
                s.Extension!.In = [load];
            }),
            ("metadata source arithmetic", s =>
            {
                Node add = s.Case.F.Insert(s.Extension!, Op.Add, VT.I32, s.Narrow!,
                    s.Case.F.Constant(s.Extension!.Block!, 1, VT.I32));
                s.Extension!.In = [add];
            }),
            ("native metadata read before overwrite", s => s.Case.Image.Word(
                UnusedMethodInfoInterfaceCases.ConsumerAddress + 12, 0xF9000C01)),
            ("SIMD destination is not a GP metadata kill", s =>
            {
                s.Case.Image.Word(UnusedMethodInfoInterfaceCases.ConsumerAddress + 16, 0x1E2703E1); // fmov s1,wzr
                s.Case.Image.Word(UnusedMethodInfoInterfaceCases.ConsumerAddress + 20, 0xF9000C01); // str x1,[x0,#24]
            }),
        })
        {
            var sample = new Sample(Source.ConvertedProducer, true); change(sample);
            var (builder, _) = sample.Case.Build(); string before = sample.Case.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(sample.Case.F.Function, builder.PlanUnusedMethodInfoInputs()) == 0 &&
                before == sample.Case.F.IrSnapshot(), name + ": leave every original edge and effect unchanged");
            negative++;
        }

        foreach (var (name, change) in new (string, Action<Sample, HMethod>)[]
        {
            ("field native offset", (s, _) => s.Field!.Offset += 4),
            ("field static flag", (s, _) => s.Field!.Attrs |= FieldDef.Static),
            ("field metadata identity", (s, _) => s.Case.F.Model.Fields[s.Field!.Index] = s.Case.F.PairFields[0]),
            ("field value type", (s, _) => s.Field!.Type = s.Case.F.Long),
            ("field owner array", (s, _) => s.Case.F.Payload.Fields = s.Case.F.Payload.Fields.ToArray()),
            ("actual field receiver", (s, h) => Field(s, h).Object = new HArg(2) { Type = s.Case.F.Payload.Sig }),
            ("actual conversion", (s, h) => ((HConv)Invocation(s, h).Arguments[0]).Kind = HConvKind.R8),
            ("real SIMD node", (s, _) => s.Case.Consumer.In[1] = s.Case.F.Constant(s.Case.Final, 0, VT.I32)),
            ("narrow Phi source", (s, _) => s.Narrow!.In[0].Imm = 27),
            ("native bytes after kill", (s, _) => s.Case.Image.Word(
                UnusedMethodInfoInterfaceCases.ConsumerAddress + 36, 0xF9000C01)),
            ("field/call statement order", (s, h) =>
            {
                HBlock b = h.Blocks.Single(x => x.Statements.Any(y => y.Address == s.Case.Consumer.Addr));
                HStmt call = b.Statements.Single(x => x.Address == s.Case.Consumer.Addr);
                b.Statements.Remove(call); b.Statements.Add(call);
            }),
        })
        {
            var sample = new Sample(Source.ConvertedField, true);
            var (builder, body) = sample.Case.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": original complete field argument proof exists");
            change(sample, body); string before = sample.Case.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(sample.Case.F.Function, proofs) == 0 &&
                before == sample.Case.F.IrSnapshot(), name + ": stale proof does not trim metadata");
            negative++;
        }

        // Exact bits matter even where float.Equals considers +0/-0 or NaNs equal.
        foreach (var (beforeBits, afterBits) in new[]
        {
            (0, unchecked((int)0x80000000)),
            (unchecked((int)0x7FC12345), unchecked((int)0x7FC54321)),
        })
        {
            var sample = new Sample(Source.ConvertedProducer, true); var c = sample.Case;
            c.Consumer.In[1] = c.F.Constant(c.Final, beforeBits, VT.I32);
            var (builder, body) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, "canonical Single constant has a bit-exact witness");
            HExpr arg = Invocation(sample, body).Arguments[0];
            Program.Check(arg is HConst, "native scalar Single constant reaches the actual emitted argument");
            ((HConst)arg).Value = BitConverter.Int32BitsToSingle(afterBits);
            string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && before == c.F.IrSnapshot(),
                "changing signed zero or NaN payload invalidates the actual argument witness");
            negative++;
        }
        Console.WriteLine($"SINGLE_ARGUMENT_METHODINFO_SMOKE positive={positive} negative={negative} " +
            $"whole_runtime={runtime} checks={Program.Checks - first}");
    }

    private static HCall Invocation(Sample sample, HMethod body) => Program.Expressions(body).OfType<HCall>()
        .Single(x => ReferenceEquals(x.Method, sample.Case.ConsumerMethod));
    private static HField Field(Sample sample, HMethod body) => (HField)((HConv)Invocation(sample, body).Arguments[0]).Operand;

    private sealed class Sample
    {
        internal readonly UnusedMethodInfoInterfaceCases.Case Case = new(
            UnusedMethodInfoInterfaceCases.ConsumerKind.SingleFloating);
        internal readonly Node? Narrow, Extension, FieldRead;
        internal readonly FieldDef? Field;

        internal Sample(Source source, bool narrow)
        {
            var c = Case; var f = c.F;
            if (narrow)
            {
                Block bypass = c.FirstPhi.Block!.Preds[1];
                Node zero = f.Constant(f.Join, 0, VT.I32);
                Narrow = f.Function.NewNode(Op.Phi, VT.I32, bypass, zero); bypass.Phis.Add(Narrow);
                Extension = f.Insert(bypass.Terminator!, Op.ZExt, VT.I64, Narrow);
                c.FirstPhi.In[1] = Extension;
            }
            if (source == Source.Parameter)
            {
                f.Caller.Parameters = [.. f.Caller.Parameters, new ParamDef
                    { Position = 3, Name = "fraction", Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4) }];
                int lane = f.Function.Regs.FloatLane(0, 0);
                Node argument = f.Function.NewNode(Op.Param, VT.I32, null); argument.Imm = lane;
                f.Function.Params[lane] = argument; c.Consumer.In[1] = argument;
            }
            else if (source == Source.ConvertedField)
            {
                Field = new FieldDef
                {
                    Index = f.Model.Fields.Length, Name = "Position", DeclaringType = f.Payload,
                    Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4), Offset = 16, Attrs = 6,
                };
                f.Payload.Fields = [Field]; f.Model.Fields = [.. f.Model.Fields, Field];
                Node address = f.Insert(c.Consumer, Op.Add, VT.I64, f.PayloadNode, f.Constant(c.Final, 16));
                FieldRead = f.Insert(c.Consumer, Op.Load, VT.I32, address);
                Node converted = f.Insert(c.Consumer, Op.SIntToF, VT.F32, FieldRead);
                c.Consumer.In[1] = f.Insert(c.Consumer, Op.FToBits, VT.I32, converted);
            }
        }
    }
}
