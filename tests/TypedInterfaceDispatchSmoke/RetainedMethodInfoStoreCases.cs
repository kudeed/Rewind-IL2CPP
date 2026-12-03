using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class RetainedMethodInfoStoreCases
{
    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var shape in new[] { (false, false, false, false), (true, false, false, false),
                     (true, true, true, false), (true, false, true, true) })
        {
            var c = new Case(shape.Item1, shape.Item2, shape.Item3, shape.Item4);
            var (builder, before) = c.Build();
            Program.Check(before.Problems.Count != 0 && builder.TypedInterfaceSearchCollapses.Count == 0,
                "retained selected word initially keeps the real extra x1 live");
            Node[] kept = [c.OwnerLoad, c.FlagLoad, c.Widened, c.Condition, c.Source, c.Store];
            Node[][] inputs = kept.Select(n => n.In.ToArray()).ToArray();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 1,
                "one complete metadata contract admits the separately retained word source");
            Program.Check(kept.Select((n, i) => !n.Dead && n.In.SequenceEqual(inputs[i])).All(v => v) &&
                !c.Original.Consumer.Dead && !c.F.Dispatch.Dead && !c.F.Argument.In[0].Dead,
                "all original reads, selection, Store, producer and actual consumer remain identical");
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0, "retained input proof is consumed once");
            DeadCode.Run(c.F.Function);
            var (typed, _) = c.Build();
            Program.Check(c.F.Second.Dead && typed.TypedInterfaceSearchCollapses.Count == 1 &&
                TypedInterfaceSearchCollapse.Fold(c.F.Function, typed.TypedInterfaceSearchCollapses,
                    c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt) == 1,
                "ordinary DCE retires only captured x1; the unchanged interface search can fold");
            DeadCode.Run(c.F.Function);
            var (_, after) = c.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "complete rebuilt body has no suppressed gap: " + string.Join("; ", after.Problems));
            Program.Check(kept.All(n => !n.Dead) && !c.Original.Consumer.Dead &&
                (c.Pair == null || !c.Pair.Low.Dead && !c.Pair.High.Dead),
                "retained effect graph and both actual pair lanes survive normal cleanup");
            if (c.Protected)
                Program.Check(after.TryRegions.Count == 1 && HirCleanup.CheckTryRegions(after) == null &&
                    c.F.Function.TryRegions.Count == 1 && c.F.Function.TryGates().Count() == 1,
                    "the real try gate and catch handler remain attached after trim and lookup fold");
            runtime += RetainedMethodInfoStoreRuntime.Verify(c, after); positive++;
        }

        foreach (var (name, change) in new (string, Action<Case>)[]
        {
            ("source has no independently retained Store", c => c.Store.Dead = true),
            ("Store retains a different word", c => c.Store.In[1] = c.Source.In[1]),
            ("source is no longer a 64-bit word", c => c.Source.Type = VT.I32),
            ("Store has opaque effects", c => c.Store.Aux = new object()),
            ("Store has no original PC", c => c.Store.Addr = 0),
            ("wrong receiver is no longer actual x0", c => c.OwnerAddress.In[0] = c.F.ReceiverNode),
            ("source predicate is not the original byte load", c => c.FlagLoad.Type = VT.I16),
            ("source byte conversion changes sign", c => c.Widened.Op = Op.SExt),
            ("predicate compares another value", c => c.Condition.In[1] = c.Constant(1, VT.I32)),
            ("selection arm has a real memory read", c => c.Source.In[1] = c.OwnerLoad),
            ("selection arm is undefined", c => c.Source.In[1] = c.Constant(0, op: Op.Undef)),
            ("unknown real use of selected word", c => c.ExtraCall(c.Source)),
            ("capture is another actual argument", c => c.Original.Consumer.In[0] = c.Source),
            ("retaining Store is after a call", c => c.InsertBeforeStore(Op.Call, VT.None).Aux = new CallInfo()),
            ("unrelated read interleaves source and Store", c => c.InsertBeforeStore(Op.Load, VT.I64, c.F.PayloadNode)),
            ("retaining Store precedes selection", c =>
            { c.Block.Nodes.Remove(c.Store); c.Block.Nodes.Insert(c.Block.Nodes.IndexOf(c.Source), c.Store); }),
            ("captured Phi has incomplete predecessors", c => c.Original.FirstPhi.Block!.Preds.RemoveAt(0)),
            ("receiver object field changed native offset", c => c.OwnerAddress.In[1].Imm += 8),
            ("flag changed native offset", c => c.FlagAddress.In[1].Imm++),
            ("retaining Store changed native offset", c => c.StoreAddress.In[1].Imm += 8),
            ("native Store is only 32 bits", c => c.Original.Image.Word(c.Store.Addr, 0xB9003041)),
            ("native Store uses stack instead of receiver", c => c.Original.Image.Word(c.Store.Addr, 0xF90033E1)),
            ("native owner load changed width", c => c.Original.Image.Word(c.OwnerLoad.Addr, 0xB9401448)),
            ("native flag is signed", c => c.Original.Image.Word(c.FlagLoad.Addr, 0x39C04109)),
            ("native flag uses another object", c => c.Original.Image.Word(c.FlagLoad.Addr, 0x39404149)),
            ("source Store moved to another block", c => c.Store.Block = c.Original.Final),
        })
        {
            var c = new Case(pair: true, preIndex: true, protect: true); var (builder, _) = c.Build();
            change(c); string before = c.F.IrSnapshot();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 0 && UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 &&
                c.F.IrSnapshot() == before, name + " refuses without rewriting effects"); negative++;
        }
        foreach (var (name, change) in new (string, Action<Case>)[]
        {
            ("native read bytes", c => c.Original.Image.Word(c.OwnerLoad.Addr, 0xD503201F)),
            ("native interleaved bytes", c => c.Original.Image.Word(c.Condition.Addr, 0xD503201F)),
            ("native Store bytes", c => c.Original.Image.Word(c.Store.Addr, 0xD503201F)),
            ("source input array", c => c.Source.In = c.Source.In.ToArray()),
            ("source choice", c => c.Source.In[1] = c.Source.In[2]),
            ("source predicate", c => c.Condition.Op = Op.CmpNe),
            ("source deadness", c => c.Source.Dead = true),
            ("Store value", c => c.Store.In[1] = c.Source.In[1]),
            ("Store address", c => c.StoreAddress.In[1].Imm += 8),
            ("new real use", c => c.ExtraCall(c.Source)),
            ("parameter mapping", c => c.F.Function.Params[2] = c.F.ReceiverNode),
            ("read ordering", c => { c.Block.Nodes.Remove(c.OwnerLoad); c.Block.Nodes.Add(c.OwnerLoad); }),
            ("protected scope", c => c.Block.Scope = -1),
            ("real handler identity", c => c.F.Function.TryRegions[0].Funclet += 4),
            ("actual handler edge", c => c.F.Function.Blocks[0].Succs.Reverse()),
            ("real pair second lane", c => c.Pair!.High.Imm = CallResult.IntReturn),
        })
        {
            var c = new Case(pair: true, preIndex: true, protect: true); var (builder, _) = c.Build();
            var proofs = builder.PlanUnusedMethodInfoInputs(); Program.Check(proofs.Count == 1, name + ": original proof");
            change(c); string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && c.F.IrSnapshot() == before,
                name + " invalidates captured witness"); negative++;
        }
        Console.WriteLine($"RETAINED METHODINFO STORE PASS {positive} positive, {negative} negative, {runtime} whole runtime, {Program.Checks - first} checks");
    }

    internal sealed class Case
    {
        internal const long ChoiceTrue = 0x123456789ABCDEF, ChoiceFalse = -0x123456789;
        internal readonly UnusedMethodInfoPairCases.Case? Pair;
        internal readonly UnusedMethodInfoInterfaceCases.Case Original;
        internal Fixture F => Original.F;
        internal readonly TypeDef Control;
        internal readonly FieldDef[] PayloadFields;
        internal readonly FieldDef FlagField;
        internal readonly Block Block;
        internal readonly Node OwnerAddress, OwnerLoad, FlagAddress, FlagLoad, Widened, Condition, Source, StoreAddress, Store;
        internal readonly bool Generic, Protected;
        internal MethodDef? Caught;

        internal Case(bool pair = false, bool generic = false, bool preIndex = false, bool protect = false)
        {
            Generic = generic; Protected = protect;
            if (pair) { Pair = new(generic, chain: true); Original = Pair.Original; }
            else Original = new(nativeChain: true);
            Control = new TypeDef { Index = F.Model.Types.Length, Namespace = "Fixture", Name = "Control",
                Assembly = F.Payload.Assembly, Flags = 1 | TypeDef.Sealed, BaseType = F.Object.Sig,
                Sizes = new RawTypeSizes(24, 8, 0, 0) };
            Control.Sig = F.Model.Sigs.TypeDef(Control); Control.Assembly.Types.Add(Control);
            F.Model.Types = [.. F.Model.Types, Control];
            int fieldIndex = F.Model.Fields.Length;
            FieldDef Field(string name, TypeSig type, int offset) => new()
                { Index = fieldIndex++, Name = name, Type = type, Offset = offset, Attrs = 6, DeclaringType = F.Payload };
            PayloadFields = [Field("Value", F.Long, 16), Field("Source", F.Payload.Sig, 24),
                Field("Token", F.Model.Sigs.Primitive(Il2CppTypeEnum.I2), 32), Field("Control", Control.Sig, 40),
                Field("Selected", F.Long, 48)];
            F.Payload.Fields = PayloadFields; F.Payload.Sizes = new RawTypeSizes(56, 40, 0, 0);
            FlagField = new FieldDef { Index = fieldIndex, Name = "Flag", Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean),
                Offset = 16, Attrs = 6, DeclaringType = Control };
            Control.Fields = [FlagField]; F.Model.Fields = [.. F.Model.Fields, .. PayloadFields, FlagField];

            Block = F.Function.Blocks.Single(b => b.Id == 7);
            Node end = Block.Terminator!; Block.Nodes.Remove(end);
            OwnerAddress = F.Add(Block, Op.Add, VT.I64, F.PayloadNode, Constant(40));
            OwnerLoad = F.Add(Block, Op.Load, VT.I64, OwnerAddress);
            FlagAddress = F.Add(Block, Op.Add, VT.I64, OwnerLoad, Constant(16));
            FlagLoad = F.Add(Block, Op.Load, VT.I8, FlagAddress);
            Widened = F.Add(Block, Op.ZExt, VT.I32, FlagLoad);
            Condition = F.Add(Block, Op.CmpEq, VT.I1, Widened, Constant(0, VT.I32));
            Source = F.Add(Block, Op.Select, VT.I64, Condition, Constant(ChoiceTrue), Constant(ChoiceFalse));
            StoreAddress = F.Add(Block, Op.Add, VT.I64, F.PayloadNode, Constant(48));
            Store = F.Add(Block, Op.Store, VT.None, StoreAddress, Source);
            end.Addr = Block.End - 4; Block.Nodes.Add(end);
            Original.FirstPhi.In[1] = Source;
            for (ulong pc = Block.Start; pc < Block.End; pc += 4) Original.Image.Word(pc, 0xD503201F);
            Original.Image.Word(OwnerLoad.Addr, 0xF9401448); // LDR X8,[X2,#40]
            Original.Image.Word(FlagLoad.Addr, 0x39404109); // LDRB W9,[X8,#16]
            Original.Image.Word(Condition.Addr, 0x7100013F); // CMP W9,#0
            Original.Image.Word(Source.Addr, 0x9A8B0141); // CSEL X1,X10,X11,EQ
            Original.Image.Word(Store.Addr, preIndex ? 0xF8030C41u : 0xF9001841u);
            if (protect) Protect();
        }

        internal Node Constant(long value, VT type = VT.I64, Op op = Op.Const) =>
            new() { Id = F.Function.NextId++, Op = op, Type = type, Imm = value };
        internal (HirBuilder Builder, HMethod Body) Build() => Original.Build();
        internal Node InsertBeforeStore(Op op, VT type, params Node[] inputs) => F.Insert(Store, op, type, inputs);
        internal void ExtraCall(Node source)
        {
            Node call = F.Insert(Block.Terminator!, Op.Call, VT.None, source);
            call.Aux = new CallInfo { Target = 0x7F00, Slots = [new(ArgSlotKind.IntReg, 0)] };
        }

        private void Protect()
        {
            var exception = new TypeDef { Index = F.Model.Types.Length, Namespace = "System", Name = "Exception",
                Assembly = F.Object.Assembly, Flags = 1, BaseType = F.Object.Sig };
            exception.Sig = F.Model.Sigs.TypeDef(exception); exception.Assembly.Types.Add(exception);
            F.Model.Types = [.. F.Model.Types, exception];
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Fixture.Private)!.GetValue(F.Model)!;
            names.Add(exception.FullName, exception);
            Caught = new MethodDef { Index = F.Model.Methods.Length, Name = "Caught", DeclaringType = F.Host,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = F.Long, Address = 0x7400,
                Parameters = [new ParamDef { Position = 0, Name = "exception", Type = exception.Sig }] };
            F.Model.Methods = [.. F.Model.Methods, Caught]; F.Model.MethodsByAddress[Caught.Address] = [Caught];
            F.Host.Methods = [.. F.Host.Methods, Caught];
            foreach (Block block in F.Function.Blocks) block.Scope = 0;
            var gate = new Block { Id = 10, Start = F.Start.Start, End = F.Start.Start };
            var handler = new Block { Id = 11, Start = 0x10800, End = 0x10880, Scope = 1 };
            F.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = handler.Start });
            F.Function.Blocks.Insert(0, gate); F.Function.Blocks.Add(handler);
            Node enter = F.Add(gate, Op.Idiom, VT.I1); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
            F.Add(gate, Op.Branch, VT.None, enter); gate.Succs.Add(handler); gate.Succs.Add(F.Start);
            handler.Preds.Add(gate); F.Start.Preds.Add(gate);
            Node wrapper = F.Add(handler, Op.Idiom, VT.I64); wrapper.Imm = (long)IdiomKind.CaughtWrapper; wrapper.Aux = 0;
            Node error = F.Add(handler, Op.Load, VT.I64, wrapper); Node call = F.Add(handler, Op.Call, VT.None, error);
            call.Aux = new CallInfo { Target = Caught.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node value = F.Add(handler, Op.Proj, VT.I64, call); value.Imm = CallResult.IntReturn;
            F.Add(handler, Op.Return, VT.None, value);
        }
    }
}
