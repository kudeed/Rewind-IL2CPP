using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class PairedFrameLifetimeCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0;
        var graph = new RawPairGraph();
        Node[] effects = graph.Effects();
        ulong[] pcs = effects.Select(n => n.Addr).ToArray();
        int moved = graph.Split(out string trace);
        Program.Check(moved == 1 && PairNotes(trace) == 2, "two original pair definitions form two whole lifetimes");
        graph.CheckWholeEpochs();
        Program.Check(effects.SequenceEqual(graph.Effects()) && pcs.SequenceEqual(effects.Select(n => n.Addr)),
            "pair coupling preserves every original effect, order and PC");
        positive++;

        // A complete pair remains whole even when only one half has a later
        // read. Coupling is conservative; it does not invent a memory read.
        var oneRead = new RawPairGraph();
        oneRead.Remove(oneRead.HighReads[1]);
        oneRead.Split(out string oneReadTrace);
        Program.Check(PairNotes(oneReadTrace) == 2 && !oneRead.HighStores[1].Dead &&
            oneRead.Offset(oneRead.HighStores[1]) == oneRead.Offset(oneRead.LowStores[1]) + 8,
            "unread upper half is retained with the observed complete definition");
        positive++;

        foreach (var (name, change) in new (string, Action<RawPairGraph>)[]
        {
            ("different-call", g => g.HighValues[1].In[0] = g.Calls[0]),
            ("different-native-PC", g => g.HighStores[1].Addr += 4),
            ("missing-high-store", g => g.Remove(g.HighStores[1])),
            ("duplicate-low-lane", g => g.HighValues[1].Imm = CallResult.IntReturn),
            ("wrong-upper-width", g => g.HighValues[1].Type = VT.I32),
            ("wrong-low-width", g => g.LowValues[1].Type = VT.I32),
            ("gap-between-words", g => g.HighStores[1].In[0].In[1].Imm = -64),
            ("reversed-words", g =>
            {
                g.LowStores[1].In[0].In[1].Imm = -72;
                g.HighStores[1].In[0].In[1].Imm = -80;
            }),
            ("zero-store-PC", g => g.LowStores[1].Addr = g.HighStores[1].Addr = 0),
            ("zero-producer-PC", g => g.Calls[1].Addr = 0),
            ("dead-projection", g => g.HighValues[1].Dead = true),
            ("producer-no-return", g => ((CallInfo)g.Calls[1].Aux!).NoReturn = true),
            ("producer-intrinsic", g => ((CallInfo)g.Calls[1].Aux!).Intrinsic = "unknown"),
            ("intervening-call", g => g.Interpose(Op.Call)),
            ("intervening-read", g => g.Interpose(Op.Load)),
            ("intervening-store", g => g.Interpose(Op.Store)),
            ("different-block-and-scope", g => g.CrossScope())
        })
        {
            var rejected = new RawPairGraph(); change(rejected);
            rejected.Split(out string rejectedTrace);
            Program.Check(PairNotes(rejectedTrace) == 1, name + ": the changed second pair is not a coupling witness");
            Program.Check(!rejected.Calls[0].Dead && !rejected.Calls[1].Dead,
                name + ": coupling refusal never removes a producer");
            negative++;
        }

        var otherAbi = new RawPairGraph(); otherAbi.Function.Regs = RegisterModel.Win64;
        // Keep the same physical input under the other register model. The
        // pass must reject the ARM64-specific pair constraint, not lack an SP.
        otherAbi.Function.Params[RegisterModel.Win64.StackPointer] = otherAbi.Stack;
        otherAbi.Split(out string otherTrace);
        Program.Check(PairNotes(otherTrace) == 0, "another physical ABI does not acquire an ARM64 pair constraint"); negative++;

        var unselected = new RawPairGraph(); string original = unselected.Function.Dump();
        Program.Check(unselected.Split(out _, []) == 0 && unselected.Function.Dump() == original,
            "physical co-location alone does not authorize a new conflicting object"); negative++;

        foreach (int escapedAt in new[] { -80, -72 })
        {
            var escaped = new RawPairGraph(); escaped.Escape(escapedAt);
            string before = escaped.Function.Dump();
            Program.Check(escaped.Split(out _) == 0 && escaped.Function.Dump() == before,
                "an unknown escape of either word blocks the entire 16-byte object"); negative++;
        }

        var partial = new RawPairGraph(); partial.Remove(partial.HighStores[1]); partial.ReadWhole();
        string partialBefore = partial.Function.Dump();
        Program.Check(partial.Split(out _) == 0 && partial.Function.Dump() == partialBefore,
            "a whole read after a partial overwrite keeps the old upper and new lower definitions joined"); negative++;

        var protectedGraph = new RawPairGraph(); protectedGraph.AddHandlerRead();
        string protectedBefore = protectedGraph.Function.Dump();
        Program.Check(protectedGraph.Split(out _) == 0 && protectedGraph.Function.Dump() == protectedBefore,
            "handler reads join every protected definition; pair constraints cannot bypass EH dependencies"); negative++;

        // The contract is consumed immediately, not cached across invocations.
        // Re-collecting after an input mutation sees its current physical shape.
        var stale = new RawPairGraph(); stale.Split(out _, []);
        stale.HighStores[1].Addr += 4; stale.Split(out string staleTrace);
        Program.Check(PairNotes(staleTrace) == 1, "no stale pair witness survives changed native inputs"); negative++;

        var managed = new ManagedPairFrameGraph();
        var (beforeBuilder, beforeBody) = managed.Build();
        Program.Check(beforeBuilder.FrameConflicts.Contains(-80) && beforeBody.Problems.Any(p =>
            p.Contains("complete paired aggregate return stored in an incompatible stack object", StringComparison.Ordinal)),
            "real HirBuilder finds the exact incompatible complete aggregate in the reused slot");
        Node[] nativeEffects = managed.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).ToArray();
        int split = StackSplitting.Run(managed.Function, beforeBuilder.FrameConflicts,
            managed.Extent, (_, _) => false, (_, _) => true, reach: beforeBuilder.ReachThrough);
        Program.Check(split > 0, "the existing typed-conflict entry requests the physical lifetime split");
        Program.Check(nativeEffects.SequenceEqual(managed.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect)),
            "the production HIR fixture preserves native effects through the split");
        managed.CheckWholePairs();
        var (_, afterBody) = managed.Build();
        Program.Check(!afterBody.Problems.Any(p => p.Contains("incompatible stack object", StringComparison.Ordinal)),
            "the rebuilt frame no longer assigns the plain aggregate to its older incompatible container");
        int plainAt = managed.Offset(managed.PlainLowStore);
        Program.Check(afterBody.FrameTypes.TryGetValue(plainAt, out TypeSig? plainType) &&
            (plainType.Key == managed.PairContainer.Sig.Key || plainType.Key == managed.F.Pair.Sig.Key),
            "the complete moved plain pair receives its exact declared aggregate or container type");
        Program.Check(!Program.Expressions(afterBody).OfType<HOpaque>().Any(),
            "the actual rebuilt managed fixture has no native placeholders");
        int runtime = PairedFrameRuntimeChecks.Verify(managed, afterBody);
        positive++;
        Console.WriteLine($"PAIRED_FRAME_LIFETIME_PASS positive={positive} negative={negative} clr={runtime} original_hits_claimed=0");
    }

    private static int PairNotes(string trace) => trace.Split('\n').Count(s => s.Contains("paired return definition [", StringComparison.Ordinal));

    private sealed class RawPairGraph
    {
        internal readonly Function Function = new() { Address = 0x4000, End = 0x4900, Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0, Start = 0x4000, End = 0x4700 };
        internal readonly Node Stack;
        internal readonly Node[] Calls = new Node[2], LowValues = new Node[2], HighValues = new Node[2],
            LowStores = new Node[2], HighStores = new Node[2], Marks = new Node[2], LowReads = new Node[2], HighReads = new Node[2];
        internal RawPairGraph()
        {
            Function.Blocks.Add(Block);
            Stack = Function.NewNode(Op.Param, VT.I64, null); Stack.Imm = Function.Regs.StackPointer;
            Function.Params[Function.Regs.StackPointer] = Stack;
            for (int i = 0; i < 2; i++)
            {
                Calls[i] = Call(Block, 0x9000UL + (ulong)i);
                LowValues[i] = N(Block, Op.Proj, VT.I64, Calls[i]); LowValues[i].Imm = CallResult.IntReturn;
                HighValues[i] = N(Block, Op.Proj, VT.I64, Calls[i]); HighValues[i].Imm = CallResult.IntReturn2;
                LowStores[i] = N(Block, Op.Store, VT.None, Address(Block, -80), LowValues[i]);
                HighStores[i] = N(Block, Op.Store, VT.None, Address(Block, -72), HighValues[i]);
                HighStores[i].Addr = LowStores[i].Addr;
                Marks[i] = Call(Block, 3, Address(Block, -80));
                LowReads[i] = N(Block, Op.Load, VT.I64, Address(Block, -80));
                HighReads[i] = N(Block, Op.Load, VT.I64, Address(Block, -72));
            }
            N(Block, Op.Return, VT.None, LowReads[1], HighReads[1]);
        }
        internal Node[] Effects() => Function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.IsEffect).ToArray();
        internal int Offset(Node access) => checked((int)access.In[0].In[1].Imm);
        internal int Split(out string output, IEnumerable<int>? conflicts = null)
        {
            var lines = new List<string>(); Action<string>? saved = StackSplitting.Trace; bool detail = StackSplitting.Detail;
            try
            {
                StackSplitting.Trace = lines.Add; StackSplitting.Detail = true;
                return StackSplitting.Run(Function, conflicts ?? [-80],
                    (call, _) => call.Aux is CallInfo { Target: 3 } ? 8 : call.Aux is CallInfo { Target: 5 } ? 16 : -1,
                    (_, _) => false, (_, _) => true);
            }
            finally { StackSplitting.Trace = saved; StackSplitting.Detail = detail; output = string.Join('\n', lines); }
        }
        internal void CheckWholeEpochs()
        {
            Program.Check(Offset(LowStores[0]) != Offset(LowStores[1]), "different complete epochs receive different locations");
            for (int i = 0; i < 2; i++)
                Program.Check(Offset(HighStores[i]) == Offset(LowStores[i]) + 8 &&
                    Offset(Marks[i]) == Offset(LowStores[i]) && Offset(LowReads[i]) == Offset(LowStores[i]) &&
                    Offset(HighReads[i]) == Offset(LowStores[i]) + 8,
                    "both original words, bounded marker and per-word reads stay in one epoch");
        }
        internal void Remove(Node node) { node.Dead = true; node.Block!.Nodes.Remove(node); }
        internal void Interpose(Op op)
        {
            Node high = HighStores[1]; int at = Block.Nodes.IndexOf(high);
            Node effect = op switch
            {
                Op.Call => Call(Block, 0x9800),
                Op.Load => N(Block, Op.Load, VT.I64, LowStores[1].In[0]),
                _ => N(Block, Op.Store, VT.None, LowStores[1].In[0], LowValues[1])
            };
            Block.Nodes.Remove(effect); Block.Nodes.Insert(at, effect);
        }
        internal void CrossScope()
        {
            int at = Block.Nodes.IndexOf(HighStores[1]);
            var tail = new Block { Id = 1, Start = 0x4700, End = 0x4800, Scope = 0 };
            foreach (Node n in Block.Nodes.Skip(at).ToArray()) { Block.Nodes.Remove(n); n.Block = tail; tail.Nodes.Add(n); }
            Function.Blocks.Add(tail); Function.TryRegions.Add(new() { Index = 0, Outer = -1, Funclet = 0x4800 });
            var handler = new Block { Id = 2, Start = 0x4800, End = 0x4900, Scope = 1 }; Function.Blocks.Add(handler);
            Node enter = N(Block, Op.Idiom, VT.I1); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
            N(Block, Op.Branch, VT.None, enter); Link(Block, handler); Link(Block, tail); N(handler, Op.Return, VT.None);
        }
        internal void Escape(int offset)
        {
            Node address = Address(Block, offset), outside = Function.NewNode(Op.Param, VT.I64, null);
            Function.Params[0] = outside; outside.Imm = 0;
            InsertBeforeReturn(N(Block, Op.Store, VT.None, outside, address));
        }
        internal void ReadWhole() => InsertBeforeReturn(Call(Block, 5, Address(Block, -80)));
        internal void AddHandlerRead()
        {
            Block.Scope = 0;
            var gate = new Block { Id = 1, Start = 0x3F00, End = 0x4000 };
            var handler = new Block { Id = 2, Start = 0x4800, End = 0x4900, Scope = 1 };
            Function.Blocks.Insert(0, gate); Function.Blocks.Add(handler);
            Function.TryRegions.Add(new() { Index = 0, Outer = -1, Funclet = handler.Start });
            Node enter = N(gate, Op.Idiom, VT.I1); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
            N(gate, Op.Branch, VT.None, enter); Link(gate, handler); Link(gate, Block);
            Call(handler, 5, Address(handler, -80)); N(handler, Op.Return, VT.None);
        }
        private void InsertBeforeReturn(Node node)
        {
            Block.Nodes.Remove(node); int at = Block.Nodes.FindIndex(n => n.Op == Op.Return); Block.Nodes.Insert(at, node);
        }
        private Node N(Block block, Op op, VT type, params Node[] input)
        {
            Node n = Function.NewNode(op, type, block, input); n.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            // Keep the original terminator last when adding later observations.
            int at = block.Nodes.FindIndex(item => item.IsTerminator);
            if (at < 0) block.Nodes.Add(n); else block.Nodes.Insert(at, n);
            return n;
        }
        private Node Constant(Block block, long value) { Node n = N(block, Op.Const, VT.I64); n.Imm = value; return n; }
        private Node Address(Block block, int offset) => N(block, Op.Add, VT.I64, Stack, Constant(block, offset));
        private Node Call(Block block, ulong target, params Node[] inputs)
        {
            Node n = N(block, Op.Call, VT.None, inputs);
            n.Aux = new CallInfo { Target = target, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() }; return n;
        }
        private static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    }
}

internal sealed class ManagedPairFrameGraph
{
    internal readonly Fixture F = new();
    internal Function Function => F.Function;
    internal readonly TypeDef Wide, WideContainer, PairContainer;
    internal readonly FieldDef[] WideFields;
    internal readonly FieldDef WideTask, PairTask;
    internal readonly MethodDef ProduceWide, ProducePair, ConsumeWide, ConsumePair;
    internal readonly Node WideLowStore, WideHighStore, PlainLowStore, PlainHighStore;
    private readonly Block _block;
    private readonly Node _stack;

    internal ManagedPairFrameGraph()
    {
        F.PairFields[0].Type = F.Payload.Sig;
        F.PairFields[1].Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        F.Caller.Parameters = [new() { Position = 0, Name = "number", Type = F.Long },
            new() { Position = 1, Name = "payload", Type = F.Payload.Sig }];
        Wide = ValueType(6, "Wide"); WideContainer = ValueType(7, "WideContainer"); PairContainer = ValueType(8, "PairContainer");
        WideFields = [Field(2, Wide, "Source", F.Payload.Sig, 16),
            Field(3, Wide, "Result", F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean), 24),
            Field(4, Wide, "Token", F.Model.Sigs.Primitive(Il2CppTypeEnum.I2), 26)];
        Wide.Fields = WideFields;
        WideTask = Field(5, WideContainer, "Task", Wide.Sig, 16); WideContainer.Fields = [WideTask];
        PairTask = Field(6, PairContainer, "Task", F.Pair.Sig, 16); PairContainer.Fields = [PairTask];
        ParamDef[] producerArgs = [new() { Position = 0, Name = "number", Type = F.Long }, new() { Position = 1, Name = "payload", Type = F.Payload.Sig }];
        ProduceWide = Method(4, "ProduceWide", 0xA100, Wide.Sig, producerArgs);
        ProducePair = Method(5, "ProducePair", 0xA200, F.Pair.Sig, producerArgs);
        ConsumeWide = Method(6, "ConsumeWide", 0xA300, F.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            [new() { Position = 0, Name = "value", Type = F.Model.Sigs.ByRef(WideContainer.Sig) }]);
        ConsumePair = Method(7, "ConsumePair", 0xA400, F.Long,
            [new() { Position = 0, Name = "value", Type = F.Model.Sigs.ByRef(PairContainer.Sig) }]);
        F.Model.Types = [.. F.Model.Types, Wide, WideContainer, PairContainer];
        F.Model.Fields = [.. F.Model.Fields, .. WideFields, WideTask, PairTask];
        F.Model.Methods = [.. F.Model.Methods, ProduceWide, ProducePair, ConsumeWide, ConsumePair];
        F.Host.Methods = [F.Caller, F.Stage, ProduceWide, ProducePair, ConsumeWide, ConsumePair];
        Function.Blocks.Clear(); Function.Params.Clear();
        _block = new() { Id = 0, Start = 0x5000, End = 0x5800 }; Function.Blocks.Add(_block);
        Function.Address = _block.Start; Function.End = _block.End;
        _stack = Param(Function.Regs.StackPointer); Node number = Param(0), payload = Param(1);
        Node first = Call(ProduceWide, number, payload);
        (WideLowStore, WideHighStore) = StorePair(first);
        CopyPair(-128); Call(ConsumeWide, Address(-128));
        Node second = Call(ProducePair, number, payload);
        (PlainLowStore, PlainHighStore) = StorePair(second);
        CopyPair(-160); Node consumed = Call(ConsumePair, Address(-160));
        Node result = Projection(consumed, CallResult.IntReturn); N(Op.Return, VT.None, result);
    }

    internal (HirBuilder Builder, HMethod Body) Build()
    {
        var lifted = new LiftedMethod { Method = F.Caller, Function = Function,
            Abi = F.Analysis.Abi.For(F.Caller, [], []), Normalization = new NormalizeResult() };
        var builder = new HirBuilder(F.Analysis, lifted); HMethod body = builder.Build();
        for (int round = 0; round < 4 && (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined); round++)
        {
            builder = new HirBuilder(F.Analysis, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
            body = builder.Build();
        }
        return (builder, body);
    }
    internal int Extent(Node call, int _) => call.Aux is CallInfo { Target: 0xA300 or 0xA400 } ? 16 : -1;
    internal int Offset(Node store) => checked((int)store.In[0].In[1].Imm);
    internal void CheckWholePairs()
    {
        Program.Check(Offset(WideLowStore) != Offset(PlainLowStore), "incompatible typed epochs use separate stack objects");
        Program.Check(Offset(WideHighStore) == Offset(WideLowStore) + 8 && Offset(PlainHighStore) == Offset(PlainLowStore) + 8,
            "both plain and three-field producers retain their complete original register pair");
    }
    private TypeDef ValueType(int index, string name)
    {
        var type = new TypeDef { Index = index, Namespace = "PairFrameRuntime", Name = name, Assembly = F.Host.Assembly,
            IsValueType = true, Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed, Sizes = new RawTypeSizes(32, 16, 0, 0) };
        type.Sig = F.Model.Sigs.TypeDef(type); type.Assembly.Types.Add(type); return type;
    }
    private static FieldDef Field(int index, TypeDef owner, string name, TypeSig type, int offset) =>
        new() { Index = index, DeclaringType = owner, Name = name, Type = type, Offset = offset, Attrs = 6 };
    private MethodDef Method(int index, string name, ulong address, TypeSig returned, ParamDef[] parameters)
    {
        var method = new MethodDef { Index = index, Name = name, DeclaringType = F.Host, Address = address,
            ReturnType = returned, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, Parameters = parameters };
        F.Model.MethodsByAddress[address] = [method]; return method;
    }
    private Node Param(int register)
    {
        Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n;
    }
    private Node N(Op op, VT type, params Node[] input)
    {
        Node n = Function.NewNode(op, type, _block, input); n.Addr = _block.Start + (ulong)_block.Nodes.Count * 4; _block.Nodes.Add(n); return n;
    }
    private Node Constant(long value) { Node n = N(Op.Const, VT.I64); n.Imm = value; return n; }
    private Node Address(int offset) => N(Op.Add, VT.I64, _stack, Constant(offset));
    private Node Projection(Node call, int lane) { Node n = N(Op.Proj, VT.I64, call); n.Imm = lane; n.Addr = call.Addr; return n; }
    private Node Call(MethodDef method, params Node[] inputs)
    {
        Node n = N(Op.Call, VT.None, inputs);
        n.Aux = new CallInfo { Target = method.Address, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() }; return n;
    }
    private (Node, Node) StorePair(Node call)
    {
        Node low = Projection(call, CallResult.IntReturn), high = Projection(call, CallResult.IntReturn2);
        Node first = N(Op.Store, VT.None, Address(-80), low), second = N(Op.Store, VT.None, Address(-72), high);
        second.Addr = first.Addr; return (first, second);
    }
    private void CopyPair(int destination)
    {
        Node low = N(Op.Load, VT.I64, Address(-80)), high = N(Op.Load, VT.I64, Address(-72)); high.Addr = low.Addr;
        Node first = N(Op.Store, VT.None, Address(destination), low), second = N(Op.Store, VT.None, Address(destination + 8), high);
        second.Addr = first.Addr;
    }
}
