using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using System.Runtime.InteropServices;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class CrossBlockCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;

    internal static void Run()
    {
        Program.Check(Environment.Is64BitProcess, "cross-block pointer runtime is 64-bit");
        Program.Snapshot(false, split: true);
        // The same control-flow shape with a distinct native load must still recapture.
        Program.Snapshot(true, split: true);
        Execute(loop: false);
        Execute(loop: true);
        Guards();
    }

    private static (HirBuilder Builder, HMethod Body) Build(Fixture fixture, Function function)
    {
        var builder = new HirBuilder(fixture.Analysis, new LiftedMethod { Method = fixture.Caller,
            Abi = fixture.Analysis.Abi.For(fixture.Caller, [], []), Function = function,
            Normalization = new NormalizeResult() });
        return (builder, builder.Build());
    }

    private sealed class Graph
    {
        internal readonly Fixture Fixture = new(snapshot: true);
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x5000, End = 0x5500 };

        internal Block Block()
        {
            int id = Function.Blocks.Count;
            var block = new Block { Id = id, Start = 0x5000 + (ulong)id * 0x100,
                End = 0x5100 + (ulong)id * 0x100 };
            Function.Blocks.Add(block);
            return block;
        }

        internal Node Param(int register)
        {
            Node node = Function.NewNode(Op.Param, VT.I64, null);
            node.Imm = register;
            Function.Params[register] = node;
            return node;
        }

        internal Node Add(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs);
            node.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(node);
            return node;
        }

        internal Node Const(Block block, long value, VT type = VT.I64)
        {
            Node node = Add(block, Op.Const, type);
            node.Imm = value;
            return node;
        }

        internal Node Offset(Block block, Node pointer, long offset) =>
            Add(block, Op.Add, VT.I64, pointer, Const(block, offset));

        internal Node Capture(Block block, Node source)
        {
            Node pointer = Add(block, Op.Load, VT.I64, Offset(block, source, 16));
            Node index = Add(block, Op.Load, VT.I32, Offset(block, source, 24));
            Node bytes = Add(block, Op.Mul, VT.I64, Add(block, Op.SExt, VT.I64, index), Const(block, 64));
            Node element = Add(block, Op.Add, VT.I64, pointer, bytes);
            Add(block, Op.Store, VT.None, Offset(block, element, 32), Const(block, 100, VT.I32));
            return element;
        }

        internal void MutateAndUse(Block block, Node source, Node element, int increment)
        {
            Node call = Add(block, Op.Call, VT.None, source);
            call.Aux = new CallInfo { Target = Fixture.Mutate.Address, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
            Node value = Add(block, Op.Load, VT.I32, Offset(block, element, 28));
            Add(block, Op.Store, VT.None, Offset(block, element, 24),
                Add(block, Op.Add, VT.I32, value, Const(block, increment, VT.I32)));
        }

        internal static void Edge(Block from, Block to)
        {
            from.Succs.Add(to);
            to.Preds.Add(from);
        }
    }

    private static Graph Diamond()
    {
        var graph = new Graph();
        graph.Fixture.Caller.Parameters = [
            new ParamDef { Position = 0, Name = "source", Type = graph.Fixture.Carrier.Sig },
            new ParamDef { Position = 1, Name = "choose", Type = graph.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4) }];
        Block entry = graph.Block(), first = graph.Block(), second = graph.Block(), join = graph.Block();
        Node source = graph.Param(0), choose = graph.Add(entry, Op.Trunc, VT.I32, graph.Param(1));
        Node element = graph.Capture(entry, source);
        Node condition = graph.Add(entry, Op.CmpEq, VT.I1, choose, graph.Const(entry, 0, VT.I32));
        graph.Add(entry, Op.Branch, VT.None, condition);
        Graph.Edge(entry, first); Graph.Edge(entry, second);
        graph.MutateAndUse(first, source, element, 7);
        graph.Add(first, Op.Jump, VT.None); Graph.Edge(first, join);
        graph.MutateAndUse(second, source, element, 11);
        graph.Add(second, Op.Jump, VT.None); Graph.Edge(second, join);
        graph.Add(join, Op.Return, VT.None, element);
        return graph;
    }

    private static Graph Loop()
    {
        var graph = new Graph();
        Block entry = graph.Block(), capture = graph.Block(), use = graph.Block(), exit = graph.Block();
        Node source = graph.Param(0), zero = graph.Const(entry, 0, VT.I32);
        graph.Add(entry, Op.Jump, VT.None); Graph.Edge(entry, capture);
        Node count = graph.Function.NewNode(Op.Phi, VT.I32, capture);
        capture.Phis.Add(count);
        Node element = graph.Capture(capture, source);
        graph.Add(capture, Op.Jump, VT.None); Graph.Edge(capture, use);
        graph.MutateAndUse(use, source, element, 7);
        Node next = graph.Add(use, Op.Add, VT.I32, count, graph.Const(use, 1, VT.I32));
        Node condition = graph.Add(use, Op.CmpLtS, VT.I1, next, graph.Const(use, 2, VT.I32));
        graph.Add(use, Op.Branch, VT.None, condition);
        Graph.Edge(use, capture); Graph.Edge(use, exit);
        count.In = [zero, next];
        graph.Add(exit, Op.Return, VT.None, element);
        return graph;
    }

    private static unsafe void Execute(bool loop)
    {
        Graph graph = loop ? Loop() : Diamond();
        var (_, body) = Build(graph.Fixture, graph.Function);
        AccessorFolding.Run(body, graph.Fixture.Analysis);
        Program.Check(body.Problems.Count == 0, "cross-block HIR: " + string.Join("; ", body.Problems));
        using var emitted = new Emitted(graph.Fixture, body);
        Program.Check(emitted.PointerGetterCalls == 1 && emitted.IndexGetterCalls == 1,
            "one native capture emits one getter pair despite separate consumer blocks");
        foreach (int choose in loop ? new[] { 0 } : new[] { 0, 1 })
        foreach (int index in new[] { -1, 0, 1 })
        {
            byte[] first = Enumerable.Range(0, 384).Select(i => (byte)(i * 17 + 3)).ToArray();
            byte[] second = Enumerable.Range(0, 384).Select(i => (byte)(i * 31 + 5)).ToArray();
            int original = 64 + index * 64, later = 64 + (index + 1) * 64;
            BinaryPrimitives.WriteInt32LittleEndian(first.AsSpan(original + 28), 41);
            BinaryPrimitives.WriteInt32LittleEndian(second.AsSpan(later + 28), 83);
            byte[] expectedFirst = (byte[])first.Clone(), expectedSecond = (byte[])second.Clone();
            BinaryPrimitives.WriteInt32LittleEndian(expectedFirst.AsSpan(original + 32), 100);
            BinaryPrimitives.WriteInt32LittleEndian(expectedFirst.AsSpan(original + 24), loop || choose == 0 ? 48 : 52);
            if (loop)
            {
                BinaryPrimitives.WriteInt32LittleEndian(expectedSecond.AsSpan(later + 32), 100);
                BinaryPrimitives.WriteInt32LittleEndian(expectedSecond.AsSpan(later + 24), 90);
            }
            GCHandle a = GCHandle.Alloc(first, GCHandleType.Pinned), b = GCHandle.Alloc(second, GCHandleType.Pinned);
            try
            {
                void* firstBase = (void*)(a.AddrOfPinnedObject() + 64);
                void* secondBase = (void*)(b.AddrOfPinnedObject() + 64);
                object receiver = emitted.Carrier();
                Type pointerType = emitted.PacketType.MakePointerType();
                emitted.Set(receiver, "<Pointer>k__BackingField", Pointer.Box(firstBase, pointerType));
                emitted.Set(receiver, "<Index>k__BackingField", index);
                emitted.Set(receiver, "NextPointer", Pointer.Box(secondBase, pointerType));
                object[] arguments = loop ? [receiver] : [receiver, choose];
                object result = emitted.Run.Invoke(null, arguments)!;
                ulong expectedPointer = loop
                    ? unchecked((ulong)secondBase + (ulong)(long)((index + 1) * 64))
                    : unchecked((ulong)firstBase + (ulong)(long)(index * 64));
                int captures = loop ? 2 : 1;
                Program.Check((ulong)Pointer.Unbox(result) == expectedPointer,
                    "branch/loop return retains the correct dynamic snapshot");
                Program.Check(emitted.Counter(receiver, "PointerReads") == captures &&
                    emitted.Counter(receiver, "IndexReads") == captures &&
                    emitted.Counter(receiver, "Mutations") == captures,
                    "effectful getters occur once per executed native capture, including loop reentry");
                Program.Check(first.SequenceEqual(expectedFirst) && second.SequenceEqual(expectedSecond),
                    "branch/loop writes preserve captured pointer and index after producer mutation");
                Program.RuntimeCases++;
            }
            finally { a.Free(); b.Free(); }
        }
    }

    // These state mutations test the proof's refusal boundary. Only the fixtures above
    // execute generated IL; malformed CFG/alias states below are never emitted or run.
    private sealed class State
    {
        internal readonly Fixture Fixture = new(snapshot: true, split: true);
        internal readonly HirBuilder Builder;
        internal readonly HMethod Body;
        internal readonly Node Element, Consumer;
        internal readonly Block DefinitionBlock, ConsumerBlock;
        internal readonly HBlock EmittedBlock;
        internal readonly HVar Variable;
        internal readonly HAssign Assignment;
        internal readonly IDictionary Emissions, Meanings;

        internal State()
        {
            (Builder, Body) = Build(Fixture, Fixture.Function);
            Element = Fixture.Entry.Nodes.First(n => n.Op == Op.Store).In[0].In[0];
            DefinitionBlock = Element.Block!;
            ConsumerBlock = Fixture.Function.Blocks[1];
            Consumer = ConsumerBlock.Nodes.First(n => n.Op == Op.Load);
            Emissions = Get<IDictionary>("_emittedPointerSnapshots");
            Meanings = Get<IDictionary>("_sem");
            object emission = Emissions[Element] ?? throw new InvalidOperationException("fresh capture was not recorded");
            T Property<T>(string name) => (T)emission.GetType().GetProperty(name)!.GetValue(emission)!;
            EmittedBlock = Property<HBlock>("Block");
            Variable = Property<HVar>("Variable");
            Assignment = Property<HAssign>("Assignment");
            Set("_block", ConsumerBlock);
            Set("_node", Consumer);
        }

        internal T Get<T>(string name) => (T)typeof(HirBuilder).GetField(name, Private)!.GetValue(Builder)!;
        internal void Set(string name, object? value) => typeof(HirBuilder).GetField(name, Private)!.SetValue(Builder, value);
        internal bool Has(Node? node = null) => (bool)typeof(HirBuilder).GetMethod("HasPointerElementSnapshot", Private)!
            .Invoke(Builder, [node ?? Element])!;

        internal void PrepareRecord()
        {
            Emissions.Clear();
            Set("_building", true); Set("_peeking", 0);
            Set("_node", Element); Set("_block", DefinitionBlock); Set("_cur", EmittedBlock);
        }

        internal void Record(bool looked = false) =>
            typeof(HirBuilder).GetMethod("RecordPointerSnapshotEmission", Private)!
                .Invoke(Builder, [Element, Variable, Assignment, looked]);

        internal void ReplaceMeaning(HVar variable)
        {
            object meaning = Meanings[Element]!;
            meaning.GetType().GetField("Expr")!.SetValue(meaning, new HLocal(variable) { Type = variable.Type });
        }

        internal void Bypass(bool unreachableDefinition)
        {
            var entry = new Block { Id = 2, Start = 0x9000, End = 0x9100 };
            if (!unreachableDefinition) Graph.Edge(entry, DefinitionBlock);
            Graph.Edge(entry, ConsumerBlock);
            Fixture.Function.Blocks.Insert(0, entry);
            Set("_cfg", new Cfg(Fixture.Function));
        }
    }

    private static void Guards()
    {
        var positive = new State();
        Program.Check(positive.Has(), "same SSA freshly emitted capture dominates cross-block consumer");
        Program.Check(!positive.Has(positive.Fixture.Entry.Nodes.First(n => n.Op == Op.Store).In[0]),
            "interior address is not a full element snapshot");
        void Refuse(string label, Action<State> mutate)
        {
            var state = new State();
            mutate(state);
            Program.Check(!state.Has(), label);
        }
        Refuse("second assignment to the same HVar refuses reuse", state =>
            state.EmittedBlock.Statements.Add(new HAssign(new HLocal(state.Variable) { Type = state.Variable.Type },
                new HLocal(state.Variable) { Type = state.Variable.Type })));
        Refuse("escaped local refuses reuse even without AddressTaken flag", state =>
            state.EmittedBlock.Statements.Add(new HEval(new HAddressOf(new HLocal(state.Variable)
                { Type = state.Variable.Type }))));
        Refuse("AddressTaken local refuses reuse", state => state.Variable.AddressTaken = true);
        Refuse("different HVar cannot impersonate recorded SSA", state =>
            state.ReplaceMeaning(state.Body.NewLocal(state.Variable.Type)));
        Refuse("unmaterialized native address refuses reuse", state =>
            state.Get<HashSet<Node>>("_materialize").Remove(state.Element));
        Refuse("absent original full-element proof refuses reuse", state =>
            state.Get<HashSet<Node>>("_pointerElementSnapshots").Remove(state.Element));
        Refuse("HLocal alone is not a recorded fresh assignment", state => state.Emissions.Clear());
        Refuse("deleted recorded assignment refuses reuse", state =>
            state.EmittedBlock.Statements.Remove(state.Assignment));
        Refuse("replacement assignment is not the recorded identity", state =>
        {
            int at = state.EmittedBlock.Statements.IndexOf(state.Assignment);
            state.EmittedBlock.Statements[at] = new HAssign(state.Assignment.Target, state.Assignment.Value);
        });
        Refuse("different EH scope refuses reuse despite dominance", state => state.ConsumerBlock.Scope = 0);
        Refuse("alternate entry bypasses the definition", state => state.Bypass(false));
        Refuse("unreachable definition refuses reuse", state => state.Bypass(true));
        Refuse("unreachable consumer refuses reuse", state =>
        {
            state.DefinitionBlock.Succs.Clear();
            state.ConsumerBlock.Preds.Clear();
            state.Set("_cfg", new Cfg(state.Fixture.Function));
        });
        Refuse("same-block definition after consumer remains refused", state =>
        {
            state.Set("_block", state.DefinitionBlock);
            state.Set("_node", state.DefinitionBlock.Nodes[0]);
        });
        Refuse("optional local type cannot conflict with actual declaration", state =>
        {
            object meaning = state.Meanings[state.Element]!;
            var local = (HLocal)meaning.GetType().GetField("Expr")!.GetValue(meaning)!;
            local.Type = state.Fixture.Model.Sigs.Pointer(state.Fixture.Integer);
        });
        var otherSsa = new State();
        Node other = otherSsa.Fixture.Function.NewNode(Op.Add, VT.I64, otherSsa.DefinitionBlock, otherSsa.Element.In);
        otherSsa.Get<HashSet<Node>>("_pointerElementSnapshots").Add(other);
        otherSsa.Get<HashSet<Node>>("_materialize").Add(other);
        otherSsa.Get<Dictionary<Node, int>>("_position")[other] = otherSsa.Get<Dictionary<Node, int>>("_position")[otherSsa.Element];
        otherSsa.Meanings[other] = otherSsa.Meanings[otherSsa.Element];
        Program.Check(!otherSsa.Has(other), "another SSA with the same local/expression cannot inherit the capture");

        var recordPositive = new State();
        recordPositive.PrepareRecord(); recordPositive.Record();
        Program.Check(recordPositive.Emissions.Contains(recordPositive.Element), "real fresh assignment records at its own node");
        void RefuseRecord(string label, Action<State> mutate, bool looked = false)
        {
            var state = new State();
            state.PrepareRecord(); mutate(state); state.Record(looked);
            Program.Check(!state.Emissions.Contains(state.Element), label);
        }
        RefuseRecord("looked-ahead materialization is not recorded", _ => { }, looked: true);
        RefuseRecord("non-building speculation is not recorded", state => state.Set("_building", false));
        RefuseRecord("peeking computation is not recorded", state => state.Set("_peeking", 1));
        RefuseRecord("capture recorded at another current node is refused", state => state.Set("_node", state.Consumer));
        RefuseRecord("Phi cannot be recorded as a fresh element computation", state => state.Element.Op = Op.Phi);
        RefuseRecord("alias local cannot be recorded as a fresh element computation", state =>
            state.Assignment.Value = new HLocal(state.Variable) { Type = state.Variable.Type });
        RefuseRecord("record requires materialization decision", state =>
            state.Get<HashSet<Node>>("_materialize").Remove(state.Element));
        RefuseRecord("record requires the original layout and stride proof", state =>
            state.Get<HashSet<Node>>("_pointerElementSnapshots").Remove(state.Element));
        RefuseRecord("record requires the actual emitted assignment", state =>
            state.EmittedBlock.Statements.Remove(state.Assignment));
        RefuseRecord("record rejects inconsistent pointer declaration", state =>
            state.Variable.Type = state.Fixture.Model.Sigs.Pointer(state.Fixture.Integer));
        HMethod wrongStride = new Fixture(snapshot: true, stride: 32, split: true).Build();
        Program.Check(wrongStride.Problems.Count != 0, "cross-block reuse does not waive the element-stride proof");
    }
}
