using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using Proof = Rewind.Analysis.Recover.ManagedRegisterAggregateCopyBarrierProof;

internal static class RegisterAggregateCopyCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, graphs = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); }
        void Accept(Fixture f, string label)
        {
            HStmt[] hir = f.Hir.Statements.ToArray(); Node[] native = f.Block.Nodes.ToArray();
            var p = f.Record();
            Check(p != null && f.Match(p), label);
            Check(hir.SequenceEqual(f.Hir.Statements) && native.SequenceEqual(f.Block.Nodes), label + " preserves all original operations");
            positive++;
        }
        void Reject(string label, Action<Fixture> mutate)
        {
            var f = new Fixture(); var p = f.Record();
            Check(p != null, "valid setup for " + label); mutate(f);
            Check(!f.Match(p!), label); negative++;
        }
        Accept(new Fixture(), "closed generic bool result keeps ref/bool/token stores");
        Accept(new Fixture(reverse: true), "native high-before-low store order is retained exactly");
        Accept(new Fixture(whole: true), "already retained whole copy keeps its original snapshot");
        var tail = new Fixture(); tail.Mark.Op = Op.TailCall;
        Accept(tail, "void tail mark after the same complete copy");

        Reject("wrong scalar mark", f => f.Mark.In[0] = f.At(Fixture.Frame + 8));
        Reject("different frame parameter", f => f.Function.Params[31] = new Node { Op = Op.Param, Type = VT.I64, Imm = 31 });
        Reject("unknown current frame ownership", f => f.Bound = false);
        Reject("missing first native store", f => f.Block.Nodes.Remove(f.Stores[0]));
        Reject("missing second native store", f => f.Block.Nodes.Remove(f.Stores[1]));
        Reject("overlapping native lanes", f => f.Stores[1].In[0] = f.Stores[0].In[0]);
        Reject("reversed lane contents", f => f.Stores[1].In[1] = f.Projections[0]);
        Reject("narrow native projection", f => f.Projections[1].Type = VT.I32);
        Reject("native projection changed", f => f.Projections[0].Imm = CallResult.IntReturn2);
        Reject("different native producer", f => f.Projections[1].In[0] = new Node { Op = Op.Call, Type = VT.None });
        Reject("dead source call", f => f.Producer.Dead = true);
        Reject("indirect source call", f => ((CallInfo)f.Producer.Aux!).Indirect = true);
        Reject("changed native call target", f => ((CallInfo)f.Producer.Aux!).Target += 4);
        Reject("changed native call slot", f => ((CallInfo)f.Producer.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("unknown source ABI", f => f.Abi.Known = false);
        Reject("wrong source return convention", f => f.Abi.Return = ReturnKind.Integer);
        Reject("wrong source return extent", f => f.Abi.ReturnSize = 8);
        Reject("fully shared source ABI", f => f.Abi.UsesFullySharedReturnBuffer = true);
        Reject("missing HIR reference write", f => f.Hir.Statements.Remove(f.Writes[0]));
        Reject("missing HIR scalar write", f => f.Hir.Statements.Remove(f.Writes[^1]));
        Reject("changed source snapshot assignment", f => f.Captured.Value = new HTypeExpr(HTypeOp.Default, f.Data.TaskType, null) { Type = f.Data.TaskType });
        Reject("invented null source", f => f.Writes[0].Value = new HConst(null, f.Writes[0].Value.Type));
        Reject("truncated token", f => f.Writes[^1].Value = new HConv(HConvKind.U1, f.Writes[^1].Value) { Type = f.Writes[^1].Value.Type });
        Reject("different source local", f => ((HField)f.Writes[0].Value).Object = new HLocal(f.Owner.Variable) { Type = f.Data.TaskType });
        Reject("source local declaration mismatch", f => f.Snapshot.Type = f.Data.AwaiterType);
        Reject("target frame declaration mismatch", f => f.Owner.Variable.Type = f.Data.TaskType);
        Reject("target frame addressability lost", f => f.Owner.Variable.AddressTaken = false);
        Reject("changed selected field annotation", f => ((HField)f.Writes[0].Target).Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("changed nested owner annotation", f => ((HField)f.Writes[0].Target).DeclaringType = f.Data.AwaiterType);
        Reject("metadata reference offset changed", f => f.Data.Task.Fields[0].Offset += 8);
        Reject("metadata sibling membership changed", f => f.Data.Task.Fields = f.Data.Task.Fields[..^1]);
        Reject("metadata packing changed", f => f.Data.Task.PackingSize = 1);
        Reject("metadata size changed", f => f.Data.Task.Sizes = new RawTypeSizes(48, 32, 0, 0));
        Reject("generic argument changed", f => ((GenericInstSig)f.Data.TaskType).Arguments[0] = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I4));
        Reject("raw generic argument changed to foreign same-position VAR", f =>
            ((GenericInstSig)f.Data.Awaiter.Fields[0].Type).Arguments[0] =
                f.Data.Model.Sigs.GenericParam(f.Data.Task.GenericParameters[0]));
        Reject("raw generic parameter owner changed in place", f =>
            f.Data.Awaiter.GenericParameters[0].OwnerType = f.Data.Task);
        Reject("intervening alias store", f => f.InsertBeforeHigh(new Node { Op = Op.Store, Type = VT.None, In = [f.At(Fixture.Frame), f.Constant(0)] }));
        Reject("intervening native load", f => f.InsertBeforeHigh(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(Fixture.Frame)] }));
        Reject("intervening unknown call", f => f.InsertBeforeHigh(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x9990 } }));
        Reject("intervening HIR operation", f => f.Hir.Statements.Insert(2, new HEval(new HOpaque("effect"))));
        Reject("source local overwritten in another block", f => f.OtherHir.Statements.Add(new HAssign(
            new HLocal(f.Snapshot) { Type = f.Data.TaskType }, new HTypeExpr(HTypeOp.Default, f.Data.TaskType, null) { Type = f.Data.TaskType })));
        Reject("source local address escaped", f => f.OtherHir.Statements.Add(new HEval(new HAddressOf(
            new HLocal(f.Snapshot) { Type = f.Data.TaskType }))));
        Reject("cached delegate hidden receiver cannot hide a source address", f => f.OtherHir.Statements.Add(new HEval(
            new HCachedDelegate(new HField { Object = new HAddressOf(new HLocal(f.Snapshot) { Type = f.Data.TaskType }),
                Field = f.Data.Task.Fields[0], Type = f.Data.Task.Fields[0].Type }, new HNewObject()))));
        Reject("nonvoid tail mark", f => { f.Mark.Op = Op.TailCall; f.ManagedVoid = false; });
        Reject("live physical marker return in another block", f => f.AddLiveProjection(f.Mark, 7));
        Reject("unexpected physical source return lane", f => f.AddLiveProjection(f.Producer, 7));
        var foreign = new Fixture();
        ((GenericInstSig)foreign.Data.Awaiter.Fields[0].Type).Arguments[0] =
            foreign.Data.Model.Sigs.GenericParam(foreign.Data.Task.GenericParameters[0]);
        Check(foreign.Record() == null, "foreign same-position raw VAR is rejected even before capture"); negative++;
        var extra = new Fixture(extraReference: true);
        Check(extra.Record() == null, "a second managed reference leaf remains unsupported even in a complete 16-byte copy"); negative++;

        foreach ((bool proved, bool scalarMark, bool conflict) in new[]
            { (true, false, false), (false, false, false), (true, true, false), (true, false, true) })
        {
            var f = new GraphFixture(proved, scalarMark, conflict);
            HMethod body = f.Build(); graphs++;
            bool cleanMark = !body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
            Check(cleanMark == (proved && !scalarMark && !conflict),
                $"generic register pair entry proved={proved} scalar={scalarMark} conflict={conflict}: " + string.Join("; ", body.Problems));
            int producers = 0;
            foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
                FinallyFolding.Visit(statement, e => { if (e is HCall c && ReferenceEquals(c.Method, f.ProducerMethod)) producers++; });
            Check(producers == 1, "original producer call remains exactly once");
        }
        Console.WriteLine($"MANAGED_REGISTER_AGGREGATE_COPY_SMOKE_PASS positive={positive} negative={negative} hir_graphs={graphs}");
    }

    private sealed class Fixture
    {
        internal const int Frame = -80;
        internal readonly ClosedAggregateCopyMetadata Data;
        internal readonly LayoutCalculator Layouts;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new(), Other = new() { Id = 1 };
        internal readonly HBlock Hir = new(), OtherHir = new() { Id = 1 };
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
        internal readonly Node Producer, Mark;
        internal readonly Node[] Projections, Stores;
        internal readonly HVar Snapshot;
        internal readonly HLocal Owner;
        internal readonly HField Container;
        internal readonly HCall Invocation;
        internal readonly HAssign Captured;
        internal HAssign[] Writes;
        internal readonly MethodAbi Abi;
        internal readonly HashSet<Node> Used = [];
        private readonly bool _reverse, _whole;
        internal bool Bound = true, ManagedVoid = true;

        internal Fixture(bool reverse = false, bool whole = false, bool extraReference = false)
        {
            Data = new(extraReference); _reverse = reverse; _whole = whole;
            if (extraReference) Data.Task.Fields = Data.Task.Fields[..2];
            Layouts = new(Data.Model);
            var producerMethod = new MethodDef { Index = 0, Name = "Produce", DeclaringType = Data.State,
                ReturnType = Data.TaskType, Flags = MethodDef.Static | 6, Address = 0x2000 };
            Data.State.Methods = [producerMethod]; Data.Model.Methods = [producerMethod];
            Abi = new Aapcs64Abi(Data.Model, Layouts).For(producerMethod, [], []);
            Function.Params[31] = Stack; Function.Blocks.AddRange([Block, Other]);
            Producer = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1000,
                In = [Constant(0)], Aux = new CallInfo { Target = producerMethod.Address, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Projections = [new Node { Op = Op.Proj, Type = VT.I64, Block = Block, In = [Producer], Imm = CallResult.IntReturn },
                new Node { Op = Op.Proj, Type = VT.I64, Block = Block, In = [Producer], Imm = CallResult.IntReturn2 }];
            Snapshot = new HVar { Index = 0, Type = Data.TaskType, AddressTaken = true, Name = "snapshot" };
            Owner = new HLocal(new HVar { Index = 1, Type = Data.AwaiterType, AddressTaken = true, Name = "owner" }) { Type = Data.AwaiterType };
            Container = Data.Field(Owner, Data.Awaiter.Fields[0]);
            Invocation = new HCall { Method = producerMethod, Type = Data.TaskType };
            Captured = new HAssign(new HLocal(Snapshot) { Type = Data.TaskType }, Invocation) { Address = Producer.Addr };
            Stores = Enumerable.Range(0, 2).Select(i => new Node { Op = Op.Store, Type = VT.None, Block = Block,
                Addr = 0x1020, In = [At(Frame + i * 8), Projections[i]] }).ToArray();
            HExpr held = new HLocal(Snapshot) { Type = Data.TaskType };
            Writes = whole ? [new HAssign(Container, held) { Address = 0x1020 }] :
                Data.Task.Fields.Select(f => new HAssign(Data.Field(Container, f), Data.Field(held, f)) { Address = 0x1020 }).ToArray();
            Hir.Statements.Add(Captured);
            if (reverse && !whole) Hir.Statements.AddRange(Writes.Skip(1).Concat(Writes.Take(1)));
            else Hir.Statements.AddRange(Writes);
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1028, In = [At(Frame)],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.AddRange([Producer, .. Projections, .. (reverse ? Stores.Reverse() : Stores), Mark]);
        }
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(int offset) => new() { Op = Op.Add, Type = VT.I64, Block = Block, In = [Stack, Constant(offset)] };
        internal void InsertBeforeHigh(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Stores[1]), node); }
        internal void AddLiveProjection(Node call, int lane)
        {
            var projection = new Node { Op = Op.Proj, Type = VT.I64, Block = Other, In = [call], Imm = lane };
            Other.Nodes.Add(projection); Used.Add(projection);
        }
        internal Proof.Witness? Record()
        {
            Proof.Lane? low = Proof.Capture(Stores[0], _whole ? [] : Writes.Take(1).Cast<HStmt>().ToArray());
            Proof.Lane? high = Proof.Capture(Stores[1], _whole ? Writes.Cast<HStmt>().ToArray() : Writes.Skip(1).Cast<HStmt>().ToArray());
            if (low == null || high == null) return null;
            return Proof.Record(_reverse ? [high, low] : [low, high], Captured, Invocation, Snapshot,
                Owner, Container, Stack, Frame, Hir, [Hir, OtherHir], Function, Abi, Layouts, Data.Model.Sigs, () => Bound);
        }
        internal bool Match(Proof.Witness p) => Proof.CanElide(p, Mark, Mark.In[0], Hir, ManagedVoid, Used.Contains);
    }

    private sealed class GraphFixture
    {
        internal readonly ClosedAggregateCopyMetadata Data = new(false);
        internal readonly MethodDef ProducerMethod, Caller;
        private readonly ProgramAnalysis _analysis;
        private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        private readonly Dictionary<int, TypeSig> _frames = [];
        internal GraphFixture(bool proved, bool scalarMark, bool conflict)
        {
            ProducerMethod = new MethodDef { Index = 0, Name = "Produce", DeclaringType = Data.State,
                ReturnType = Data.TaskType, Flags = MethodDef.Static | 6, Address = 0x2000 };
            Caller = new MethodDef { Index = 1, Name = "RoundTrip", DeclaringType = Data.State,
                ReturnType = Data.TaskType, Flags = MethodDef.Static | 6 };
            Data.State.Methods = [ProducerMethod, Caller]; Data.Model.Methods = [ProducerMethod, Caller];
            Data.Model.MethodsByAddress.Add(0x2000, [ProducerMethod]);
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new Rewind.Analysis.Arm64.A64CallClobbers(0x1F00, 0, false) });
            _analysis = new(Data.Model, helpers);
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1100 }; _function.Blocks.Add(block);
            Node stack = _function.NewNode(Op.Param, VT.I64, null); stack.Imm = 31; _function.Params[31] = stack;
            Node Add(Op op, VT type, params Node[] inputs)
            {
                Node node = _function.NewNode(op, type, block, inputs);
                node.Addr = 0x1000 + (ulong)block.Nodes.Count * 4; block.Nodes.Add(node); return node;
            }
            Node Constant(long value) { Node node = _function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node; }
            Node At(int offset) => Add(Op.Add, VT.I64, stack, Constant(offset));
            Node call = Add(Op.Call, VT.None, Constant(0));
            call.Aux = new CallInfo { Target = ProducerMethod.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node low = Add(Op.Proj, VT.I64, call); low.Imm = CallResult.IntReturn;
            Node high = Add(Op.Proj, VT.I64, call); high.Imm = CallResult.IntReturn2;
            Node first = At(-80), second = At(-72);
            Add(Op.Store, VT.None, first, low); Add(Op.Store, VT.None, second, high);
            Node mark = Add(Op.Call, VT.None, scalarMark ? second : first);
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node readLow = Add(Op.Load, VT.I64, first), readHigh = Add(Op.Load, VT.I64, second);
            Add(Op.Return, VT.None, readLow, readHigh);
            _frames[-80] = Data.AwaiterType;
            if (conflict) _frames[-72] = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        }
        internal HMethod Build() => new HirBuilder(_analysis, new LiftedMethod { Method = Caller,
            Abi = _analysis.Abi.For(Caller, [], []), Function = _function, Normalization = new NormalizeResult() },
            knownFrameTypes: _frames).Build();
    }
}
