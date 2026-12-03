using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedRetainedReferenceStoreBarrierProof;
using FrameState = Rewind.Analysis.Recover.ManagedFrameSingleReferenceCopyBarrierProof.FrameState;

internal static partial class FrameReferenceCopyCases
{
    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool value, string name) { checks++; if (!value) throw new InvalidOperationException(name); }
        void Accept(string name, Action<Fixture>? setup = null)
        {
            var f = new Fixture(); setup?.Invoke(f); f.Record();
            Check(f.Witness != null, name + ": complete source witness");
            Check(f.Match(), name + ": original mark elides");
            Check(f.Hir.Statements.TakeLast(3).SequenceEqual(f.Assignments) &&
                f.Block.Nodes.Where(n => n.Op == Op.Store).SequenceEqual(f.Stores), name + ": all stores retained");
            positive++;
        }
        void Before(string name, Action<Fixture> change)
        {
            var f = new Fixture(); change(f); f.Record();
            Check(f.Witness == null || !f.Match(), name); negative++;
        }
        void After(string name, Action<Fixture> change)
        {
            var f = new Fixture(); Check(f.Witness != null, name + ": initial witness");
            change(f); Check(!f.Match(), name); negative++;
        }
        Accept("complete two-reference frame copy with ordinary numeric tail");
        Accept("explicit typed numeric tail", f => f.Types[-96] = f.Long);
        Accept("existing full eight-byte raw numeric tail", f => f.RawCells[-96] = 8);
        Accept("unused tail mark in void method", f => f.Mark.Op = Op.TailCall);
        Accept("independently split destination cells", f => f.MoveTargets(-512, -768, -1024));

        Before("split second reference overlaps source", f => f.MoveTargets(-512, -56, -1024));
        Before("split tail overlaps source", f => f.MoveTargets(-512, -768, -48));
        Before("split tail overlaps first destination", f => f.MoveTargets(-512, -768, -512));
        Before("missing first store", f => f.Block.Nodes.Remove(f.Stores[0]));
        Before("missing scalar store", f => f.Block.Nodes.Remove(f.Stores[2]));
        Before("source word truncated", f => f.Loads[2].Type = VT.I32);
        Before("second source load has wrong width", f => f.Loads[1].Type = VT.I32);
        Before("second reference store has wrong source", f => f.Stores[1].In[1] = f.Loads[0]);
        Before("tail store has wrong source", f => f.Stores[2].In[1] = f.Loads[1]);
        Before("second source word overlaps first", f => f.Loads[1].In[0] = f.Loads[0].In[0]);
        Before("second destination overlaps first", f => f.Stores[1].In[0] = f.Stores[0].In[0]);
        Before("tail targets next frame cell", f => f.Stores[2].In[0] = f.At(-88));
        Before("copy load split into separate native instruction", f => f.Loads[1].Addr += 4);
        Before("copy store split into separate native instruction", f => f.Stores[1].Addr += 4);
        Before("native loads reorder", f => (f.Block.Nodes[0], f.Block.Nodes[1]) = (f.Block.Nodes[1], f.Block.Nodes[0]));
        Before("native stores reorder", f => (f.Block.Nodes[3], f.Block.Nodes[4]) = (f.Block.Nodes[4], f.Block.Nodes[3]));
        Before("unknown effect while gathering source", f => f.BeforeStore(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7777 } }));
        Before("extra read between loads and writes", f => f.BeforeStore(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(-8)] }));
        Before("materialized result belongs to another source", f => f.Fields[1].Object = new HLocal(new HVar { Type = f.Data.TaskType, AddressTaken = true }) { Type = f.Data.TaskType });
        Before("materialized result originated at an earlier load", f => f.Snapshots[0].Definition.Address -= 4);
        Before("materialized token originated at an earlier load", f => f.Snapshots[1].Definition.Address -= 4);
        Before("scalar tail is zero substitute", f => f.Assignments[2].Value = new HConst(0L, f.Long));
        Before("tail truncates to byte", f => f.TailBits.Kind = HConvKind.U1);
        Before("tail sign extends", f => f.TailValue.Kind = HConvKind.I8);
        Before("wrong source root declaration", f => f.Source.Variable.Type = f.Data.AwaiterType);
        Before("open generic source", f => f.Source.Type = f.Data.Task.Sig);
        Before("source root is not an owned frame", f => f.Types.Remove(-64));
        Before("first GC slot has no independent owner", f => f.Types.Remove(-112));
        Before("second GC slot has no independent owner", f => f.Types.Remove(-104));
        Before("numeric tail claimed by reference hint", f => f.Types[-96] = f.Object);
        Before("source interval raw alias", f => f.RawCells[-48] = 8);
        Before("reference interval raw alias", f => f.RawCells[-104] = 8);
        Before("numeric tail partial-width raw cell", f => f.RawCells[-96] = 4);
        Before("numeric tail overlaps wider raw cell", f => f.RawCells[-100] = 8);
        Before("typed numeric tail also has raw owner", f => { f.Types[-96] = f.Long; f.RawCells[-96] = 8; });
        Before("unresolved source frame conflict", f => f.Conflicts.Add(-56));
        Before("unresolved destination scalar conflict", f => f.ScalarConflicts.Add(-96));
        Before("duplicate variable at wrong type key", f => f.Variables[(-96, f.Object.Key)] = f.Targets[2].Variable);
        Before("same variable reused after source range", f => f.Variables[(-8, f.Long.Key)] = f.Targets[2].Variable);
        Before("generic source argument mutated before capture", f => ((GenericInstSig)f.Data.TaskType).Arguments[0] = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.String));
        Before("foreign raw generic field owner before capture", f =>
            f.Data.Task.Fields[1].Type = f.Data.Model.Sigs.GenericParam(new GenericParam { Index = 99, Position = 0, OwnerType = f.Data.Awaiter }));
        Before("tail unsigned metadata behind old layout", f => f.Data.Task.Fields[2].Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.U2));
        Before("noncanonical short metadata behind old layout", f => f.Data.Task.Fields[2].Type = new SigFactory().Primitive(Il2CppTypeEnum.I2));
        Before("cached source layout size changed", f => f.Layouts.Of(f.Data.TaskType).Size = 32);
        Before("source snapshot has its address taken", f => f.Snapshots[0].Local.Variable.AddressTaken = true);

        After("native source replaced after capture", f => f.Stores[0].In[1] = f.Loads[1]);
        After("native source address changed", f => f.Loads[0].In[0] = f.At(-72));
        After("source field metadata changed", f => f.Data.Task.Fields[0].Attrs |= 0x10);
        After("generic source argument changed", f => ((GenericInstSig)f.Data.TaskType).Arguments[0] = f.Long);
        After("raw generic owner changed", f => ((GenericParamSig)f.Data.Task.Fields[1].Type).Parameter.OwnerType = f.Data.Awaiter);
        After("source layout policy changed", f => f.Layouts.ReuseBaseTailPadding = !f.Layouts.ReuseBaseTailPadding);
        After("source variable changed type", f => f.Source.Variable.Type = f.Long);
        After("source snapshot reassigned", f => f.Snapshots[0].Definition.Value = new HConst(null, f.Object));
        After("source snapshot moved after first destination", f => { f.Hir.Statements.Remove(f.Snapshots[0].Definition); f.Hir.Statements.Insert(3, f.Snapshots[0].Definition); });
        After("HIR scalar assignment moved", f => f.Hir.Statements.Insert(f.Hir.Statements.Count - 1, new HEval(new HConst(1, f.Int))));
        After("different HIR scope", f => f.Hir.Scope = 0);
        After("source callback invalidated", f => f.Bound = false);
        After("new overlapping frame variable", f => f.Variables[(-104, f.Long.Key)] = new HVar { Type = f.Long, AddressTaken = true });
        After("new conflicting frame owner", f => f.Types[-96] = f.Object);
        After("late partial raw cell", f => f.RawCells[-96] = 2);
        After("marker targets second reference", f => f.Mark.In[0] = f.Stores[1].In[0]);
        After("marker targets numeric tail", f => f.Mark.In[0] = f.Stores[2].In[0]);
        After("marker unknown extra argument", f => { f.Mark.In = [f.Mark.In[0], f.Loads[0]]; ((CallInfo)f.Mark.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 1)); });
        After("marker wrong argument slot", f => ((CallInfo)f.Mark.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        After("marker directly returns a native value", f => f.Mark.Type = VT.I64);
        After("marker indirect call", f => ((CallInfo)f.Mark.Aux!).Indirect = true);
        After("marker no-return call", f => ((CallInfo)f.Mark.Aux!).NoReturn = true);
        After("marker result used in other block", f => f.LiveReturn(CallResult.IntReturn));
        After("marker x1 used in other block", f => f.LiveReturn(CallResult.IntReturn2));
        After("nonvoid tail marker", f => { f.Mark.Op = Op.TailCall; f.ManagedVoid = false; });
        After("new call before marker", f => f.BeforeMark(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x8888 } }));
        After("new read before marker", f => f.BeforeMark(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(-112)] }));


        var partsFixture = new Fixture();
        var snapshot = partsFixture.Snapshots[1];
        var parts = new SParts([new Part(0, 2, snapshot.Local)], 8);
        HAssign[] definitions = [snapshot.Definition];
        Proof.FrameCopySnapshot? CaptureParts() => Proof.CaptureFrameCopyPartsSnapshot(parts, snapshot.Local,
            partsFixture.Loads[2], definitions, partsFixture.Data.Model.Sigs);
        var originalPart = parts.Parts[0];
        var sourceSnapshot = CaptureParts();
        Check(sourceSnapshot != null && ReferenceEquals(sourceSnapshot.Field, snapshot.Field) &&
            ReferenceEquals(sourceSnapshot.Definition, snapshot.Definition), "original-PC Parts short snapshot without fieldTemps");
        positive++;
        void PartsReject(string name, Action change, Action restore)
        {
            change();
            try { Check(CaptureParts() == null, name); negative++; }
            finally { restore(); }
        }
        PartsReject("Parts whole width changed", () => parts.Size = 16, () => parts.Size = 8);
        PartsReject("Parts short width changed", () => parts.Parts[0] = originalPart with { Size = 4 }, () => parts.Parts[0] = originalPart);
        PartsReject("Parts lane shifted", () => parts.Parts[0] = originalPart with { Offset = 2 }, () => parts.Parts[0] = originalPart);
        PartsReject("Parts expression identity changed", () => parts.Parts[0] = originalPart with {
            Value = new HLocal(snapshot.Local.Variable) { Type = snapshot.Local.Type } }, () => parts.Parts[0] = originalPart);
        PartsReject("Parts has another lane", () => parts.Parts.Add(originalPart with { Offset = 4 }), () => parts.Parts.RemoveAt(1));
        PartsReject("Parts came from a narrow load", () => partsFixture.Loads[2].Type = VT.I32, () => partsFixture.Loads[2].Type = VT.I64);
        PartsReject("Parts came from another native PC", () => partsFixture.Loads[2].Addr += 4, () => partsFixture.Loads[2].Addr -= 4);
        PartsReject("Parts definition is a fabricated constant", () => snapshot.Definition.Value = new HConst((short)7, partsFixture.Short),
            () => snapshot.Definition.Value = snapshot.Field);
        PartsReject("Parts definition has another annotation", () => snapshot.Field.Type = partsFixture.UShort,
            () => snapshot.Field.Type = partsFixture.Short);
        PartsReject("Parts definition is not unique", () => definitions = [snapshot.Definition, snapshot.Definition],
            () => definitions = [snapshot.Definition]);
        PartsReject("Parts snapshot address is exposed", () => snapshot.Local.Variable.AddressTaken = true,
            () => snapshot.Local.Variable.AddressTaken = false);
        PartsReject("Parts load carries unknown native auxiliary state", () => partsFixture.Loads[2].Aux = new object(),
            () => partsFixture.Loads[2].Aux = null);
        PartsReject("Parts raw field is no longer canonical short", () => snapshot.Field.Field.Type = partsFixture.UShort,
            () => snapshot.Field.Field.Type = partsFixture.Short);

        (int graphs, int runtime) = RunGraphs(Check);
        Console.WriteLine($"FRAME_REFERENCE_COPY_SMOKE_PASS positive={positive} negative={negative} hir_graphs={graphs} generated_il_runtime_cases={runtime} checks={checks}");
    }

    private sealed class Fixture
    {
        internal readonly ClosedAggregateCopyMetadata Data = new(true);
        internal readonly LayoutCalculator Layouts;
        internal readonly TypeSig Object, Int, Short, Long, UShort, ULong;
        internal readonly Function Function = new() { Address = 0x1000, Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0 }, Other = new() { Id = 1 };
        internal readonly HBlock Hir = new();
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
        internal readonly HLocal Source;
        internal readonly HLocal[] Targets;
        internal readonly HField[] Fields;
        internal readonly HAssign[] Assignments;
        internal readonly Proof.FrameCopySnapshot[] Snapshots;
        internal readonly HConv TailValue, TailBits;
        internal readonly Node[] Loads, Stores;
        internal readonly Node Mark;
        internal readonly Dictionary<int, TypeSig> Types = [];
        internal readonly Dictionary<(int Offset, string TypeKey), HVar> Variables = [];
        internal readonly Dictionary<int, int> RawCells = [];
        internal readonly HashSet<int> Conflicts = [], ScalarConflicts = [];
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true, ManagedVoid = true;
        internal int FirstOffset = -112, SecondOffset = -104, TailOffset = -96;
        internal Proof.FrameCopyWitness? Witness;
        internal Fixture()
        {
            var sigs = Data.Model.Sigs; Layouts = new(Data.Model);
            Object = sigs.Primitive(Il2CppTypeEnum.Object); Int = sigs.Primitive(Il2CppTypeEnum.I4);
            Short = sigs.Primitive(Il2CppTypeEnum.I2); UShort = sigs.Primitive(Il2CppTypeEnum.U2);
            Long = sigs.Primitive(Il2CppTypeEnum.I8); ULong = sigs.Primitive(Il2CppTypeEnum.U8);
            Function.Blocks.AddRange([Block, Other]); Function.Params[31] = Stack;
            HLocal Local(int index, TypeSig type, bool address) => new(new HVar { Index = index, Type = type, AddressTaken = address }) { Type = type };
            Source = Local(0, Data.TaskType, true);
            Targets = [Local(1, Object, true), Local(2, Object, true), Local(3, Long, true)];
            Fields = Data.Task.Fields.Select((f, i) => new HField { Field = f, Object = Source,
                DeclaringType = Data.TaskType, Type = i == 2 ? Short : Object }).ToArray();
            var result = Local(4, Object, false); var token = Local(5, Short, false);
            Snapshots = [new(result, Fields[1], new HAssign(result, Fields[1]) { Address = 0x1000 }),
                new(token, Fields[2], new HAssign(token, Fields[2]) { Address = 0x1004 })];
            TailBits = new HConv(HConvKind.U2, token) { Type = UShort };
            TailValue = new HConv(HConvKind.U8, TailBits) { Type = ULong };
            Assignments = [new HAssign(Targets[0], Fields[0]) { Address = 0x1008 },
                new HAssign(Targets[1], result) { Address = 0x1008 },
                new HAssign(Targets[2], TailValue) { Address = 0x100C }];
            Hir.Statements.AddRange([Snapshots[0].Definition, Snapshots[1].Definition, .. Assignments]);
            Types[-64] = Data.TaskType; Types[-112] = Object; Types[-104] = Object;
            Variables[(-64, Data.TaskType.Key)] = Source.Variable;
            for (int i = 0; i < 3; i++) Variables[(-112 + i * 8, Targets[i].Variable.Type.Key)] = Targets[i].Variable;
            Loads = Enumerable.Range(0, 3).Select(i => new Node { Op = Op.Load, Type = VT.I64, Block = Block,
                Addr = i == 2 ? 0x1004UL : 0x1000UL, In = [At(-64 + i * 8)] }).ToArray();
            Stores = Enumerable.Range(0, 3).Select(i => new Node { Op = Op.Store, Type = VT.None, Block = Block,
                Addr = i == 2 ? 0x100CUL : 0x1008UL, In = [At(-112 + i * 8), Loads[i]] }).ToArray();
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1014,
                In = [Stores[0].In[0]], Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.AddRange([.. Loads, .. Stores, Mark]); Record();
        }
        internal Node At(int offset) => new() { Op = Op.Add, Type = VT.I64, Block = Block,
            In = [Stack, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
        internal void Record()
        {
            var first = Proof.RecordFrameLocal(Stores[0], Assignments[0], Assignments[0].Value,
                Stack, FirstOffset, Targets[0].Variable, Function, Layouts, Data.Model.Sigs, Function.Blocks, null);
            var second = Proof.RecordFrameLocal(Stores[1], Assignments[1], Assignments[1].Value,
                Stack, SecondOffset, Targets[1].Variable, Function, Layouts, Data.Model.Sigs, Function.Blocks, null);
            Witness = first == null || second == null ? null : Proof.RecordFrameCopy(first, second, Stores[2], Assignments[2],
                Source, -64, Fields, Snapshots, Hir, new FrameState(Types, Variables, RawCells, Conflicts, ScalarConflicts),
                Data.Model, () => Bound);
        }
        internal void MoveTargets(int first, int second, int tail)
        {
            int[] old = [FirstOffset, SecondOffset, TailOffset];
            for (int i = 0; i < 3; i++) { Types.Remove(old[i]); Variables.Remove((old[i], Targets[i].Variable.Type.Key)); }
            FirstOffset = first; SecondOffset = second; TailOffset = tail;
            int[] offsets = [first, second, tail];
            Types[first] = Object; Types[second] = Object;
            for (int i = 0; i < 3; i++)
            {
                Variables[(offsets[i], Targets[i].Variable.Type.Key)] = Targets[i].Variable;
                Stores[i].In[0] = At(offsets[i]);
            }
            Mark.In[0] = Stores[0].In[0];
        }
        internal bool Match() => Witness != null && Proof.CanElide(Witness, Mark, Mark.In[0], Hir, ManagedVoid, Used.Contains);
        internal void BeforeStore(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Stores[0]), node); }
        internal void BeforeMark(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Mark), node); }
        internal void LiveReturn(int lane)
        {
            var projection = new Node { Op = Op.Proj, Type = VT.I64, Block = Other, Imm = lane, In = [Mark] };
            Other.Nodes.Add(projection); Used.Add(projection);
        }
    }
}
