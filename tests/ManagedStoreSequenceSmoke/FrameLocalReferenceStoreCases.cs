using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class FrameLocalReferenceStoreCases
{
    private static int _checks, _positive, _negative;
    private static void Check(bool condition, string label)
    {
        if (!condition) throw new InvalidOperationException(label);
        _checks++;
    }

    internal static void Run()
    {
        Accept("typed frame-local argument source", new Fixture());
        Accept("typed frame-local null source", new Fixture(nullValue: true));
        Accept("typed frame-local retained local source", new Fixture(localValue: true));

        Reject("slot is not address-taken", f => f.Variable.AddressTaken = false);
        Reject("frame object moved", f => f.FrameOffset = -56, rebuild: true);
        Reject("positive stack offset", f => f.FrameOffset = 64, rebuild: true);
        Reject("misaligned stack offset", f => f.FrameOffset = -60, rebuild: true);
        Reject("store points at another stack base", f =>
            f.Store.In[0] = f.At(f.OtherStack, f.FrameOffset));
        Reject("marker points at adjacent slot", f => f.Call.In[0] = f.At(f.Stack, f.FrameOffset + 8));
        Reject("wrong marker argument register", f =>
            ((CallInfo)f.Call.Aux!).Slots = [new(ArgSlotKind.IntReg, 1)]);
        Reject("native stored value is not a full pointer", f => f.StoredValue.Type = VT.I32);
        Reject("native source is undefined", f => f.StoredValue.Op = Op.Undef);
        Reject("typed HIR source changed after capture", f =>
            f.Assignment.Value = new HConst(null, f.Object));
        Reject("typed target changed after capture", f =>
            f.Assignment.Target = new HArg(0) { Type = f.Object });
        Reject("local type changed after capture", f => f.Variable.Type = f.Long);
        Reject("address-taken bit removed after capture", f => f.Variable.AddressTaken = false);
        Reject("original native store removed", f => f.Block.Nodes.Remove(f.Store));
        Reject("original HIR assignment removed", f => f.Hir.Statements.Clear());
        Reject("unrecorded native read intervenes", f => f.Insert(new Node
            { Op = Op.Load, Type = VT.I64, In = [f.Address] }));
        Reject("unrecorded native store intervenes", f => f.Insert(new Node
            { Op = Op.Store, In = [f.Address, f.StoredValue] }));
        Reject("unrecorded native call intervenes", f => f.Insert(new Node
            { Op = Op.Call, Aux = new CallInfo { Target = 0x1234 } }));
        Reject("live physical barrier return projection", f => f.Projection());
        Reject("nonvoid tail cannot consume a mark", f =>
        { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        Reject("marker becomes indirect", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("marker becomes noreturn", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        Reject("marker gains an intrinsic", f => ((CallInfo)f.Call.Aux!).Intrinsic = "atomic");
        Reject("marker becomes nonvoid", f => f.Call.Type = VT.I64);
        Reject("store address annotation changes", f => f.Assignment.Address += 4);

        Console.WriteLine($"FRAME_LOCAL_REFERENCE_STORE_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative}");
    }

    private static void Accept(string label, Fixture fixture)
    {
        Node[] nodes = fixture.Block.Nodes.ToArray();
        HStmt[] statements = fixture.Hir.Statements.ToArray();
        Check(fixture.Match(), label);
        Check(nodes.SequenceEqual(fixture.Block.Nodes) &&
            statements.SequenceEqual(fixture.Hir.Statements), label + " observes without rewriting");
        _positive++;
    }

    private static void Reject(string label, Action<Fixture> change, bool rebuild = false)
    {
        var fixture = new Fixture();
        change(fixture);
        if (rebuild) fixture.Record();
        Check(!fixture.Match(), label);
        _negative++;
    }

    private sealed class Fixture
    {
        private readonly ClosedFieldStoreProofFixture _modelFixture = new();
        internal readonly TypeSig Object;
        internal readonly TypeSig Long;
        internal readonly Function Function = new() { Address = 0x1000, Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1020 };
        internal readonly HBlock Hir = new();
        internal readonly Node Stack;
        internal readonly Node OtherStack;
        internal readonly HVar Variable;
        internal readonly HLocal Target;
        internal readonly Node Address;
        internal readonly Node StoredValue;
        internal readonly Node Store;
        internal readonly Node Call;
        internal readonly HAssign Assignment;
        internal readonly HashSet<Node> Used = [];
        internal int FrameOffset = -64;
        internal bool ManagedVoid = true;
        private ManagedRetainedReferenceStoreBarrierProof.FrameLocalWitness? _proof;

        internal Fixture(bool nullValue = false, bool localValue = false)
        {
            Object = _modelFixture.Object;
            Long = _modelFixture.Long;
            Function.Blocks.Add(Block);
            Stack = new Node { Op = Op.Param, Type = VT.I64, Imm = Function.Regs.StackPointer };
            OtherStack = new Node { Op = Op.Param, Type = VT.I64, Imm = Function.Regs.StackPointer + 1 };
            Function.Params[Function.Regs.StackPointer] = Stack;

            Variable = new HVar { Index = 1, Name = "referenceLocal", Type = Object, AddressTaken = true };
            Target = new HLocal(Variable) { Type = Object };
            HExpr value = nullValue ? new HConst(null, Object) :
                localValue ? new HLocal(new HVar { Index = 2, Name = "source", Type = Object }) { Type = Object } :
                new HArg(0) { Type = Object };
            Assignment = new HAssign(Target, value) { Address = 0x1004 };
            Hir.Statements.Add(Assignment);

            Address = At(Stack, FrameOffset);
            StoredValue = nullValue
                ? new Node { Op = Op.Const, Type = VT.I64, Imm = 0 }
                : new Node { Op = Op.Param, Type = VT.I64, Imm = 1 };
            Store = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1004,
                In = [Address, StoredValue] };
            Call = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1008,
                In = [Address], Aux = new CallInfo
                { Target = 0x1F2D6F8, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.AddRange([Store, Call]);
            Record();
        }

        internal Node At(Node root, int offset) => new()
        {
            Op = Op.Add, Type = VT.I64, Block = Block,
            In = [root, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }],
        };

        internal void Record() => _proof = ManagedRetainedReferenceStoreBarrierProof.RecordFrameLocal(
            Store, Assignment, Assignment.Value, Stack, FrameOffset, Variable, Function,
            new LayoutCalculator(_modelFixture.Data.Model), _modelFixture.Data.Model.Sigs, [Block], null);

        internal void Insert(Node node)
        {
            node.Block = Block;
            Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node);
        }

        internal void Projection()
        {
            var projection = new Node { Op = Op.Proj, Type = VT.I64, Block = Block,
                In = [Call], Imm = CallResult.IntReturn2 };
            Block.Nodes.Add(projection);
            Used.Add(projection);
        }

        internal bool Match() => _proof != null &&
            ManagedRetainedReferenceStoreBarrierProof.CanElide(
                _proof, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
    }
}
