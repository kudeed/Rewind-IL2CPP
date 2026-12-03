using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class StackMemsetProofCases
{
    private const ulong MemsetTarget = 0x4900000;
    private const ulong BarrierTarget = 0x1F2D6F8;
    private static int _checks, _positive, _negative;

    private static void Check(bool ok, string label, bool positive = false)
    {
        if (!ok) throw new InvalidOperationException(label);
        _checks++;
        if (positive) _positive++; else _negative++;
    }

    internal static void Run()
    {
        var good = new Fixture();
        ManagedStackFillBarrierProof.Witness proof = good.Record() ??
            throw new InvalidOperationException("exact typed memset witness was not recorded");
        Check(ManagedStackFillBarrierProof.CanConsumeNative(proof, good.Barrier, good.MarkAddress,
            managedVoid: true, used: _ => false), "complete typed memset + exact reference mark", true);
        Check(ManagedStackFillBarrierProof.CanElide(proof, good.Barrier, good.MarkAddress,
            good.Hir, managedVoid: true, used: _ => false), "retained default assignment consumes exact mark", true);
        Check(good.Block.Nodes.Contains(good.Memset) && good.Block.Nodes.Contains(good.Barrier) &&
            good.Hir.Statements.Count == 1 && ReferenceEquals(good.Hir.Statements[0], good.Assignment),
            "proof retains native memset, barrier and whole-value default assignment", true);

        Reject("partial typed extent", new Fixture(fillSize: 24));
        Reject("nonzero fill byte", new Fixture(fillValue: 1));
        Reject("unregistered/memcpy helper", new Fixture(helperKind: HelperKind.Memcpy));
        Reject("non-address-taken stack local", new Fixture(addressTaken: false));
        Reject("layout with no managed references", new Fixture(noReferences: true));
        Reject("explicit/overlapping layout", new Fixture(explicitLayout: true));
        Reject("32-bit pointer model", new Fixture(pointerSize: 4));
        Reject("misaligned/non-reference mark slot", new Fixture(markDelta: 4), consume: true);
        Reject("mark uses a different stack base", new Fixture(differentMarkBase: true), consume: true);
        Reject("intervening native write", new Fixture(interveningEffect: true), consume: true);
        Reject("live barrier return projection", new Fixture(liveProjection: true), consume: true);
        Reject("wrong barrier ABI register", new Fixture(wrongBarrierSlot: true), consume: true);
        Reject("tail memset is not an initialization witness", new Fixture(tailMemset: true));
        Reject("native helper marked no-return", new Fixture(memsetNoReturn: true));
        Reject("assignment removed before mark", new Fixture(), consume: true, removeAssignment: true);

        Console.WriteLine($"STACK_MEMSET_PROOF_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative}");
    }

    private static void Reject(string label, Fixture fixture, bool consume = false, bool removeAssignment = false)
    {
        ManagedStackFillBarrierProof.Witness? proof = fixture.Record();
        if (!consume)
            Check(proof == null, label);
        else
        {
            if (proof == null) throw new InvalidOperationException(label + ": valid fill setup was rejected");
            if (removeAssignment) fixture.Hir.Statements.Clear();
            Check(!ManagedStackFillBarrierProof.CanElide(proof, fixture.Barrier, fixture.MarkAddress,
                fixture.Hir, managedVoid: true, used: n => fixture.Used.Contains(n)), label);
        }
    }

    private sealed class Fixture
    {
        private readonly AggregateFixture _model = new();
        private readonly Helpers _helpers = new();
        private readonly int _pointerSize;
        private readonly bool _differentMarkBase;
        private readonly int _markDelta;
        private readonly bool _interveningEffect;
        private readonly bool _liveProjection;
        private readonly bool _wrongBarrierSlot;
        private readonly bool _tailMemset;
        private readonly bool _memsetNoReturn;

        internal readonly Il2CppModel Model;
        internal readonly TypeDef State;
        internal readonly Function Function = new() { Address = 0x1000, Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        internal readonly HBlock Hir = new();
        internal readonly HVar Variable;
        internal readonly HAssign Assignment;
        internal readonly Node Stack;
        internal readonly Node Destination;
        internal readonly Node Zero;
        internal readonly Node Size;
        internal readonly Node Memset;
        internal readonly Node MarkAddress;
        internal readonly Node Barrier;
        internal readonly HashSet<Node> Used = [];

        internal Fixture(int fillSize = 32, int fillValue = 0, bool addressTaken = true,
            bool noReferences = false, bool explicitLayout = false, int pointerSize = 8,
            int markDelta = 8, bool differentMarkBase = false, bool interveningEffect = false,
            bool liveProjection = false, bool wrongBarrierSlot = false, bool tailMemset = false,
            bool memsetNoReturn = false, HelperKind helperKind = HelperKind.Memset)
        {
            Model = _model.Model;
            _pointerSize = pointerSize;
            _markDelta = markDelta;
            _differentMarkBase = differentMarkBase;
            _interveningEffect = interveningEffect;
            _liveProjection = liveProjection;
            _wrongBarrierSlot = wrongBarrierSlot;
            _tailMemset = tailMemset;
            _memsetNoReturn = memsetNoReturn;

            State = new TypeDef
            {
                Index = 900,
                Name = "AsyncState",
                Namespace = "StackMemsetProof",
                Flags = explicitLayout ? TypeDef.ExplicitLayout : TypeDef.SequentialLayout,
                IsValueType = true,
                Assembly = new AssemblyModel { Name = "StackMemsetProof" },
            };
            State.Sig = Model.Sigs.TypeDef(State);
            TypeSig i4 = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            TypeSig obj = noReferences ? i4 : Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            TypeSig str = noReferences ? i4 : Model.Sigs.Primitive(Il2CppTypeEnum.String);
            // The original mark is a reference leaf inside a nested 16-byte
            // builder, not a direct scalar member of the state machine.
            var builder = new TypeDef
            {
                Index = 901, Name = "Builder", Namespace = State.Namespace,
                Flags = TypeDef.SequentialLayout, IsValueType = true, Assembly = State.Assembly,
                Sizes = new RawTypeSizes(32, -1, 0, 0),
            };
            builder.Sig = Model.Sigs.TypeDef(builder);
            builder.Fields =
            [
                new FieldDef { Name = "runnerPromise", DeclaringType = builder, Type = obj, Attrs = 6, Offset = 16 },
                new FieldDef { Name = "exception", DeclaringType = builder, Type = str, Attrs = 6, Offset = 24 },
            ];
            State.Fields =
            [
                Field("state", i4, 16),
                Field("builder", builder.Sig, 24),
                Field("tail", i4, 40),
            ];
            State.Sizes = new RawTypeSizes(48, -1, 0, 0);

            Variable = new HVar { Index = 1, Name = "state", Type = State.Sig, AddressTaken = addressTaken };
            var local = new HLocal(Variable) { Type = State.Sig };
            var defaultValue = new HTypeExpr(HTypeOp.Default, State.Sig, null) { Type = State.Sig };
            Assignment = new HAssign(local, defaultValue);
            Hir.Statements.Add(Assignment);

            Function.Blocks.Add(Block);
            Stack = Function.NewNode(Op.Param, VT.I64, null);
            Stack.Imm = Function.Regs.StackPointer;
            Function.Params[Function.Regs.StackPointer] = Stack;

            Node Const(long value, VT type = VT.I64)
            {
                Node n = Function.NewNode(Op.Const, type, null);
                n.Imm = value;
                return n;
            }
            Node Address(Node root, int offset)
            {
                Node n = Function.NewNode(Op.Add, VT.I64, Block, root, Const(offset));
                n.Addr = 0x1000UL + (ulong)Block.Nodes.Count * 4;
                Block.Nodes.Add(n);
                return n;
            }

            Destination = Address(Stack, -64);
            Zero = Const(fillValue, VT.I32);
            Size = Const(fillSize);
            Memset = Function.NewNode(_tailMemset ? Op.TailCall : Op.Call, VT.None, Block,
                Destination, Zero, Size);
            Memset.Addr = 0x1040;
            Memset.Aux = new CallInfo
            {
                Target = MemsetTarget,
                NoReturn = _memsetNoReturn,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)],
            };
            Block.Nodes.Add(Memset);

            Node markRoot = _differentMarkBase
                ? Function.NewNode(Op.Param, VT.I64, null)
                : Stack;
            MarkAddress = Address(markRoot, -64 + _markDelta);
            Barrier = Function.NewNode(Op.Call, VT.None, Block, MarkAddress);
            Barrier.Addr = 0x1050;
            Barrier.Aux = new CallInfo
            {
                Target = BarrierTarget,
                Slots = [new(ArgSlotKind.IntReg, _wrongBarrierSlot ? 1 : 0)],
            };
            Block.Nodes.Add(Barrier);

            if (_interveningEffect)
            {
                Node otherAddress = Address(Stack, -16);
                Node otherValue = Const(1);
                Node store = Function.NewNode(Op.Store, VT.None, Block, otherAddress, otherValue);
                store.Addr = 0x1048;
                Block.Nodes.Insert(Block.Nodes.IndexOf(Barrier), store);
            }
            if (_liveProjection)
            {
                Node projection = Function.NewNode(Op.Proj, VT.I64, Block, Barrier);
                projection.Imm = CallResult.IntReturn;
                Block.Nodes.Add(projection);
                Used.Add(projection);
            }

            _helpers.Add(MemsetTarget, new HelperInfo(helperKind, 3, _memsetNoReturn, true, "fixture memset"));
        }

        private FieldDef Field(string name, TypeSig type, int boxedOffset) => new()
        {
            Name = name,
            DeclaringType = State,
            Type = type,
            Attrs = 6,
            Offset = boxedOffset,
        };

        internal ManagedStackFillBarrierProof.Witness? Record()
        {
            if (BlockCopies.Of(Memset, _helpers, tail: true) is not { } fill) return null;
            return ManagedStackFillBarrierProof.RecordMemset(Memset, fill, Assignment, Stack, -64,
                fill.Bytes, _model.Analysis.Layouts, Model.Sigs, _pointerSize, _helpers);
        }
    }
}
