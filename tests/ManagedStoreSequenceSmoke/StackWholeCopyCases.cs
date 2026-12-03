using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class StackWholeCopyCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0;
        void Accept(string label, Fixture f)
        {
            var proof = f.Record() ?? throw new InvalidOperationException(label + ": no witness");
            if (!f.Match(proof)) throw new InvalidOperationException(label);
            positive++;
        }
        void Reject(string label, Fixture f, bool consume = false)
        {
            var proof = f.Record();
            if (consume && proof == null) throw new InvalidOperationException(label + ": bad test setup");
            if (proof != null && (!consume || f.Match(proof))) throw new InvalidOperationException(label);
            negative++;
        }
        Accept("complete four-lane disjoint builder copy", new Fixture());
        Accept("reference slot in the second pointer lane", new Fixture(markDelta: 8));
        Accept("reference slot in the nested third pointer lane", new Fixture(markDelta: 16));
        Accept("reference slot in the fourth pointer lane", new Fixture(markDelta: 24));
        Reject("scalar lane mark", new Fixture(markDelta: 16, scalarLane: true), consume: true);
        Reject("wrong reference root", new Fixture(wrongMark: true), consume: true);
        Reject("source overlaps destination owner", new Fixture(overlap: true));
        Reject("partial native copy", new Fixture(partial: true));
        Reject("duplicate source lane", new Fixture(repeated: true));
        Reject("reordered native loads across stores", new Fixture(interleaved: true));
        Reject("unrecorded intervening store", new Fixture(effect: true));
        Reject("nonaddressable destination", new Fixture(addressable: false));
        Reject("different SP parameter", new Fixture(wrongSp: true));
        Reject("live physical return in later block", new Fixture(live: true), consume: true);
        Reject("assignment replaced", new Fixture(removed: true), consume: true);
        Reject("different source and target types", new Fixture(typeMismatch: true));
        Console.WriteLine($"STACK_WHOLE_COPY_SMOKE_PASS positive={positive} negative={negative}");
    }

    private sealed class Fixture
    {
        private readonly ClosedAggregateCopyMetadata _model = new(true, wideCopy: true);
        private readonly Function _fn = new() { Regs = RegisterModel.Arm64 };
        private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        private readonly Node _stack = new() { Op = Op.Param, Type = VT.I64 };
        private readonly List<Node> _members = [];
        private readonly HBlock _hir = new();
        private readonly HLocal _source, _owner;
        private readonly HField _target;
        private readonly HAssign _assignment;
        private readonly Node _mark;
        private readonly HashSet<Node> _used = [];
        private readonly int _sourceOffset;
        private const int DestinationOffset = -96;

        internal Fixture(int markDelta = 0, bool wrongMark = false, bool overlap = false,
            bool partial = false, bool repeated = false, bool interleaved = false, bool effect = false,
            bool addressable = true, bool wrongSp = false, bool live = false, bool removed = false,
            bool typeMismatch = false, bool scalarLane = false)
        {
            var sigs = _model.Model.Sigs;
            // Model the original closed 32-byte builder: a nested 16-byte
            // core state between two direct reference fields, at state +8.
            TypeDef builder = new() { Index = 9801, Name = "Builder", IsValueType = true,
                Flags = TypeDef.SequentialLayout, Assembly = _model.State.Assembly,
                Sizes = new RawTypeSizes(48, -1, 0, 0) };
            builder.Sig = sigs.TypeDef(builder);
            TypeSig obj = sigs.Primitive(Il2CppTypeEnum.Object), i8 = sigs.Primitive(Il2CppTypeEnum.I8);
            TypeDef core = new() { Index = 9803, Name = "CoreState", IsValueType = true,
                Flags = TypeDef.SequentialLayout, Assembly = _model.State.Assembly,
                Sizes = new RawTypeSizes(32, -1, 0, 0) };
            core.Sig = sigs.TypeDef(core);
            core.Fields = [
                new FieldDef { DeclaringType = core, Name = "StateMachine", Type = obj, Offset = 16, Attrs = 6 },
                new FieldDef { DeclaringType = core, Name = "ContextAction", Type = scalarLane ? i8 : obj, Offset = 24, Attrs = 6 },
            ];
            builder.Fields = [
                new FieldDef { DeclaringType = builder, Name = "SynchronizationContext", Type = obj, Offset = 16, Attrs = 6 },
                new FieldDef { DeclaringType = builder, Name = "CoreState", Type = core.Sig, Offset = 24, Attrs = 6 },
                new FieldDef { DeclaringType = builder, Name = "Task", Type = obj, Offset = 40, Attrs = 6 },
            ];
            TypeDef state = new() { Index = 9802, Name = "State", IsValueType = true,
                Flags = TypeDef.SequentialLayout, Assembly = _model.State.Assembly,
                Sizes = new RawTypeSizes(64, -1, 0, 0) };
            state.Sig = sigs.TypeDef(state);
            state.Fields = [
                new FieldDef { DeclaringType = state, Name = "State", Type = sigs.Primitive(Il2CppTypeEnum.I4), Offset = 16, Attrs = 6 },
                new FieldDef { DeclaringType = state, Name = "Builder", Type = builder.Sig, Offset = 24, Attrs = 6 },
                new FieldDef { DeclaringType = state, Name = "Owner", Type = obj, Offset = 56, Attrs = 6 },
            ];
            _owner = new HLocal(new HVar { Index = 1, Type = state.Sig, AddressTaken = addressable }) { Type = state.Sig };
            TypeSig sourceType = typeMismatch ? _model.AwaiterType : builder.Sig;
            _source = new HLocal(new HVar { Index = 2, Type = sourceType, AddressTaken = true }) { Type = sourceType };
            _target = new HField { Object = _owner, Field = state.Fields[1],
                DeclaringType = state.Sig, Type = builder.Sig };
            _assignment = new HAssign(_target, _source);
            _hir.Statements.Add(_assignment);
            if (removed) _hir.Statements.Clear();
            _sourceOffset = overlap ? -80 : -128;
            _fn.Blocks.Add(_block);
            _fn.Params[_fn.Regs.StackPointer] = wrongSp ? new Node { Op = Op.Param, Type = VT.I64 } : _stack;
            Node At(Node root, int offset) => new() { Op = Op.Add, Type = VT.I64, Block = _block,
                In = [root, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
            var loads = new List<Node>(); var stores = new List<Node>();
            int n = partial ? 3 : 4;
            for (int i = 0; i < n; i++)
            {
                Node load = new() { Op = Op.Load, Type = VT.I64, Block = _block, Addr = 0x1000,
                    In = [At(_stack, _sourceOffset + (repeated && i == 1 ? 0 : 8*i))] };
                Node store = new() { Op = Op.Store, Block = _block, Addr = 0x1004,
                    In = [At(_stack, DestinationOffset + 8 + i*8), load] };
                loads.Add(load); stores.Add(store);
            }
            if (interleaved)
            {
                for (int i = 0; i < n; i++) { _members.Add(loads[i]); _members.Add(stores[i]); }
            }
            else _members.AddRange([.. loads, .. stores]);
            _block.Nodes.AddRange(_members);
            if (effect) _block.Nodes.Insert(n, new Node { Op = Op.Store, Block = _block,
                In = [At(_stack, -8), new Node { Op = Op.Const, Type = VT.I64 }] });
            _mark = new Node { Op = Op.Call, Block = _block, Addr = 0x1008,
                In = [At(wrongMark ? new Node { Op = Op.Param, Type = VT.I64 } : _stack,
                    DestinationOffset + 8 + markDelta)],
                Aux = new CallInfo { Target = 0x1F2D6F8, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            _block.Nodes.Add(_mark);
            if (live)
            {
                Block later = new() { Id = 1 };
                Node projection = new() { Op = Op.Proj, Type = VT.I64, Block = later,
                    In = [_mark], Imm = CallResult.IntReturn2 };
                later.Nodes.Add(projection); _fn.Blocks.Add(later); _used.Add(projection);
            }
        }

        internal ManagedClosedAggregateCopyBarrierProof.Witness? Record() =>
            ManagedClosedAggregateCopyBarrierProof.RecordFrameWhole(_members, _assignment, _fn, _stack,
                _sourceOffset, DestinationOffset, _target, _owner, _source,
                new LayoutCalculator(_model.Model), _model.Model.Sigs, 8);

        internal bool Match(ManagedClosedAggregateCopyBarrierProof.Witness proof) =>
            ManagedClosedAggregateCopyBarrierProof.CanElide(proof, _mark, _mark.In[0], _hir,
                managedVoid: true, used: _used.Contains);
    }
}
