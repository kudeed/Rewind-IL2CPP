using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class LexicalStackFillCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0;
        void Accept(string label, Fixture f)
        {
            var p = f.Record() ?? throw new InvalidOperationException(label + ": no witness");
            if (!ManagedStackFillBarrierProof.CanElide(p, f.Mark, f.Mark.In[0], f.Hir,
                managedVoid: true, used: f.Used.Contains))
                throw new InvalidOperationException(label + ": mark not consumed");
            positive++;
        }
        void Reject(string label, Fixture f, bool consume = false)
        {
            var p = f.Record();
            if (consume && p == null) throw new InvalidOperationException(label + ": invalid positive setup");
            if (p != null && (!consume || ManagedStackFillBarrierProof.CanElide(p, f.Mark, f.Mark.In[0],
                    f.Hir, managedVoid: true, used: f.Used.Contains)))
                throw new InvalidOperationException(label + ": unsafe witness admitted");
            negative++;
        }

        Accept("generic owner nested reference shell", new Fixture());
        Accept("generic method lexical parameter", new Fixture(methodParameter: true));
        Accept("generic array reference shell", new Fixture(array: true));
        Accept("nested generic value wrapper around a reference", new Fixture(nested: true));
        Reject("foreign caller generic parameter", new Fixture(foreign: true));
        Reject("missing lexical caller", new Fixture(noCaller: true));
        Reject("bare T field depends on its value storage", new Fixture(bare: true));
        Reject("bare T still rejected in shared reference context", new Fixture(bare: true, shared: true));
        Reject("nested bare T still rejected in shared reference context", new Fixture(bare: true, shared: true, nested: true));
        Reject("incorrect native fill extent", new Fixture(partial: true));
        Reject("nonzero store lane", new Fixture(nonzero: true));
        Reject("explicit generic union", new Fixture(explicitLayout: true));
        Reject("byref-like generic value", new Fixture(byrefLike: true));
        Reject("explicit class size", new Fixture(explicitSize: true));
        Reject("scalar rather than reference mark", new Fixture(markDelta: 0), consume: true);
        Reject("wrong native mark slot", new Fixture(markDelta: 16), consume: true);
        Reject("intervening native effect", new Fixture(intervening: true), consume: true);
        Reject("nonvoid mark", new Fixture(nonvoidMark: true), consume: true);
        Reject("live result in another block", new Fixture(liveReturn: true), consume: true);
        Reject("incorrect original SP parameter", new Fixture(wrongStack: true));
        Console.WriteLine($"LEXICAL_STACK_FILL_SMOKE_PASS positive={positive} negative={negative}");
    }

    private sealed class Fixture
    {
        private readonly AggregateFixture _model = new();
        private readonly MethodDef? _caller;
        private readonly HAssign _assignment;
        private readonly Node _stack = new() { Op = Op.Param, Type = VT.I64 };
        private readonly List<Node> _stores = [];
        private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        private readonly Function _function = new() { Regs = RegisterModel.Arm64 };
        internal readonly HashSet<Node> Used = [];
        internal readonly HBlock Hir = new();
        internal readonly Node Mark;

        internal Fixture(bool methodParameter = false, bool array = false, bool nested = false,
            bool foreign = false, bool noCaller = false, bool bare = false, bool shared = false,
            bool partial = false, bool nonzero = false, bool explicitLayout = false,
            bool byrefLike = false, bool explicitSize = false, int markDelta = 8, bool intervening = false,
            bool nonvoidMark = false, bool liveReturn = false, bool wrongStack = false)
        {
            var sigs = _model.Model.Sigs;
            _function.Blocks.Add(_block);
            _function.Params[_function.Regs.StackPointer] = wrongStack
                ? new Node { Op = Op.Param, Type = VT.I64 } : _stack;
            TypeDef Def(int id, string name, bool value)
            {
                var d = new TypeDef { Index = id, Name = name, Assembly = _model.Owner.Assembly,
                    IsValueType = value, Flags = value ? TypeDef.SequentialLayout : 0u };
                d.Sig = sigs.TypeDef(d);
                return d;
            }
            GenericParam Param(TypeDef d, int id)
            {
                var p = new GenericParam { Index = id, Name = "T", Position = 0, OwnerType = d };
                d.GenericParameters = [p]; return p;
            }
            TypeDef owner = Def(9701, "Owner", false);
            MethodDef caller = new() { Index = 9701, Name = "Run", DeclaringType = owner,
                ReturnType = sigs.Primitive(Il2CppTypeEnum.Void) };
            GenericParam lexical;
            if (methodParameter)
            {
                lexical = new GenericParam { Index = 9702, Name = "T", Position = 0,
                    IsMethodParameter = true, OwnerMethod = caller };
                caller.GenericParameters = [lexical];
            }
            else lexical = Param(owner, 9702);
            if (foreign) lexical = Param(Def(9702, "Foreign", false), 9703);
            TypeSig parameter = sigs.GenericParam(lexical);
            if (shared) _model.Analysis.Layouts.ReferenceParameters = [lexical];

            TypeDef reference = Def(9703, "ReferenceShell", false);
            Param(reference, 9704);
            TypeDef state = Def(9704, "State", true);
            GenericParam sp = Param(state, 9705);
            TypeSig own = sigs.GenericParam(sp);
            TypeSig leaf = bare ? own : array ? sigs.SzArray(own) : sigs.GenericInst(reference, [own]);
            if (nested)
            {
                TypeDef wrap = Def(9705, "Wrapper", true);
                GenericParam wp = Param(wrap, 9706);
                TypeSig arg = sigs.GenericParam(wp);
                wrap.Fields = [new FieldDef { DeclaringType = wrap, Name = "Leaf",
                    Type = bare ? arg : sigs.GenericInst(reference, [arg]), Attrs = 6 }];
                leaf = sigs.GenericInst(wrap, [own]);
            }
            state.Fields =
            [
                new FieldDef { DeclaringType = state, Name = "State", Type = sigs.Primitive(Il2CppTypeEnum.I4), Attrs = 6 },
                new FieldDef { DeclaringType = state, Name = "Reference", Type = leaf, Attrs = 6 },
            ];
            if (explicitLayout) state.Flags = TypeDef.ExplicitLayout;
            state.IsByRefLike = byrefLike;
            state.ClassSizeIsDefault = !explicitSize;
            TypeSig constructed = sigs.GenericInst(state, [parameter]);
            HVar variable = new() { Index = 1, Type = constructed, AddressTaken = true };
            _assignment = new HAssign(new HLocal(variable) { Type = constructed },
                new HTypeExpr(HTypeOp.Default, constructed, null) { Type = constructed });
            Hir.Statements.Add(_assignment);
            _caller = noCaller ? null : caller;
            Node Addr(int delta) => new() { Op = Op.Add, Type = VT.I64,
                In = [_stack, new Node { Op = Op.Const, Type = VT.I64, Imm = -64 + delta }], Block = _block };
            for (int i = 0; i < (partial ? 1 : 2); i++)
            {
                var store = new Node { Op = Op.Store, Block = _block, Addr = (ulong)(0x1000 + 4*i),
                    In = [Addr(i*8), new Node { Op = Op.Const, Type = VT.I64, Imm = nonzero ? 1 : 0 }] };
                _stores.Add(store); _block.Nodes.Add(store);
            }
            if (intervening) _block.Nodes.Add(new Node { Op = Op.Call, Block = _block, Aux = new CallInfo { Target = 0x9990 } });
            Mark = new Node { Op = Op.Call, Block = _block, Addr = 0x1010, In = [Addr(markDelta)],
                Aux = new CallInfo { Target = 0x1F2D6F8, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            _block.Nodes.Add(Mark);
            if (nonvoidMark) Mark.Type = VT.I64;
            if (liveReturn)
            {
                Block later = new() { Id = 1, Start = 0x1100, End = 0x1120 };
                Node result = new() { Op = Op.Proj, Type = VT.I64, Block = later,
                    In = [Mark], Imm = CallResult.IntReturn2 };
                later.Nodes.Add(result); _function.Blocks.Add(later); Used.Add(result);
            }
        }

        internal ManagedStackFillBarrierProof.Witness? Record() =>
            ManagedStackFillBarrierProof.Record(_stores, _assignment, _stack, -64, 16,
                _model.Analysis.Layouts, _model.Model.Sigs, 8, _caller, _function);
    }
}
