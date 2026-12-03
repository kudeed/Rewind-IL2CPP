using System.Buffers.Binary;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ScalarSiblingStoreCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, native = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); }
        void Accept(Fixture f, string label)
        {
            Check(f.Match(), label);
            Check(f.Witness?.ScalarSibling != null, label + ": uses exact ABI scalar witness"); positive++;
        }
        Accept(new(0), "three single-precision HFA leaves after integer and reference fields");
        Accept(new(1), "nested HFA leaves preserve exact field paths");
        Accept(new(2), "direct scalar float argument after reference field");
        Accept(new(3), "exact integer enum argument into inherited sibling field");
        var tail = new Fixture(0); tail.Call.Op = Op.TailCall;
        Accept(tail, "void tail mark retains native scalar store order");
        void Reject(string label, Action<Fixture> change)
        {
            var f = new Fixture(0); Check(f.Match(), label + ": baseline");
            change(f); Check(!f.Match(), label); negative++;
        }
        Reject("wrong float register", f => f.LastStore.In[1].Imm += 4);
        Reject("float native width changed", f => f.LastStore.In[1].Type = VT.I64);
        Reject("missing exact incoming parameter", f => f.Function.Params.Remove((int)f.LastStore.In[1].Imm));
        Reject("incoming parameter replaced", f => f.Function.Params[(int)f.LastStore.In[1].Imm] =
            new Node { Op = Op.Param, Type = VT.I32, Imm = f.LastStore.In[1].Imm });
        Reject("unknown parameter contract", f => f.LastStore.In[1].Aux = "alias");
        Reject("different HFA source member", f => ((HField)f.LastAssignment.Value).Field = f.Data.Vector.Fields[1]);
        Reject("different managed argument", f => ((HField)f.LastAssignment.Value).Object =
            new HArg(0) { Type = f.Data.Vector.Sig });
        Reject("source expression replaced by a call", f => f.LastAssignment.Value = new HCall { Type = f.Data.Float });
        Reject("source expression replaced by local", f => f.LastAssignment.Value =
            new HLocal(new HVar { Type = f.Data.Float }) { Type = f.Data.Float });
        Reject("target path receiver changed", f => ((HField)((HField)f.LastAssignment.Target).Object!).Object =
            new HArg(5) { Type = f.Data.Owner.Sig });
        Reject("target declaring annotation changed", f => ((HField)f.LastAssignment.Target).DeclaringType = f.Data.Owner.Sig);
        Reject("overlapping scalar field", f => f.Data.Owner.Fields[0].Offset = 32);
        Reject("inline union is unsupported", f => f.Data.Vector.Flags = TypeDef.ExplicitLayout);
        Reject("source member offset changed", f => f.Data.Vector.Fields[2].Offset = 20);
        Reject("HFA lane count differs", f => f.ReplaceAggregate(p => p with { Count = 4 }));
        Reject("HFA total width differs", f => f.ReplaceAggregate(p => p with { Size = 16 }));
        Reject("integer pair is not HFA", f => f.ReplaceAggregate(p => p with { Pass = PassKind.IntegerPair }));
        Reject("double lane is not a float leaf", f => f.ReplaceAggregate(p => p with { IsDouble = true }));
        Reject("fully shared runtime ABI", f => f.Abi.UsesFullySharedRuntime = true);
        Reject("unknown ABI", f => f.Abi.Known = false);
        Reject("declared argument type differs", f => f.Data.Caller.Parameters[1].Type = f.Data.Float);
        Reject("intervening native load", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.NativeRoot] }));
        Reject("intervening native call", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x8000 } }));
        Reject("intervening native store", f => f.Insert(new Node { Op = Op.Store, In = [f.NativeRoot, f.NativeRoot] }));
        Reject("retained scalar assignment removed", f => f.Hir.Statements.Remove(f.LastAssignment));
        Reject("retained scalar assignments reversed", f => f.Hir.Statements.Reverse());
        Reject("native scalar store removed", f => f.Block.Nodes.Remove(f.LastStore));
        Reject("different marked slot", f => f.Call.In[0] = f.At(24));
        Reject("physical return used in another block", f =>
        {
            var block = new Block { Id = 1 }; f.Function.Blocks.Add(block);
            var projection = new Node { Op = Op.Proj, Type = VT.I64, Block = block, In = [f.Call], Imm = CallResult.IntReturn2 };
            block.Nodes.Add(projection); f.Used.Add(projection);
        });
        Reject("nonvoid tail mark", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (bool proved in new[] { false, true })
        {
            var f = new NativeFixture(proved);
            HMethod body = f.Build();
            bool residue = body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
            Check(residue != proved, "original PathPoints store fragment retains only unproved helper");
            Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Count(a => a.Target is HField) >= 5,
                "reference, integer and every float field assignment remain");
            native++;
        }
        Console.WriteLine($"SCALAR_SIBLING_STORE_SMOKE_PASS positive={positive} negative={negative} native_graphs={native}");
    }

    private sealed class DataModel
    {
        internal readonly Il2CppModel Model;
        internal readonly TypeDef Owner, Vector;
        internal readonly MethodDef Caller;
        internal readonly TypeSig Float, Integer, Object;
        internal readonly FieldDef ReferenceField, ScalarField;
        internal readonly FieldDef[][] Leaves;
        internal readonly int Mode, ReferenceArgument;
        internal DataModel(int mode, NativeImage? image = null)
        {
            Mode = mode;
            var seed = new ClosedAggregateCopyMetadata(true, image); Model = seed.Model; var sigs = Model.Sigs;
            Float = sigs.Primitive(Il2CppTypeEnum.R4); Integer = sigs.Primitive(Il2CppTypeEnum.I4);
            Object = sigs.Primitive(Il2CppTypeEnum.Object);
            TypeDef objectType = Model.Types.Single(t => t.Namespace == "System" && t.Name == "Object");
            TypeDef Define(int index, string name, bool value, uint size) {
                var type = new TypeDef { Index = index, Name = name, Assembly = seed.State.Assembly, IsValueType = value,
                    Flags = value ? TypeDef.SequentialLayout : 1, BaseType = value ? null : objectType.Sig,
                    Sizes = new RawTypeSizes(size, -1, 0, 0) }; type.Sig = sigs.TypeDef(type); return type; }
            FieldDef Field(TypeDef owner, string name, TypeSig type, int offset) => new() {
                DeclaringType = owner, Name = name, Type = type, Offset = offset, Attrs = 6 };
            Owner = Define(9980, "ScalarOwner", false, mode < 2 ? 40u : 32u);
            Vector = Define(9981, "Vector3", true, 28);
            var pair = Define(9982, "FloatPair", true, 24);
            pair.Fields = [Field(pair, "Y", Float, 16), Field(pair, "Z", Float, 20)];
            Vector.Fields = mode == 1 ? [Field(Vector, "X", Float, 16), Field(Vector, "Tail", pair.Sig, 20)] :
                [Field(Vector, "X", Float, 16), Field(Vector, "Y", Float, 20), Field(Vector, "Z", Float, 24)];
            Leaves = mode == 1 ? [[Vector.Fields[0]], [Vector.Fields[1], pair.Fields[0]], [Vector.Fields[1], pair.Fields[1]]] :
                [[Vector.Fields[0]], [Vector.Fields[1]], [Vector.Fields[2]]];
            var enumType = Define(9983, "Phase", true, 20); enumType.IsEnum = true; enumType.EnumUnderlyingType = Integer;
            enumType.Fields = [Field(enumType, "value__", Integer, 16)];
            var baseType = Define(9984, "ScalarBase", false, 24);
            baseType.Fields = [Field(baseType, "Phase", enumType.Sig, 16)];
            ReferenceArgument = mode < 2 ? 2 : 1;
            ReferenceField = Field(Owner, "Reference", Object, mode < 2 ? 32 : 24);
            ScalarField = mode == 3 ? baseType.Fields[0] : Field(Owner, mode == 2 ? "Value" : "Index", mode == 2 ? Float : Integer, 16);
            if (mode == 3) { Owner.BaseType = baseType.Sig; Owner.Fields = [ReferenceField]; }
            else if (mode == 2) Owner.Fields = [ScalarField, ReferenceField];
            else Owner.Fields = [ScalarField, Field(Owner, "Position", Vector.Sig, 20), ReferenceField];
            Caller = new MethodDef { Index = 0, DeclaringType = Owner, Name = "Write", Flags = 6,
                ReturnType = sigs.Primitive(Il2CppTypeEnum.Void), Parameters = mode < 2 ? [
                    new ParamDef { Position = 0, Name = "index", Type = Integer },
                    new ParamDef { Position = 1, Name = "position", Type = Vector.Sig },
                    new ParamDef { Position = 2, Name = "reference", Type = Object }] : [
                    new ParamDef { Position = 0, Name = "value", Type = ScalarField.Type },
                    new ParamDef { Position = 1, Name = "reference", Type = Object }] };
            Owner.Methods = [Caller]; Model.Methods = [Caller];
            Model.Types = [.. Model.Types, Owner, Vector, pair, enumType, baseType];
            Model.Fields = [.. Model.Types.SelectMany(t => t.Fields)];
        }
        internal HField Field(HExpr owner, FieldDef field) => new() { Object = owner, Field = field,
            DeclaringType = owner.Type, Type = field.Type };
        internal HExpr Leaf(HExpr owner, int index)
        {
            HExpr result = owner;
            foreach (FieldDef field in Leaves[index]) result = Field(result, field);
            return result;
        }
    }

    private sealed class Fixture
    {
        internal readonly DataModel Data;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new();
        internal readonly HBlock Hir = new();
        internal readonly HArg Root;
        internal readonly Node NativeRoot, Call;
        internal readonly MethodAbi Abi;
        internal readonly LayoutCalculator Layouts;
        internal readonly HashSet<Node> Used = [];
        internal ManagedParametricReferenceStoreBarrierProof.Witness? Witness;
        internal bool ManagedVoid = true;
        internal Node LastStore = null!;
        internal HAssign LastAssignment = null!;
        internal Fixture(int mode)
        {
            Data = new DataModel(mode); Layouts = new LayoutCalculator(Data.Model);
            Abi = new Aapcs64Abi(Data.Model, Layouts).For(Data.Caller, [], []);
            Function.Blocks.Add(Block); Root = new HArg(-1) { Type = Data.Owner.Sig }; NativeRoot = Parameter(0, VT.I64);
            AbiParam reference = Abi.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == Data.ReferenceArgument);
            Add(Data.Field(Root, Data.ReferenceField), new HArg(Data.ReferenceArgument) { Type = Data.Object },
                Parameter(Function.Regs.IntArgs[Function.Regs.IntRegisterOf(reference.Position)], VT.I64), Data.ReferenceField.Offset);
            AbiParam scalar = Abi.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 0);
            Node first;
            if (mode == 2) first = Parameter(Function.Regs.FloatLane(Function.Regs.FloatRegisterOf(scalar.Position), 0), VT.I32);
            else
            {
                Node argument = Parameter(Function.Regs.IntArgs[Function.Regs.IntRegisterOf(scalar.Position)], VT.I64);
                first = new Node { Op = Op.Trunc, Type = VT.I32, Block = Block, In = [argument] }; Block.Nodes.Add(first);
            }
            Add(Data.Field(Root, Data.ScalarField), new HArg(0) { Type = Data.ScalarField.Type }, first, Data.ScalarField.Offset);
            if (mode < 2)
            {
                AbiParam aggregate = Abi.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1);
                for (int i = 0; i < 3; i++)
                {
                    HExpr target = Data.Leaf(Data.Field(Root, Data.Owner.Fields[1]), i);
                    HExpr source = Data.Leaf(new HArg(1) { Type = Data.Vector.Sig }, i);
                    Add((HField)target, source, Parameter(Function.Regs.FloatLane(Function.Regs.FloatRegisterOf(aggregate.Position) + i, 0), VT.I32), 20 + 4 * i);
                }
            }
            Call = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1080, In = [At(Data.ReferenceField.Offset)],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.Add(Call);
        }
        private Node Parameter(int register, VT type)
        {
            if (Function.Params.TryGetValue(register, out Node? found)) return found;
            var node = new Node { Op = Op.Param, Type = type, Imm = register };
            Function.Params.Add(register, node); return node;
        }
        internal Node At(int offset) => new() { Op = Op.Add, Type = VT.I64,
            In = [NativeRoot, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
        private void Add(HField target, HExpr source, Node value, int offset)
        {
            ulong pc = 0x1000UL + (ulong)Hir.Statements.Count * 4;
            LastStore = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = pc, In = [At(offset), value] };
            LastAssignment = new HAssign(target, source) { Address = pc };
            Block.Nodes.Add(LastStore); Hir.Statements.Add(LastAssignment);
            Witness = ManagedParametricReferenceStoreBarrierProof.Record(LastStore, LastAssignment, source, Root, Root,
                NativeRoot, 0, Layouts, Data.Model.Sigs, Function.Blocks, null, Witness, Function, Abi, Data.Caller);
        }
        internal bool Match() => Witness != null && ManagedParametricReferenceStoreBarrierProof.CanElide(
            Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
        internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
        internal void ReplaceAggregate(Func<AbiParam, AbiParam> replace)
        {
            int at = Abi.Params.FindIndex(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1);
            Abi.Params[at] = replace(Abi.Params[at]);
        }
    }

    private sealed class NativeFixture
    {
        private readonly ProgramAnalysis _program;
        private readonly DataModel _data;
        private readonly Function _function;
        internal NativeFixture(bool proved)
        {
            // Original 06000017 stores 0x207AC7C..0x207AC94 are unchanged. Setup retains
            // the original argument-register moves; constructor call/restores are outside this fixture.
            const ulong storeStart = 0x207AC7C;
            byte[] setup = Convert.FromHexString("f403012ae1031faaf30302aa481ca24e291ca14e0a1ca04ef50300aa");
            byte[] stores = Convert.FromHexString("b30e02f8b4021fb8aaa63e2da8c21fbce00315aae10313aa");
            byte[] memory = new byte[setup.Length + stores.Length + 4];
            setup.CopyTo(memory, 0); stores.CopyTo(memory, setup.Length);
            ulong branchPc = storeStart + (ulong)stores.Length;
            uint branch = 0x14000000u | (uint)(((long)HirFixture.Barrier - (long)branchPc) / 4 & 0x03FFFFFF);
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(setup.Length + stores.Length), branch);
            var image = new ClosedAggregateCopyImage(memory, storeStart - (ulong)setup.Length);
            _data = new DataModel(0, image);
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            _program = new ProgramAnalysis(_data.Model, helpers);
            var lifter = new A64Lifter(new Context(image)); _function = lifter.Lift(image.MemoryStart);
            if (lifter.UnsupportedCounts.Count != 0 || _function.Problems.Count != 0)
                throw new InvalidOperationException("original HFA scalar store sequence must lift");
            ParkedAddresses.Canonicalize(_function); DeadCode.Run(_function);
        }
        internal HMethod Build() => new HirBuilder(_program, new LiftedMethod { Method = _data.Caller,
            Abi = _program.Abi.For(_data.Caller, [], []), Function = _function, Normalization = new NormalizeResult() }).Build();
        private sealed class Context(NativeImage image) : ILiftContext
        {
            public NativeImage Image => image;
            public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == HirFixture.Barrier;
            public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
            public bool IsNoReturn(ulong target) => false;
            public CallReturn ReturnOf(ulong target) => CallReturn.Void;
            public CallShape? ShapeOf(ulong target) => target == HirFixture.Barrier ? new CallShape {
                Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4],
                Returns = CallReturn.Void, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } : null;
        }
    }
}
