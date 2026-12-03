using System.Buffers.Binary;
using Rewind.Analysis;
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

internal static class FrameSingleCopyCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, native = 0;
        void Check(bool ok, string label) { if (!ok) throw new InvalidOperationException(label); }
        void Accept(Fixture f, string label)
        {
            var proof = f.Record(); Check(proof != null && f.Match(proof), label); positive++;
        }
        Accept(new(), "complete single reference value copy across a disjoint bool sibling");
        Accept(new(gap: false), "complete single reference value copy without a scalar gap");
        var tail = new Fixture(); tail.Call.Op = Op.TailCall;
        Accept(tail, "void tail mark of copied reference leaf");
        void Reject(string label, Action<Fixture> change)
        {
            var f = new Fixture(); var proof = f.Record();
            Check(proof != null && f.Match(proof), label + ": baseline");
            change(f); Check(!f.Match(proof!), label); negative++;
        }
        Reject("gap assignment removed", f => f.Hir.Statements.Remove(f.GapAssignment));
        Reject("gap assignment reordered", f => f.Hir.Statements.Reverse());
        Reject("gap native store disappeared", f => f.Block.Nodes.Remove(f.GapStore));
        Reject("unknown scalar-store memory contract", f => f.GapStore.Aux = "atomic");
        Reject("gap no longer uses captured store address", f => f.GapStore.In[0] = f.CopyStore.In[0]);
        Reject("gap no longer uses captured value", f => f.GapStore.In[1] = f.CopyStore.In[1]);
        Reject("gap width overwrites adjacent bytes", f => f.GapStore.In[1].Type = VT.I64);
        Reject("unrecorded native read", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.Stack] }));
        Reject("unrecorded native call", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x8000 } }));
        Reject("gap source HIR call is not stable", f => f.GapAssignment.Value = new HCall { Type = f.Data.Bool });
        Reject("gap receiver replaced", f => f.GapField.Object = new HLocal(new HVar { Type = f.Data.Owner.Sig,
            AddressTaken = true }) { Type = f.Data.Owner.Sig });
        Reject("gap field overlaps copied reference", f => f.GapField.Field.Offset = 40);
        Reject("copy source moves", f => f.Load.In[0] = f.At(f.Stack, -96));
        Reject("copy destination moves", f => f.CopyStore.In[0] = f.At(f.Stack, -192));
        Reject("source load removed", f => f.Block.Nodes.Remove(f.Load));
        Reject("copy assignment removed", f => f.Hir.Statements.Remove(f.CopyAssignment));
        Reject("physical return used in another block", f =>
        {
            var b = new Block { Id = 1 };
            var projection = new Node { Op = Op.Proj, Type = VT.I64, Block = b, In = [f.Call], Imm = CallResult.IntReturn2 };
            b.Nodes.Add(projection); f.Function.Blocks.Add(b); f.Used.Add(projection);
        });
        Reject("wrong marked slot", f => f.Call.In[0] = f.At(f.Stack, -192));
        Reject("non-void tail", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (bool proved in new[] { true, false })
        {
            var f = new NativeFixture(proved);
            HMethod body = f.Build();
            bool residue = body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
            Check(residue != proved, "original copy fragment uses only proved mark-only helpers");
            if (proved)
                Check(!body.Problems.Any(p => p.Contains("Frame value used as data", StringComparison.Ordinal)),
                    "typed single-copy leaves no raw frame marker");
            Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Any(a => a.Target is HField field && ReferenceEquals(field.Field, f.Data.Owner.Fields[3]) &&
                    a.Value is HLocal), "existing source local remains the typed whole-copy source");
            native++;
        }
        Console.WriteLine($"FRAME_SINGLE_COPY_SMOKE_PASS positive={positive} negative={negative} native_graphs={native}");
    }

    private sealed class DataModel
    {
        internal readonly Il2CppModel Model;
        internal readonly TypeDef Owner, Token;
        internal readonly TypeSig Bool;
        internal DataModel(NativeImage? image = null)
        {
            var seed = new ClosedAggregateCopyMetadata(true, image);
            Model = seed.Model; Owner = seed.State; var sigs = Model.Sigs;
            Bool = sigs.Primitive(Il2CppTypeEnum.Boolean);
            TypeSig i8 = sigs.Primitive(Il2CppTypeEnum.I8), obj = sigs.Primitive(Il2CppTypeEnum.Object);
            Token = new TypeDef { Index = 9950, Name = "Token", IsValueType = true, Assembly = Owner.Assembly,
                Flags = TypeDef.SequentialLayout, Sizes = new RawTypeSizes(24, -1, 0, 0) };
            Token.Sig = sigs.TypeDef(Token);
            Token.Fields = [new FieldDef { DeclaringType = Token, Name = "Source", Type = obj, Offset = 16, Attrs = 6 }];
            Owner.Fields = [
                new FieldDef { DeclaringType = Owner, Name = "Pad0", Type = i8, Offset = 16, Attrs = 6 },
                new FieldDef { DeclaringType = Owner, Name = "Pad1", Type = i8, Offset = 24, Attrs = 6 },
                new FieldDef { DeclaringType = Owner, Name = "Pad2", Type = i8, Offset = 32, Attrs = 6 },
                new FieldDef { DeclaringType = Owner, Name = "Token", Type = Token.Sig, Offset = 40, Attrs = 6 },
                new FieldDef { DeclaringType = Owner, Name = "Flag", Type = Bool, Offset = 48, Attrs = 6 }];
            Owner.Sizes = new RawTypeSizes(128, -1, 0, 0);
            Model.Types = [.. Model.Types, Token];
            Model.Fields = [.. Model.Types.SelectMany(t => t.Fields)];
        }
    }

    private sealed class Fixture
    {
        internal readonly DataModel Data = new();
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0 };
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64 };
        internal readonly HBlock Hir = new();
        internal readonly HLocal Owner, Source;
        internal readonly HField CopyField, GapField;
        internal readonly HAssign CopyAssignment, GapAssignment;
        internal readonly Node Load, CopyStore, GapStore, Call;
        internal readonly bool Gap;
        internal readonly HashSet<Node> Used = [];
        internal bool ManagedVoid = true;
        internal Fixture(bool gap = true)
        {
            Gap = gap;
            Function.Blocks.Add(Block); Function.Params[Function.Regs.StackPointer] = Stack;
            Owner = new HLocal(new HVar { Type = Data.Owner.Sig, AddressTaken = true }) { Type = Data.Owner.Sig };
            Source = new HLocal(new HVar { Type = Data.Token.Sig, AddressTaken = true }) { Type = Data.Token.Sig };
            CopyField = new HField { Object = Owner, Field = Data.Owner.Fields[3],
                DeclaringType = Data.Owner.Sig, Type = Data.Token.Sig };
            GapField = new HField { Object = Owner, Field = Data.Owner.Fields[4],
                DeclaringType = Data.Owner.Sig, Type = Data.Bool };
            CopyAssignment = new HAssign(CopyField, Source) { Address = 0x21A2C34 };
            GapAssignment = new HAssign(GapField, new HArg(1) { Type = Data.Bool }) { Address = 0x21A2C30 };
            Load = new Node { Op = Op.Load, Type = VT.I64, Block = Block, Addr = 0x21A2C24, In = [At(Stack, -104)] };
            GapStore = new Node { Op = Op.Store, Block = Block, Addr = 0x21A2C30,
                In = [At(Stack, -192), new Node { Op = Op.Param, Type = VT.I8 }] };
            CopyStore = new Node { Op = Op.Store, Block = Block, Addr = 0x21A2C34, In = [At(Stack, -200), Load] };
            Call = new Node { Op = Op.Call, Block = Block, Addr = 0x21A2C38, In = [At(Stack, -200)],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.Add(Load);
            if (gap) { Block.Nodes.Add(GapStore); Hir.Statements.Add(GapAssignment); }
            Block.Nodes.AddRange([CopyStore, Call]); Hir.Statements.Add(CopyAssignment);
        }
        internal Node At(Node root, int offset) => new() { Op = Op.Add, Type = VT.I64, Block = Block,
            In = [root, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
        internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(CopyStore), node); }
        internal ManagedClosedAggregateCopyBarrierProof.Witness? Record() =>
            ManagedClosedAggregateCopyBarrierProof.RecordFrameWhole([Load, CopyStore], CopyAssignment, Function, Stack,
                -104, -224, CopyField, Owner, Source, new LayoutCalculator(Data.Model), Data.Model.Sigs, 8,
                Gap ? [new(GapStore, GapStore.In[0], GapStore.In[1], GapAssignment, GapField, GapAssignment.Value)] : []);
        internal bool Match(ManagedClosedAggregateCopyBarrierProof.Witness proof) =>
            ManagedClosedAggregateCopyBarrierProof.CanElide(proof, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
    }

    private sealed class NativeFixture
    {
        internal readonly DataModel Data;
        private readonly ProgramAnalysis _analysis;
        private readonly MethodDef _caller;
        private readonly Function _function;
        internal NativeFixture(bool proved)
        {
            const ulong originalStart = 0x21A2C24;
            byte[] original = Convert.FromHexString("e83f40f960620091e1031faafd830039e80f00f9b02af697");
            uint[] setup = [0xD10383FFu, 0xF9003FE0u, 0x1200003Du, 0x910003F3u];
            byte[] memory = new byte[setup.Length * 4 + original.Length + 12];
            for (int i = 0; i < setup.Length; i++)
                BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(i * 4), setup[i]);
            original.CopyTo(memory, setup.Length * 4);
            int after = setup.Length * 4 + original.Length;
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after), 0xF9400FE0u);
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 4), 0x910383FFu);
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 8), 0xD65F03C0u);
            var image = new ClosedAggregateCopyImage(memory, originalStart - (ulong)(setup.Length * 4));
            Data = new DataModel(image);
            _caller = new MethodDef { Index = 0, DeclaringType = Data.Owner, Name = "CopyToken", Flags = MethodDef.Static | 6,
                ReturnType = Data.Token.Sig, Parameters = [
                    new ParamDef { Position = 0, Name = "token", Type = Data.Token.Sig },
                    new ParamDef { Position = 1, Name = "flag", Type = Data.Bool }] };
            Data.Model.Methods = [_caller]; Data.Owner.Methods = [_caller];
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            _analysis = new ProgramAnalysis(Data.Model, helpers);
            var lifter = new A64Lifter(new Context(image)); _function = lifter.Lift(image.MemoryStart);
            if (lifter.UnsupportedCounts.Count != 0 || _function.Problems.Count != 0)
                throw new InvalidOperationException("original single-copy fragment must lift");
            foreach (Node ret in _function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [ret.In[0]];
            ParkedAddresses.Canonicalize(_function); DeadCode.Run(_function);
        }
        internal HMethod Build() => new HirBuilder(_analysis, new LiftedMethod { Method = _caller,
            Abi = _analysis.Abi.For(_caller, [], []), Function = _function, Normalization = new NormalizeResult() },
            knownFrameTypes: new Dictionary<int, TypeSig> { [-224] = Data.Owner.Sig, [-104] = Data.Token.Sig }).Build();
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
