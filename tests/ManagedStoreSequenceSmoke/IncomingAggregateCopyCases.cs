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

internal static class IncomingAggregateCopyCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, native = 0;
        void Check(bool ok, string label) { if (!ok) throw new InvalidOperationException(label); }
        foreach (int size in new[] { 24, 48 })
        {
            foreach (int slot in size == 24 ? new[] { 8 } : new[] { 0, 16, 32 })
            {
                var f = new Fixture(size, slot);
                Node[] before = f.Block.Nodes.ToArray(); HStmt[] hir = f.Hir.Statements.ToArray();
                Check(f.Match(), "complete incoming copy, size/GC leaf " + size + "/" + slot);
                Check(before.SequenceEqual(f.Block.Nodes) && hir.SequenceEqual(f.Hir.Statements),
                    "witness observes retained code without mutation");
                positive++;
            }
        }
        var tail = new Fixture(24, 8); tail.Call.Op = Op.TailCall;
        Check(tail.Match(), "void tail mark"); positive++;
        void Reject(string name, Action<Fixture> change, int size = 24)
        {
            var f = new Fixture(size, size == 24 ? 8 : 0);
            var proof = f.Record(); Check(proof != null, name + ": baseline must match");
            change(f);
            Check(!f.Match(proof!), name); negative++;
        }
        Reject("wrong GC slot", f => f.Call.In[0] = f.At(f.Stack, Fixture.Frame + f.Data.PayloadOffset));
        Reject("different stack root", f => f.Call.In[0] = f.At(new Node { Op = Op.Param, Type = VT.I64 }, -80));
        Reject("missing source read", f => f.Block.Nodes.Remove(f.Loads[0]));
        Reject("missing destination store", f => f.Block.Nodes.Remove(f.Stores[0]));
        Reject("dead source read", f => f.Loads[0].Dead = true);
        Reject("narrowed source read", f => f.Loads[0].Type = VT.I32);
        Reject("unknown store semantics", f => f.Stores[0].Aux = new object());
        Reject("source offset mismatch", f => f.Loads[1].In[0] = f.At(f.Incoming, 0));
        Reject("destination overlap", f => f.Stores[1].In[0] = f.Stores[0].In[0]);
        Reject("different incoming parameter", f => f.Function.Params[f.Function.Regs.IntArgs[1]] =
            new Node { Op = Op.Param, Type = VT.I64 });
        Reject("load after first store", f => { f.Block.Nodes.Remove(f.Loads[0]);
            f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Stores[2]) + 1, f.Loads[0]); });
        Reject("unrecorded effect within copy", f => f.Block.Nodes.Insert(1,
            new Node { Op = Op.Load, Type = VT.I64, Block = f.Block, In = [f.Stack] }));
        Reject("unrecorded effect before mark", f => f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Call),
            new Node { Op = Op.Call, Block = f.Block, Aux = new CallInfo { Target = 0x9990 } }));
        Reject("replaced HIR assignment", f => f.Hir.Statements[0] = new HAssign(f.Target, f.Source));
        Reject("changed HIR source", f => f.Assignment.Value = new HArg(1) { Type = f.Data.Payload.Sig });
        Reject("nonaddressable frame owner", f => f.Owner.Variable.AddressTaken = false);
        Reject("incorrect destination type annotation", f => f.Target.Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("unproved ABI", f => f.Abi.Known = false);
        Reject("fully shared ABI", f => f.Abi.UsesFullySharedRuntime = true);
        Reject("register value does not establish an indirect copy", f =>
            f.Abi.Params[f.Abi.Params.FindIndex(p => p.Role == ParamRole.Argument)] =
                new AbiParam(ParamRole.Argument, 0, f.Data.Payload.Sig, PassKind.Integer, 1, false, 24));
        Reject("non-void tail", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        Reject("live physical return in another block", f =>
        {
            var block = new Block { Id = 1 };
            var projection = new Node { Op = Op.Proj, Type = VT.I64, Block = block,
                In = [f.Call], Imm = CallResult.IntReturn2 };
            block.Nodes.Add(projection); f.Function.Blocks.Add(block); f.Used.Add(projection);
        });
        Reject("effect after the assignment", f => f.Hir.Statements.Add(new HEval(new HOpaque("unknown"))));
        Reject("overlapping metadata layout", f => f.Data.Payload.Fields[1].Offset = 16);
        Reject("explicit layout owner", f => f.Data.Owner.Flags =
            (f.Data.Owner.Flags & ~Rewind.Model.TypeDef.LayoutMask) | Rewind.Model.TypeDef.ExplicitLayout);
        foreach (int size in new[] { 24, 48 })
        {
            foreach (bool proved in new[] { true, false })
            {
                var f = new NativeFixture(size, proved);
                HMethod body = f.Build();
                bool residue = body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
                Check(residue != proved, "native incoming copy obeys independently proved helper contract");
                if (proved) Check(!body.Problems.Any(p => p.Contains("Frame value used as data", StringComparison.Ordinal)),
                    "mark argument creates no raw frame value after proved copy");
                Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Any(a => a.Target is HField field && ReferenceEquals(field.Field, f.Data.Owner.Fields[^1]) &&
                        a.Value is HArg { Index: 0 }), "native fixture retains exact whole incoming assignment");
                native++;
            }
        }
        Console.WriteLine($"INCOMING_AGGREGATE_COPY_SMOKE_PASS positive={positive} negative={negative} native_graphs={native}");
    }

    private sealed class Fixture
    {
        internal readonly IncomingMetadata Data;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0 };
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64 };
        internal readonly Node Incoming = new() { Op = Op.Param, Type = VT.I64 };
        internal readonly HBlock Hir = new();
        internal readonly HLocal Owner;
        internal readonly HArg Source;
        internal readonly HField Target;
        internal readonly HAssign Assignment;
        internal readonly Node[] Loads, Stores, Members;
        internal readonly Node Call;
        internal readonly MethodAbi Abi;
        internal readonly HashSet<Node> Used = [];
        internal const int Frame = -160;
        internal bool ManagedVoid = true;
        internal Fixture(int size, int markOffset)
        {
            Data = new(size); Abi = CallingConvention.Of(Data.Model, new LayoutCalculator(Data.Model)).For(Data.Caller, [], []);
            Function.Blocks.Add(Block); Function.Params[Function.Regs.StackPointer] = Stack;
            Function.Params[Function.Regs.IntArgs[1]] = Incoming;
            Owner = new HLocal(new HVar { Type = Data.Owner.Sig, AddressTaken = true }) { Type = Data.Owner.Sig };
            Source = new HArg(0) { Type = Data.Payload.Sig };
            Target = new HField { Object = Owner, Field = Data.Owner.Fields[^1],
                DeclaringType = Data.Owner.Sig, Type = Data.Payload.Sig };
            Assignment = new HAssign(Target, Source); Hir.Statements.Add(Assignment);
            Loads = Enumerable.Range(0, size / 8).Select(i => new Node { Op = Op.Load, Type = VT.I64,
                Block = Block, In = [At(Incoming, i * 8)] }).ToArray();
            Stores = Enumerable.Range(0, size / 8).Select(i => new Node { Op = Op.Store, Block = Block,
                In = [At(Stack, Frame + Data.PayloadOffset + i * 8), Loads[i]] }).ToArray();
            int[] order = size == 24 ? [2, 0, 1] : [4, 5, 2, 3, 0, 1];
            Members = [.. Loads, .. order.Select(i => Stores[i])]; Block.Nodes.AddRange(Members);
            Call = new Node { Op = Op.Call, Block = Block,
                In = [At(Stack, Frame + Data.PayloadOffset + markOffset)],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.Add(Call);
        }
        internal Node At(Node root, int offset) => new() { Op = Op.Add, Type = VT.I64, Block = Block,
            In = [root, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
        internal ManagedIncomingAggregateCopyBarrierProof.Witness? Record() =>
            ManagedIncomingAggregateCopyBarrierProof.Record(Members, Assignment, Stack, Frame, Data.Caller,
                Abi, Function, new LayoutCalculator(Data.Model), Data.Model.Sigs, 8);
        internal bool Match() { var proof = Record(); return proof != null && Match(proof); }
        internal bool Match(ManagedIncomingAggregateCopyBarrierProof.Witness proof) =>
            ManagedIncomingAggregateCopyBarrierProof.CanElide(proof, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
    }

    private sealed class IncomingMetadata
    {
        internal readonly Il2CppModel Model;
        internal readonly Rewind.Model.TypeDef Owner, Payload;
        internal readonly MethodDef Caller;
        internal readonly int PayloadOffset;
        internal IncomingMetadata(int size, NativeImage? image = null)
        {
            var seed = new ClosedAggregateCopyMetadata(true, image);
            Model = seed.Model; Owner = seed.State; var sigs = Model.Sigs;
            PayloadOffset = size == 24 ? 32 : 24;
            TypeSig obj = sigs.Primitive(Il2CppTypeEnum.Object), i8 = sigs.Primitive(Il2CppTypeEnum.I8);
            Payload = new Rewind.Model.TypeDef { Index = 9900, Name = "IncomingPayload" + size,
                Assembly = Owner.Assembly, IsValueType = true, Flags = Rewind.Model.TypeDef.SequentialLayout,
                Sizes = new RawTypeSizes(checked((uint)(size + 16)), -1, 0, 0) };
            Payload.Sig = sigs.TypeDef(Payload);
            var nested = new Rewind.Model.TypeDef { Index = 9901, Name = "IncomingNested",
                Assembly = Owner.Assembly, IsValueType = true, Flags = Rewind.Model.TypeDef.SequentialLayout,
                Sizes = new RawTypeSizes(32, -1, 0, 0) };
            nested.Sig = sigs.TypeDef(nested);
            FieldDef Field(Rewind.Model.TypeDef owner, string name, TypeSig type, int offset) => new()
                { DeclaringType = owner, Name = name, Type = type, Offset = offset + 16, Attrs = 6 };
            nested.Fields = [Field(nested, "Reference", obj, 0), Field(nested, "Number", i8, 8)];
            Payload.Fields = size == 24
                ? [Field(Payload, "Before", i8, 0), Field(Payload, "Reference", obj, 8), Field(Payload, "After", i8, 16)]
                : [Field(Payload, "Reference", obj, 0), Field(Payload, "Before", i8, 8),
                   Field(Payload, "Nested", nested.Sig, 16), Field(Payload, "Reference2", obj, 32),
                   Field(Payload, "After", i8, 40)];
            Owner.Fields = [.. Enumerable.Range(0, PayloadOffset / 8).Select(i => Field(Owner, "Pad" + i, i8, i * 8)),
                Field(Owner, "Payload", Payload.Sig, PayloadOffset)];
            Owner.Sizes = new RawTypeSizes(checked((uint)(PayloadOffset + size + 16)), -1, 0, 0);
            Model.Types = [.. Model.Types, Payload, nested];
            Model.Fields = [.. Model.Types.SelectMany(t => t.Fields)];
            Caller = new MethodDef { Index = 0, DeclaringType = Owner, Name = "Run", Flags = 6,
                ReturnType = obj, Parameters = [new ParamDef { Position = 0, Name = "payload", Type = Payload.Sig }] };
            Model.Methods = [Caller]; Owner.Methods = [Caller];
        }
    }

    private sealed class NativeFixture
    {
        internal readonly IncomingMetadata Data;
        private readonly ProgramAnalysis _analysis;
        private readonly Function _function;
        private readonly int _frame;
        internal NativeFixture(int size, bool proved)
        {
            int stackSize = size == 24 ? 176 : 144;
            _frame = -stackSize;
            ulong start = size == 24 ? 0x22C1A38UL : 0x230ED38UL;
            // Original Bus Fever ARM64 fragments, ending immediately after the mark.
            byte[] original = Convert.FromHexString(size == 24
                ? "880a40f98002c03de0a20091e1031faae81b00f9e00b803d2aaff197"
                : "818240ad8202c03de0620091e1031faae083833ce183823ce283813c697af097");
            uint[] setup = [0xD10003FFu | (uint)(stackSize << 10), 0xAA0103F4u, 0x910003F7u];
            byte[] memory = new byte[setup.Length * 4 + original.Length + 12];
            for (int i = 0; i < setup.Length; i++)
                BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(i * 4), setup[i]);
            original.CopyTo(memory, setup.Length * 4);
            int after = setup.Length * 4 + original.Length, referenceOffset = size == 24 ? 40 : 24;
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after), 0xF94003E0u | (uint)(referenceOffset / 8 << 10));
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 4), 0x910003FFu | (uint)(stackSize << 10));
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 8), 0xD65F03C0u);
            var image = new ClosedAggregateCopyImage(memory, start - (ulong)(setup.Length * 4));
            Data = new IncomingMetadata(size, image);
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false,
                "independently established mark-only contract")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            _analysis = new ProgramAnalysis(Data.Model, helpers);
            var lifter = new A64Lifter(new Context(image)); _function = lifter.Lift(image.MemoryStart);
            if (lifter.UnsupportedCounts.Count != 0 || _function.Problems.Count != 0)
                throw new InvalidOperationException("original incoming-copy fragment must lift");
            foreach (Node ret in _function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return))
                ret.In = [ret.In[0]];
            ParkedAddresses.Canonicalize(_function); DeadCode.Run(_function);
        }
        internal HMethod Build() => new HirBuilder(_analysis, new LiftedMethod { Method = Data.Caller,
            Abi = _analysis.Abi.For(Data.Caller, [], []), Function = _function, Normalization = new NormalizeResult() },
            knownFrameTypes: new Dictionary<int, TypeSig> { [_frame] = Data.Owner.Sig }).Build();
        private sealed class Context(NativeImage image) : ILiftContext
        {
            public NativeImage Image => image;
            public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == HirFixture.Barrier;
            public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
            public bool IsNoReturn(ulong target) => false;
            public CallReturn ReturnOf(ulong target) => CallReturn.Void;
            public CallShape? ShapeOf(ulong target) => target == HirFixture.Barrier ? new CallShape
                { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4],
                    Returns = CallReturn.Void, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } : null;
        }
    }
}
