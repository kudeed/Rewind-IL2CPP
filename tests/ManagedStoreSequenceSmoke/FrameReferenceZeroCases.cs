using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using Proof = Rewind.Analysis.Recover.ManagedRetainedReferenceStoreBarrierProof;

internal static class FrameReferenceZeroCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, graphs = 0, checks = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); checks++; }
        void Accept(string label, Fixture f)
        {
            Node[] nodes = f.Block.Nodes.ToArray(); HStmt[] statements = f.Hir.Statements.ToArray();
            Check(f.Match(), label); positive++;
            Check(nodes.SequenceEqual(f.Block.Nodes) && statements.SequenceEqual(f.Hir.Statements),
                "reference and numeric zero remain exactly in place");
        }
        Accept("retained reference argument followed by exact frame zero", new());
        Accept("retained reference local followed by exact frame zero", new(localSource: true));
        Accept("typed null followed by independent numeric zero", new(nullSource: true));
        var tail = new Fixture(); tail.Mark.Op = Op.TailCall;
        Accept("managed void tail mark after original pair", tail);
        void Reject(string label, Action<Fixture> change, bool recapture = false)
        {
            var f = new Fixture(); change(f); if (recapture) f.Record();
            Check(!f.Match(), label); negative++;
        }
        Reject("frame ownership changed", f => f.Bound = false);
        Reject("frame ownership was never proved", f => f.Bound = false, true);
        Reject("wrong scalar slot", f => f.ZeroStore.In[0] = f.At(f.Stack, -48), true);
        Reject("scalar overlaps marked reference", f => f.ZeroStore.In[0] = f.At(f.Stack, -60), true);
        Reject("scalar writes the marked slot itself", f => f.ZeroStore.In[0] = f.At(f.Stack, -64), true);
        Reject("scalar base is a different native pointer", f => f.ZeroStore.In[0] = f.At(f.OtherStack, -56), true);
        Reject("scalar at caller stack rather than private frame", f => f.MovePair(-8), true);
        Reject("different native instruction is outside this rule", f =>
        { f.ZeroStore.Addr += 4; f.ZeroAssignment.Address = f.ZeroStore.Addr; }, true);
        Reject("zero store lost native instruction", f => f.ZeroStore.Addr = 0);
        Reject("zero store no longer in block", f => f.Block.Nodes.Remove(f.ZeroStore));
        Reject("reference store no longer in block", f => f.Block.Nodes.Remove(f.ReferenceStore));
        Reject("zero store moved before reference", f =>
        { f.Block.Nodes.Remove(f.ZeroStore); f.Block.Nodes.Insert(0, f.ZeroStore); });
        Reject("zero store changed block", f => f.ZeroStore.Block = f.Other);
        Reject("reference store changed block", f => f.ReferenceStore.Block = f.Other);
        Reject("zero store deleted", f => f.ZeroStore.Dead = true);
        Reject("zero store gained native contract", f => f.ZeroStore.Aux = "atomic");
        Reject("zero store became a read", f => f.ZeroStore.Op = Op.Load);
        Reject("native zero is truncated", f => f.NativeZero.Type = VT.I32);
        Reject("native zero changed value", f => f.NativeZero.Imm = 1);
        Reject("native zero is undefined", f => f.NativeZero.Op = Op.Undef, true);
        Reject("native zero is computed", f => { f.NativeZero.Op = Op.Add; f.NativeZero.In = [f.Stack, f.Stack]; }, true);
        Reject("native zero gained contract", f => f.NativeZero.Aux = "unknown");
        Reject("native scalar address changed in place", f => f.ZeroStore.In[0].In[1].Imm += 8);
        Reject("stack parameter identity changed", f => f.Function.Params[31] = f.OtherStack);
        Reject("scalar variable identity changed", f => f.ZeroAssignment.Target =
            new HLocal(new HVar { Type = f.Long, AddressTaken = true }) { Type = f.Long });
        Reject("scalar variable no longer addressable", f => f.ZeroVariable.AddressTaken = false);
        Reject("scalar declared type changed", f => f.ZeroVariable.Type = f.Object);
        Reject("scalar annotation changed", f => f.ZeroTarget.Type = f.Object);
        Reject("scalar value annotation changed", f => f.ZeroValue.Type = f.Object);
        Reject("managed numeric zero is not Int64", f => f.ZeroValue.Value = 0, true);
        Reject("managed numeric value is not zero", f => f.ZeroValue.Value = 1L);
        Reject("managed null is not numeric zero", f => f.ZeroValue.Value = null, true);
        Reject("managed numeric source became a call", f =>
            f.ZeroAssignment.Value = new HCall { Type = f.Long }, true);
        Reject("managed numeric source became a local", f =>
            f.ZeroAssignment.Value = new HLocal(new HVar { Type = f.Long }) { Type = f.Long }, true);
        Reject("reference declared type changed", f => f.ReferenceVariable.Type = f.Long);
        Reject("reference source binding changed", f => f.ReferenceAssignment.Value = new HConst(null, f.Object));
        Reject("reference source lost pointer width", f => f.NativeReference.Type = VT.I32);
        Reject("reference assignment removed", f => f.Hir.Statements.Remove(f.ReferenceAssignment));
        Reject("zero assignment removed", f => f.Hir.Statements.Remove(f.ZeroAssignment));
        Reject("zero assignment moved before reference", f =>
        { f.Hir.Statements.Remove(f.ZeroAssignment); f.Hir.Statements.Insert(0, f.ZeroAssignment); });
        Reject("zero HIR address changed", f => f.ZeroAssignment.Address += 4);
        Reject("managed effect inserted between writes", f => f.Hir.Statements.Insert(1, new HEval(new HOpaque("effect"))));
        Reject("managed effect inserted before marker", f => f.Hir.Statements.Add(new HEval(new HOpaque("effect"))));
        foreach (Op op in new[] { Op.Load, Op.Store, Op.Call })
        {
            Reject("native effect inserted between original pair " + op, f => f.Between(new Node { Op = op }));
            Reject("native effect inserted before marker " + op, f => f.BeforeMark(new Node { Op = op }));
        }
        Reject("marker selects numeric cell", f => f.Mark.In[0] = f.ZeroStore.In[0]);
        Reject("marker uses another stack", f => f.Mark.In[0] = f.At(f.OtherStack, -64));
        Reject("marker moved to another block", f => f.Mark.Block = f.Other);
        Reject("marker moved before scalar", f =>
        { f.Block.Nodes.Remove(f.Mark); f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.ZeroStore), f.Mark); });
        Reject("marker becomes indirect", f => ((CallInfo)f.Mark.Aux!).Indirect = true);
        Reject("marker becomes no-return", f => ((CallInfo)f.Mark.Aux!).NoReturn = true);
        Reject("marker gains intrinsic", f => ((CallInfo)f.Mark.Aux!).Intrinsic = "atomic");
        Reject("marker argument changes ABI register", f => ((CallInfo)f.Mark.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("marker gains output type", f => f.Mark.Type = VT.I64);
        Reject("nonvoid tail marker retains its effect", f => { f.Mark.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("physical marker return used in another block " + lane, f => f.LiveReturn(lane));
        var otherBlock = new Fixture(); var copied = new HBlock();
        copied.Statements.AddRange(otherBlock.Hir.Statements);
        Check(otherBlock.Witness != null && !Proof.CanElide(otherBlock.Witness!, otherBlock.Mark,
            otherBlock.Mark.In[0], copied, true, _ => false), "a different HIR block cannot borrow the pair"); negative++;

        foreach (bool raw in new[] { false, true })
        {
            var f = new GraphFixture(raw: raw); HirBuilder builder = f.Builder();
            HMethod body = builder.Build(); graphs++;
            Check(body.Problems.Count == 0, "real HirBuilder entry consumes exact pair with " +
                (raw ? "raw numeric cell" : "typed numeric owner") + ": " + string.Join("; ", body.Problems));
            Check(!HirPrinter.Canonical(body).Contains("WriteBarrier", StringComparison.Ordinal),
                "proved graph retains typed frame write without opaque mark");
            if (raw)
            {
                const System.Reflection.BindingFlags flags = System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic;
                var variables = (Dictionary<(int Offset, string TypeKey), HVar>)typeof(HirBuilder)
                    .GetField("_frameVars", flags)!.GetValue(builder)!;
                HVar scalar = variables[(-56, "P10")];
                var exact = typeof(HirBuilder).GetMethod("ExactFrameZeroCell", flags)!;
                Check((bool)exact.Invoke(builder, [-56, scalar, true])!, "original raw scalar owner remains exact");
                variables.Add((-56, "P8"), scalar);
                Check(!(bool)exact.Invoke(builder, [-56, scalar, true])!,
                    "one HVar under another scalar type key is an overlapping owner"); negative++;
            }
        }
        foreach (string rejection in new[] { "unproved", "neighbor", "nonzero", "different-pc", "overlap", "narrow" })
        {
            var f = new GraphFixture(raw: true, rejection: rejection); HMethod body = f.Build(); graphs++;
            Check(body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "real HirBuilder retains " + rejection + " marker");
        }
        Console.WriteLine($"FRAME_REFERENCE_ZERO_SMOKE_PASS checks={checks} proof_positive={positive} proof_negative={negative} hir_graphs={graphs}");
    }

    private sealed class Fixture
    {
        private readonly ClosedAggregateCopyMetadata _data = new(false);
        internal readonly TypeSig Object, Long;
        internal readonly Function Function = new() { Address = 0x1000, Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0 }, Other = new() { Id = 1 };
        internal readonly HBlock Hir = new();
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
        internal readonly Node OtherStack = new() { Op = Op.Param, Type = VT.I64, Imm = 30 };
        internal readonly HVar ReferenceVariable, ZeroVariable;
        internal readonly HLocal ReferenceTarget, ZeroTarget;
        internal readonly HConst ZeroValue;
        internal readonly HAssign ReferenceAssignment, ZeroAssignment;
        internal readonly Node NativeReference, NativeZero, ReferenceStore, ZeroStore, Mark;
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true, ManagedVoid = true;
        private int _offset = -64;
        internal Proof.FrameZeroWitness? Witness;
        internal Fixture(bool nullSource = false, bool localSource = false)
        {
            Object = _data.Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            Long = _data.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            Function.Blocks.AddRange([Block, Other]); Function.Params[31] = Stack;
            ReferenceVariable = new HVar { Index = 0, Type = Object, AddressTaken = true };
            ZeroVariable = new HVar { Index = 1, Type = Long, AddressTaken = true };
            ReferenceTarget = new HLocal(ReferenceVariable) { Type = Object };
            ZeroTarget = new HLocal(ZeroVariable) { Type = Long };
            HExpr source = nullSource ? new HConst(null, Object) : localSource
                ? new HLocal(new HVar { Index = 2, Type = Object }) { Type = Object } : new HArg(0) { Type = Object };
            ZeroValue = new HConst(0L, Long);
            ReferenceAssignment = new HAssign(ReferenceTarget, source) { Address = 0x1004 };
            ZeroAssignment = new HAssign(ZeroTarget, ZeroValue) { Address = 0x1004 };
            Hir.Statements.AddRange([ReferenceAssignment, ZeroAssignment]);
            NativeReference = new Node { Op = nullSource ? Op.Const : Op.Param, Type = VT.I64, Imm = nullSource ? 0 : 1 };
            NativeZero = new Node { Op = Op.Const, Type = VT.I64, Imm = 0 };
            ReferenceStore = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1004,
                In = [At(Stack, _offset), NativeReference] };
            ZeroStore = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1004,
                In = [At(Stack, _offset + 8), NativeZero] };
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1008,
                In = [ReferenceStore.In[0]], Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.AddRange([ReferenceStore, ZeroStore, Mark]); Record();
        }
        internal Node At(Node stack, int offset) => new() { Op = Op.Add, Type = VT.I64, Block = Block,
            In = [stack, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
        internal void MovePair(int offset)
        {
            _offset = offset; ReferenceStore.In[0] = At(Stack, offset);
            ZeroStore.In[0] = At(Stack, offset + 8); Mark.In[0] = ReferenceStore.In[0];
        }
        internal void Record()
        {
            var reference = Proof.RecordFrameLocal(ReferenceStore, ReferenceAssignment, ReferenceAssignment.Value,
                Stack, _offset, ReferenceVariable, Function, new LayoutCalculator(_data.Model), _data.Model.Sigs,
                [Block, Other], null);
            Witness = reference == null ? null : Proof.RecordFrameZero(reference, ZeroStore, ZeroAssignment, Hir, () => Bound);
        }
        internal bool Match() => Witness != null && Proof.CanElide(Witness, Mark, Mark.In[0], Hir, ManagedVoid, Used.Contains);
        internal void Between(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(ZeroStore), node); }
        internal void BeforeMark(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Mark), node); }
        internal void LiveReturn(int lane)
        {
            var node = new Node { Op = Op.Proj, Type = VT.I64, Block = Other, Imm = lane, In = [Mark] };
            Other.Nodes.Add(node); Used.Add(node);
        }
    }

    private sealed class GraphFixture
    {
        private readonly ClosedAggregateCopyMetadata _data = new(false);
        private readonly ProgramAnalysis _program;
        private readonly MethodDef _caller;
        private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        private readonly Dictionary<int, TypeSig> _frames = [];
        internal GraphFixture(bool raw, string rejection = "")
        {
            TypeSig obj = _data.Model.Sigs.Primitive(Il2CppTypeEnum.Object), number = _data.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            _caller = new MethodDef { Index = 0, Name = "OriginalPair", DeclaringType = _data.State,
                Flags = MethodDef.Static | 6, Address = 0x1000, ReturnType = obj,
                Parameters = [new ParamDef { Index = 0, Name = "value", Type = obj }] };
            _data.State.Methods = [_caller]; _data.Model.Methods = [_caller];
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = rejection != "unproved", Arm64Clobbers = new Rewind.Analysis.Arm64.A64CallClobbers(0x1F00, 0, false) });
            _program = new(_data.Model, helpers);
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1100 }; _function.Blocks.Add(block);
            Node stack = _function.NewNode(Op.Param, VT.I64, null); stack.Imm = 31; _function.Params[31] = stack;
            Node source = _function.NewNode(Op.Param, VT.I64, null); source.Imm = 0; _function.Params[0] = source;
            Node Add(Op op, VT type, params Node[] inputs)
            {
                Node node = _function.NewNode(op, type, block, inputs);
                node.Addr = 0x1000 + (ulong)block.Nodes.Count * 4; block.Nodes.Add(node); return node;
            }
            Node Constant(long value, VT type = VT.I64)
            { Node node = _function.NewNode(Op.Const, type, null); node.Imm = value; return node; }
            Node At(int offset) => Add(Op.Add, VT.I64, stack, Constant(offset));
            Node reference = At(-64), numeric = At(-56);
            Node first = Add(Op.Store, VT.None, reference, source); first.Addr = 0x1010;
            Node zero = Add(Op.Store, VT.None, numeric, Constant(rejection == "nonzero" ? 1 : 0,
                rejection == "narrow" ? VT.I32 : VT.I64));
            zero.Addr = rejection == "different-pc" ? 0x1014UL : 0x1010UL;
            Node mark = Add(Op.Call, VT.None, rejection == "neighbor" ? numeric : reference); mark.Addr = 0x101C;
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            // This later byte read establishes the actual raw 8-byte mixed-width cell,
            // without placing an effect inside the protected store/mark interval.
            if (raw) Add(Op.Load, VT.I8, At(-55));
            Node result = Add(Op.Load, VT.I64, reference); Add(Op.Return, VT.None, result);
            _frames[-64] = obj;
            if (!raw) _frames[-56] = number;
            if (rejection == "overlap") _frames[-60] = number;
        }
        internal HirBuilder Builder() => new(_program, new LiftedMethod { Method = _caller,
            Abi = _program.Abi.For(_caller, [], []), Function = _function, Normalization = new NormalizeResult() },
            knownFrameTypes: _frames);
        internal HMethod Build() => Builder().Build();
    }
}
