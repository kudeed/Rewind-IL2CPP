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

// Synthetic normalized IR matching the saved 0x0600000F body shape. The existing
// metadata fixture supplies real model/layout/ABI objects; no semantic cache or
// builder witness is injected. This is not an original-method execution receipt.
internal static class IncomingBlockAssignmentCases
{
    private static int _checks;
    private static void Check(bool ok, string why)
    { _checks++; if (!ok) throw new InvalidOperationException(why); }

    internal static void Run()
    {
        _checks = 0;
        foreach (int marked in new[] { 16, 24, 32, 48 })
        {
            var f = new IncomingBlockAssignmentFixture(marked);
            Check(f.Analysis.Layouts.SizeOf(f.Inner.Sig) is { Known: true, Size: 376 } &&
                f.Analysis.Layouts.SizeOf(f.Root.Sig) is { Known: true, Size: 384 }, "field and owner have distinct exact extents");
            Check(f.Abi.This is { Pass: PassKind.Integer, Position: 0, Size: 8 } &&
                f.Abi.Params.Any(a => a.Role == ParamRole.Argument && a.ArgumentIndex == 0 &&
                    a.Pass == PassKind.Indirect && a.Position == 1 && a.Size == 376), "production AAPCS64 indirect argument");
            string native = f.NativeState();
            HMethod method = f.Builder().Build();
            Check(!Retained(method, f) && method.Problems.Count == 0, "exact leaf closes only the redundant mark");
            HStmt[] statements = method.Blocks.SelectMany(b => b.Statements).ToArray();
            Check(statements is [HAssign { Target: HField aggregate, Value: HArg source },
                    HAssign { Target: HField tail, Value: HArg advance }, HReturn { Value: null }] &&
                ReferenceEquals(aggregate.Field, f.Character) && aggregate.Object is HArg { Index: -1 } &&
                source.Index == 0 && source.Type?.Key == f.Inner.Sig.Key &&
                ReferenceEquals(tail.Field, f.Advance) && advance.Index == 1 &&
                statements[0].Address == f.Copy.Addr && statements[1].Address == 0x207A450,
                "the complete original assignment, scalar tail and return remain in order");
            Check(native == f.NativeState(), "production Build preserves the original native graph");
        }
        void Reject(string name, Action<IncomingBlockAssignmentFixture> change, bool proved = true)
        {
            var f = new IncomingBlockAssignmentFixture(proved: proved); change(f);
            string native = f.NativeState(); HMethod method = f.Builder().Build();
            Check(Retained(method, f), name); Check(native == f.NativeState(), name + ": native graph unchanged");
        }
        Reject("scalar leaf", f => f.Mark.In[0] = f.Address(0));
        Reject("partial reference slot", f => f.Mark.In[0] = f.Address(20));
        Reject("outside the assigned field", f => f.Mark.In[0] = f.Address(376));
        Reject("wrong complete-copy size", f => f.Size.Imm = 368);
        Reject("unknown ABI", f => f.Abi.Known = false);
        Reject("shared ABI", f => f.Abi.UsesFullySharedRuntime = true);
        Reject("source is not an indirect argument", f =>
        {
            int at = f.Abi.Params.FindIndex(a => a.Role == ParamRole.Argument && a.ArgumentIndex == 0);
            f.Abi.Params[at] = f.Abi.Params[at] with { Pass = PassKind.Integer };
        });
        Reject("explicit layout is not closed by this proof", f =>
            f.Inner.Flags = (f.Inner.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout);
        Reject("open value definition", f =>
            f.Inner.GenericParameters = [new GenericParam { Position = 0, Name = "T", OwnerType = f.Inner }]);
        Reject("unproved helper", _ => { }, proved: false);
        Reject("NoReturn mark", f => ((CallInfo)f.Mark.Aux!).NoReturn = true);
        Reject("NoReturn copy", f => ((CallInfo)f.Copy.Aux!).NoReturn = true);
        Reject("no original block-copy witness", f => f.Block.Nodes.Remove(f.Copy));
        Reject("intervening native read", f => f.InsertBeforeMark(Op.Load, VT.I64, f.Incoming));
        Reject("intervening unknown arithmetic", f => f.InsertBeforeMark(Op.DivS, VT.I64, f.Size, f.Size));
        Reject("live physical helper result", f =>
        {
            Node projection = f.InsertAfterMark(Op.Proj, VT.I64, f.Mark); projection.Imm = CallResult.IntReturn;
            Node call = f.InsertAfter(projection, Op.Call, VT.None, projection);
            call.Aux = new CallInfo { Target = 0x7000, Slots = [new(ArgSlotKind.IntReg, 0)] };
        });
        Reject("physical helper result feeds a live successor Phi", f => f.AddLiveResultPhi());

        // Build twice with one builder, removing the producer only for the second run.
        // Its new HBlock cannot inherit a witness captured for the first HAssign.
        var repeated = new IncomingBlockAssignmentFixture(); HirBuilder builder = repeated.Builder();
        Check(!Retained(builder.Build(), repeated), "first build closes exact original copy");
        repeated.Block.Nodes.Remove(repeated.Copy);
        Check(Retained(builder.Build(), repeated), "second Build cannot reuse the old assignment witness");

        Freshness("assignment value identity changed", (f, a, _) => a.Value = new HArg(0) { Type = f.Inner.Sig });
        Freshness("assignment field identity changed", (f, a, _) => ((HField)a.Target).Field = f.Advance);
        Freshness("native source changed", (f, _, _) => f.Copy.In[1] = f.Receiver);
        Freshness("native destination changed", (f, _, _) => f.Copy.In[0] = f.Address(8));
        Freshness("native count changed", (f, _, _) => f.Size.Imm = 368);
        Freshness("metadata field offset changed behind layout cache", (f, _, _) => f.Inner.Fields[2].Offset += 8);
        Freshness("unknown annotated address operation", (f, _, _) =>
            f.InsertBeforeMark(Op.Add, VT.I64, f.Receiver, f.Size).Aux = "unknown");
        Freshness("changed exception scope", (_, _, block) => block.Scope++);
        Freshness("different HBlock identity", (_, _, _) => { }, differentBlock: true);
        Freshness("unexpected direct helper use in a live Phi", (f, _, _) =>
        {
            Node phi = f.Function.NewNode(Op.Phi, VT.I64, f.Block, f.Mark);
            f.Block.Phis.Add(phi);
            Node use = f.InsertAfterMark(Op.Call, VT.None, phi);
            use.Aux = new CallInfo { Target = 0x7000, Slots = [new(ArgSlotKind.IntReg, 0)] };
        });
        Console.WriteLine($"INCOMING_BLOCK_ASSIGNMENT_SMOKE_PASS checks={_checks} runtime=0 original_method_credit=0");
    }

    private static void Freshness(string name, Action<IncomingBlockAssignmentFixture, HAssign, HBlock> change,
        bool differentBlock = false)
    {
        var f = new IncomingBlockAssignmentFixture(); HMethod method = f.Builder().Build();
        HBlock current = method.Blocks.Single(); HAssign assignment = (HAssign)current.Statements[0];
        // Use the actual produced assignment and its block prefix, as seen at the mark.
        current.Statements.RemoveRange(1, current.Statements.Count - 1);
        var proof = ManagedIncomingAggregateCopyBarrierProof.RecordBlockAssignment(f.Copy,
            BlockCopies.Of(f.Copy, f.Helpers)!.Value, assignment, current, f.Caller, f.Abi,
            f.Function, f.Helpers, f.Analysis.Layouts, f.Model.Sigs, 8);
        bool Used(Node node) => DeadCode.Uses(f.Function).ContainsKey(node);
        Check(proof != null && ManagedIncomingAggregateCopyBarrierProof.CanElideBlockAssignment(
            proof, f.Mark, f.Mark.In[0], f.BarrierInfo, current, Used), name + ": starts from an actual Build assignment");
        change(f, assignment, current);
        Check(!ManagedIncomingAggregateCopyBarrierProof.CanElideBlockAssignment(proof!, f.Mark,
            f.Mark.In[0], f.BarrierInfo, differentBlock ? new HBlock { Scope = current.Scope, Statements = [assignment] } : current, Used), name);
    }

    private static bool Retained(HMethod method, IncomingBlockAssignmentFixture f) =>
        method.RetainedEffectfulNativeCalls.Concat(method.UnidentifiedNativeCalls).Any(c =>
            c.InstructionAddress == f.Mark.Addr && c.TargetAddress == IncomingBlockAssignmentFixture.Barrier);
}

internal sealed class IncomingBlockAssignmentFixture : StackFillMetadata
{
    internal const ulong Barrier = 0x1F2D6F8, Memcpy = 0x49CF900;
    internal readonly Helpers Helpers = new();
    internal HelperInfo BarrierInfo = null!;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodDef Caller;
    internal readonly MethodAbi Abi;
    internal readonly Function Function;
    internal readonly Block Block;
    internal readonly FieldDef Character, Advance;
    internal readonly Node Receiver, Incoming, Size, Copy, Mark;

    internal IncomingBlockAssignmentFixture(int marked = 16, bool proved = true) : base(image: new IncomingImage())
    {
        TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object), scalar = Model.Sigs.Primitive(Il2CppTypeEnum.I8),
            number = Model.Sigs.Primitive(Il2CppTypeEnum.R4);
        Inner.Fields = Enumerable.Range(0, 47).Select(i => new FieldDef { Index = i + 2, Name = "part" + i,
            DeclaringType = Inner, Offset = 16 + i * 8, Attrs = 6,
            Type = new[] { 16, 24, 32, 48 }.Contains(i * 8) ? obj : scalar }).ToArray();
        Character = new FieldDef { Index = 0, Name = "character", DeclaringType = Root, Type = Inner.Sig, Offset = 16, Attrs = 6 };
        Advance = new FieldDef { Index = 1, Name = "advance", DeclaringType = Root, Type = number, Offset = 392, Attrs = 6 };
        Root.Fields = [Character, Advance]; Model.Fields = [Character, Advance, .. Inner.Fields];
        Caller = new MethodDef { Index = 0, Token = 0x0600000F, Name = ".ctor", DeclaringType = Root, Flags = 6,
            ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [
                new ParamDef { Position = 0, Name = "character", Type = Inner.Sig },
                new ParamDef { Position = 1, Name = "advance", Type = number }] };
        Root.Methods = [Caller]; Model.Methods = [Caller];
        Helpers.Add(Memcpy, new HelperInfo(HelperKind.Memcpy, 3, false, true, "existing complete copy contract"));
        ReplaceBarrier(proved); Analysis = new ProgramAnalysis(Model, Helpers); Abi = Analysis.Abi.For(Caller, [], []);
        Function = new Function { Address = 0x207A42C, End = 0x207A460, Regs = RegisterModel.Arm64 };
        Block = new Block { Id = 0, Start = Function.Address, End = Function.End }; Function.Blocks.Add(Block);
        Node Param(int register, VT type)
        { Node n = Function.NewNode(Op.Param, type, null); n.Imm = register; Function.Params[register] = n; return n; }
        Receiver = Param(Function.Regs.IntArgs[0], VT.I64); Incoming = Param(Function.Regs.IntArgs[1], VT.I64);
        Node advance = Param(Function.Regs.FloatLane(0, 0), VT.I32);
        Size = Constant(376); Copy = Add(Op.Call, VT.None, 0x207A440, Receiver, Incoming, Size);
        Copy.Aux = new CallInfo { Target = Memcpy, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        Node address = Add(Op.Add, VT.I64, 0x207A444, Receiver, Constant(marked));
        Mark = Add(Op.Call, VT.None, 0x207A44C, address);
        Mark.Aux = new CallInfo { Target = Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Add(Op.Store, VT.None, 0x207A450, Address(376), advance);
        Add(Op.Return, VT.None, 0x207A45C);
    }

    private void ReplaceBarrier(bool proved)
    {
        BarrierInfo = new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing exact mark-only contract")
        { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) };
        Helpers.Add(Barrier, BarrierInfo);
    }
    internal HirBuilder Builder() => new(Analysis, new LiftedMethod { Method = Caller, Abi = Abi,
        Function = Function, Normalization = new NormalizeResult() });
    private Node Constant(long value)
    { Node n = Function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
    internal Node Address(int offset) => offset == 0 ? Receiver : Function.NewNode(Op.Add, VT.I64, null, Receiver, Constant(offset));
    private Node Add(Op op, VT type, ulong pc, params Node[] inputs)
    { Node n = Function.NewNode(op, type, Block, inputs); n.Addr = pc; Block.Nodes.Add(n); return n; }
    internal Node InsertAfter(Node previous, Op op, VT type, params Node[] inputs)
    { Node n = Function.NewNode(op, type, Block, inputs); n.Addr = previous.Addr; Block.Nodes.Insert(Block.Nodes.IndexOf(previous) + 1, n); return n; }
    internal Node InsertAfterMark(Op op, VT type, params Node[] inputs) => InsertAfter(Mark, op, type, inputs);
    internal Node InsertBeforeMark(Op op, VT type, params Node[] inputs)
    { Node n = Function.NewNode(op, type, Block, inputs); n.Addr = Mark.Addr - 4; Block.Nodes.Insert(Block.Nodes.IndexOf(Mark), n); return n; }
    internal void AddLiveResultPhi()
    {
        Node result = InsertAfterMark(Op.Proj, VT.I64, Mark); result.Imm = CallResult.IntReturn;
        var left = new Block { Id = 1, Start = 0x207A460, End = 0x207A464 };
        var right = new Block { Id = 2, Start = 0x207A464, End = 0x207A468 };
        var join = new Block { Id = 3, Start = 0x207A468, End = 0x207A470 };
        Function.Blocks.AddRange([left, right, join]); Function.End = join.End;
        Block.Succs.AddRange([left, right]); left.Preds.Add(Block); right.Preds.Add(Block);
        left.Succs.Add(join); right.Succs.Add(join); join.Preds.AddRange([left, right]);
        Node branch = Block.Nodes[^1]; branch.Op = Op.Branch;
        Node yes = Function.NewNode(Op.Const, VT.I1, null); yes.Imm = 1; branch.In = [yes];
        foreach (Block from in new[] { left, right })
        { Node jump = Function.NewNode(Op.Jump, VT.None, from); jump.Addr = from.Start; from.Nodes.Add(jump); }
        Node phi = Function.NewNode(Op.Phi, VT.I64, join, result, Constant(0)); join.Phis.Add(phi);
        Node call = Function.NewNode(Op.Call, VT.None, join, phi); call.Addr = join.Start;
        call.Aux = new CallInfo { Target = 0x7000, Slots = [new(ArgSlotKind.IntReg, 0)] }; join.Nodes.Add(call);
        Node ret = Function.NewNode(Op.Return, VT.None, join); ret.Addr = join.Start + 4; join.Nodes.Add(ret);
    }
    internal string NativeState()
    {
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>(Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Concat(Function.Params.Values));
        while (pending.TryPop(out Node? n)) if (seen.Add(n)) foreach (Node input in n.In) pending.Push(input);
        static int Identity(object? value) => value == null ? 0 : System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(value);
        return $"{Function.Address}:{Function.End}:{Identity(Function.Regs)}|" +
            string.Join("|", Function.Params.OrderBy(p => p.Key).Select(p => $"{p.Key}:{Identity(p.Value)}")) + "|" +
            string.Join("|", Function.Blocks.Select(b =>
            $"{Identity(b)}:{b.Id}:{b.Scope}:{b.Start}:{b.End}:{string.Join(",", b.Preds.Select(Identity))}:{string.Join(",", b.Succs.Select(Identity))}:" +
            $"{string.Join(",", b.Phis.Select(n => n.Id))}:{string.Join(",", b.Nodes.Select(n => n.Id))}")) + "|" +
            string.Join("|", seen.OrderBy(n => n.Id).Select(n =>
                $"{Identity(n)}:{n.Id}:{n.Op}:{n.Type}:{n.Imm}:{n.Addr}:{n.Dead}:{Identity(n.Block)}:{string.Join(",", n.In.Select(Identity))}:{Identity(n.Aux)}:" +
                (n.Aux is CallInfo c ? $"{c.Target}:{c.Indirect}:{c.Intrinsic}:{c.NoReturn}:{string.Join(",", c.Slots)}" : n.Aux?.ToString())));
    }
    private sealed class IncomingImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal IncomingImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
