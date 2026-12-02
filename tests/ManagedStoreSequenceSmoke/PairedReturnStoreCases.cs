using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using ModelType = Rewind.Model.TypeDef;

// Source-only B18 fixtures. The batch owner runs them with the other frozen cases.
internal static class PairedReturnStoreCases
{
    private static int _checks, _positive, _negative, _graphs;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(string label, PairedReturnStoreProofFixture f)
        {
            HStmt[] statements = f.Hir.Statements.ToArray(); Node[] native = f.Block.Nodes.ToArray();
            Check(f.Match(), label);
            Check(statements.SequenceEqual(f.Hir.Statements) && native.SequenceEqual(f.Block.Nodes),
                label + " observes the existing producer and stores without mutation");
            _positive++;
        }
        void Reject(string label, Action<PairedReturnStoreProofFixture> change)
        {
            var f = new PairedReturnStoreProofFixture(); change(f);
            Check(!f.Match(), label); _negative++;
        }
        Accept("complete call result in two retained typed stores", new());
        Accept("nested closed inline owner", new(nested: true));
        var conversions = new PairedReturnStoreProofFixture();
        conversions.HighWrite.Value = new HConv(HConvKind.I2,
            new HConv(HConvKind.U8, conversions.HighWrite.Value) { Type = conversions.Data.Long })
            { Type = conversions.Short };
        Accept("payload conversions retain all sixteen bits", conversions);
        var arithmetic = new PairedReturnStoreProofFixture();
        arithmetic.Insert(new Node { Op = Op.Add, Type = VT.I64, In = [arithmetic.Stack, arithmetic.Constant(8)] });
        Accept("pure address arithmetic between store and mark", arithmetic);
        var tail = new PairedReturnStoreProofFixture(); tail.Call.Op = Op.TailCall; tail.ManagedVoid = true;
        Accept("void managed tail after the complete store", tail);
        Reject("nonvoid tail cannot lose a return", f => f.Call.Op = Op.TailCall);
        Reject("unknown producer ABI", f => f.Abi.Known = false);
        Reject("producer ABI does not return the complete pair", f => f.Abi.Return = ReturnKind.Integer);
        Reject("producer ABI return size is exact", f => f.Abi.ReturnSize = 8);
        Reject("producer ABI return type is exact", f => f.Abi.ReturnType = f.Data.Long);
        Reject("declared producer return is exact", f => f.Data.Caller.ReturnType = f.Data.Long);
        Reject("opaque producer cannot witness a managed result", f => f.Produced.Value = new HOpaque("unknown") { Type = f.Data.Token.Sig });
        Reject("producer invocation type is exact", f => f.Invocation.Type = f.Data.Long);
        Reject("producer snapshot type is declared", f => f.Snapshot.Type = f.Data.Long);
        Reject("producer snapshot remains addressable", f => f.Snapshot.AddressTaken = false);
        Reject("producer snapshot assignment cannot be removed", f => f.Hir.Statements.Remove(f.Produced));
        Reject("producer snapshot cannot move after the stores", f => f.Hir.Statements.Reverse());
        Reject("producer instruction remains alive", f => f.Producer.Dead = true);
        Reject("producer belongs to the same native block", f => f.Producer.Block = f.Other);
        Reject("producer call must retain its native node", f => f.Block.Nodes.Remove(f.Producer));
        Reject("different source call in high register", f => f.High.In[0] = new Node { Op = Op.Call, Block = f.Block });
        Reject("physical return lane cannot be swapped", f => f.High.Imm = CallResult.IntReturn);
        Reject("partial source register is not complete", f => f.Low.Type = VT.I32);
        Reject("source projection is alive", f => f.High.Dead = true);
        Reject("source cannot become an untyped integer", f => f.LowStore.In[1] = f.Constant(0));
        Reject("all native stores remain alive", f => f.LowStore.Dead = true);
        Reject("both stores remain in the original block", f => f.HighStore.Block = f.Other);
        Reject("annotated store is outside the proof", f => f.LowStore.Aux = new object());
        Reject("high store covers the other exact eight bytes", f => f.HighStore.In[0] = f.At(-48));
        Reject("mark is the reference slot rather than payload", f => f.Call.In[0] = f.At(-56));
        Reject("same offset on an unrelated stack root", f => f.Call.In[0] = new Node
            { Op = Op.Add, Type = VT.I64, In = [new Node { Op = Op.Param, Type = VT.I64 }, f.Constant(-64)] });
        Reject("barrier must be one x0 argument", f => ((CallInfo)f.Call.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 1)));
        Reject("barrier argument register is exact", f => ((CallInfo)f.Call.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("indirect call is not the identified helper", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("intrinsic helper variant is not consumed", f => ((CallInfo)f.Call.Aux!).Intrinsic = "different");
        Reject("used physical return in the same block is retained", f => f.Projection(false));
        Reject("used physical return in a different block is retained", f => f.Projection(true));
        Reject("intervening memory read", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(-64)] }));
        Reject("intervening native call", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x3000 } }));
        Reject("intervening native store", f => f.Insert(new Node { Op = Op.Store, In = [f.At(-80), f.Constant(0)] }));
        Reject("intervening control flow", f => f.Insert(new Node { Op = Op.Jump }));
        Reject("intervening HIR effect", f => f.Hir.Statements.Insert(2, new HEval(new HOpaque("effect"))));
        Reject("retained low write cannot be replaced", f => f.Hir.Statements[1] = new HAssign(f.LowWrite.Target, f.LowWrite.Value));
        Reject("retained high write cannot be removed", f => f.Hir.Statements.Remove(f.HighWrite));
        Reject("source field must be from the captured result", f => ((HField)f.LowWrite.Value).Object = f.Owner);
        Reject("reference cannot be supplied by a typed opaque", f => f.LowWrite.Value = new HOpaque("source") { Type = f.Data.Object });
        Reject("reference source cannot be invented null", f => f.LowWrite.Value = new HConst(null, f.Data.Object));
        Reject("payload cannot truncate to eight bits", f => f.HighWrite.Value = new HConv(HConvKind.U1, f.HighWrite.Value) { Type = f.Short });
        Reject("payload cannot perform new arithmetic", f => f.HighWrite.Value = new HBinary(HBinaryOp.Add,
            f.HighWrite.Value, new HConst(1, f.Short)) { Type = f.Short });
        Reject("target field type is exact", f => ((HField)f.LowWrite.Target).Type = f.Data.Long);
        Reject("target field owner annotation is exact", f => ((HField)f.LowWrite.Target).DeclaringType = f.Data.State.Sig);
        Reject("typed target cannot hide a different local declaration", f => f.Owner.Variable.Type = f.Data.Long);
        Reject("target storage must be addressable", f => f.Owner.Variable.AddressTaken = false);
        Reject("target parent type cannot be a reused incompatible aggregate", f => f.Container.Type = f.Data.State.Sig);
        Reject("both target writes need the same inline owner", f => ((HField)f.HighWrite.Target).Object = new HLocal(f.Snapshot) { Type = f.Data.Token.Sig });
        Reject("metadata reference leaf offset is exact", f => f.Data.Token.Fields[0].Offset += 8);
        Reject("metadata payload leaf offset is exact", f => f.Data.Token.Fields[1].Offset += 2);
        Reject("reference metadata membership is required", f => f.Data.Token.Fields = [f.Data.Token.Fields[1]]);
        Reject("explicit aggregate layouts are excluded", f => f.Data.Token.Flags =
            (f.Data.Token.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout);
        Reject("explicit frame owner layouts are excluded", f => f.Data.State.Flags =
            (f.Data.State.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout);
        Reject("numeric leaf is not a managed reference", f => f.Data.Token.Fields[0].Type = f.Data.Long);
        Reject("payload type must retain the complete sixteen bits", f => f.Data.Token.Fields[1].Type = f.Data.Int);

        var graph = new PairedReturnStoreGraphFixture(); HMethod body = graph.Build(); _graphs++;
        Check(!body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "HirBuilder consumes only the witnessed mark: " + string.Join("; ", body.Problems));
        var unproved = new PairedReturnStoreGraphFixture(proved: false); _graphs++;
        Check(unproved.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "helper without its original complete mark-only contract remains opaque");
        var wrongSlot = new PairedReturnStoreGraphFixture(wrongSlot: true); _graphs++;
        Check(wrongSlot.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "scalar payload mark remains opaque in the production builder");
        var overlap = new PairedReturnStoreGraphFixture(ambiguousFrame: true); _graphs++;
        Check(overlap.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "overlapping typed frame owners remain opaque regardless of FrameObjectAt order");
        Console.WriteLine($"MANAGED_PAIRED_RETURN_STORE_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs}");
    }
}

internal sealed class PairedReturnStoreProofFixture
{
    internal readonly SingleReferenceMetadata Data = new();
    internal readonly TypeSig Short;
    internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
    internal readonly Block Block = new(), Other = new();
    internal readonly HBlock Hir = new();
    internal readonly HVar Snapshot;
    internal readonly HLocal Owner;
    internal readonly HExpr Container;
    internal readonly HCall Invocation;
    internal readonly HAssign Produced, LowWrite, HighWrite;
    internal readonly Node Producer, Low, High, LowStore, HighStore, Call;
    internal readonly MethodAbi Abi;
    internal readonly HashSet<Node> Used = [];
    internal bool ManagedVoid;

    internal PairedReturnStoreProofFixture(bool nested = false)
    {
        Short = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        Data.Token.Fields = [new FieldDef { Index = 20, DeclaringType = Data.Token, Name = "Reference", Type = Data.Object, Offset = 16, Attrs = 6 },
            new FieldDef { Index = 21, DeclaringType = Data.Token, Name = "Payload", Type = Short, Offset = 24, Attrs = 6 }];
        Data.State.Fields = [new FieldDef { Index = 22, DeclaringType = Data.State, Name = "Stored", Offset = 16,
            Type = nested ? Data.Wrapper.Sig : Data.Token.Sig, Attrs = 6 }];
        Data.Caller.Flags = MethodDef.Static | 6; Data.Caller.Parameters = [];
        Data.Model.Fields = [.. Data.State.Fields, .. Data.Token.Fields, .. Data.Wrapper.Fields];
        Abi = new ProgramAnalysis(Data.Model, new Helpers()).Abi.For(Data.Caller, [], []);
        Snapshot = new HVar { Type = Data.Token.Sig, AddressTaken = true };
        Invocation = new HCall { Method = Data.Caller, Type = Data.Token.Sig };
        Produced = new HAssign(new HLocal(Snapshot) { Type = Data.Token.Sig }, Invocation) { Address = 0x1000 };
        Owner = new HLocal(new HVar { Type = Data.State.Sig, AddressTaken = true }) { Type = Data.State.Sig };
        Container = new HField { Object = Owner, Field = Data.State.Fields[0], DeclaringType = Data.State.Sig, Type = Data.State.Fields[0].Type };
        if (nested) Container = new HField { Object = Container, Field = Data.Wrapper.Fields[0], DeclaringType = Data.Wrapper.Sig, Type = Data.Token.Sig };
        HField Source(int index) => new() { Object = new HLocal(Snapshot) { Type = Data.Token.Sig }, Field = Data.Token.Fields[index],
            DeclaringType = Data.Token.Sig, Type = Data.Token.Fields[index].Type };
        HField Target(int index) => new() { Object = Container, Field = Data.Token.Fields[index],
            DeclaringType = Data.Token.Sig, Type = Data.Token.Fields[index].Type };
        LowWrite = new HAssign(Target(0), Source(0)) { Address = 0x1004 };
        HighWrite = new HAssign(Target(1), Source(1)) { Address = 0x1004 };
        Hir.Statements.AddRange([Produced, LowWrite, HighWrite]);
        Producer = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1000, Aux = new CallInfo { Target = 0x2000 } };
        Low = new Node { Op = Op.Proj, Type = VT.I64, Block = Block, In = [Producer], Imm = CallResult.IntReturn };
        High = new Node { Op = Op.Proj, Type = VT.I64, Block = Block, In = [Producer], Imm = CallResult.IntReturn2 };
        LowStore = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1004, In = [At(-64), Low] };
        HighStore = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1004, In = [At(-56), High] };
        Call = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x100C, In = [At(-64)],
            Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.AddRange([Producer, Low, High, LowStore, HighStore, Call]);
    }
    internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    internal Node At(long offset) => new() { Op = Op.Add, Type = VT.I64, In = [Stack, Constant(offset)] };
    internal void Insert(Node n) { n.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), n); }
    internal void Projection(bool elsewhere)
    {
        Block b = elsewhere ? Other : Block;
        var n = new Node { Op = Op.Proj, Type = VT.I64, Block = b, In = [Call], Imm = CallResult.IntReturn };
        b.Nodes.Add(n); Used.Add(n);
    }
    internal bool Match()
    {
        var proof = new ManagedPairedReturnStoreBarrierProof.Evidence(Producer, Produced, Invocation, Snapshot,
            Data.Token.Sig, Abi, LowStore, HighStore, LowWrite, HighWrite, Owner, Stack, -64,
            new LayoutCalculator(Data.Model), Data.Model.Sigs, [Block, Other]);
        return ManagedPairedReturnStoreBarrierProof.FindStores(Call, out Node? low, out Node? high) &&
            ReferenceEquals(low, LowStore) && ReferenceEquals(high, HighStore) &&
            ManagedPairedReturnStoreBarrierProof.CanElide(proof, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
    }
}

internal sealed class PairedReturnStoreGraphFixture
{
    internal readonly PairedReturnStoreProofFixture Data = new();
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodDef Caller;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
    internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
    internal readonly Dictionary<int, TypeSig> FrameTypes = [];
    internal PairedReturnStoreGraphFixture(bool proved = true, bool wrongSlot = false, bool ambiguousFrame = false)
    {
        FrameTypes[-64] = Data.Data.State.Sig;
        if (ambiguousFrame) FrameTypes[-56] = Data.Data.Long;
        Caller = new MethodDef { Index = 1, DeclaringType = Data.Data.Host, Name = "RoundTrip", Flags = MethodDef.Static | 6,
            ReturnType = Data.Data.Token.Sig, Parameters = [] };
        Data.Data.Model.Methods = [Data.Data.Caller, Caller]; Data.Data.Host.Methods = [Data.Data.Caller, Caller];
        Data.Data.Model.MethodsByAddress.Add(0x2000, [Data.Data.Caller]);
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing full mark-only contract")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Data.Data.Model, helpers); Function.Blocks.Add(Block);
        Node stack = Function.NewNode(Op.Param, VT.I64, null); stack.Imm = 31; Function.Params[31] = stack;
        Node Add(Op op, VT type, params Node[] inputs)
        { Node n = Function.NewNode(op, type, Block, inputs); n.Addr = 0x1000 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(n); return n; }
        Node At(int offset)
        { Node n = Function.NewNode(Op.Const, VT.I64, null); n.Imm = offset; return Add(Op.Add, VT.I64, stack, n); }
        Node methodInfo = Function.NewNode(Op.Const, VT.I64, null); methodInfo.Imm = 0;
        Node producer = Add(Op.Call, VT.None, methodInfo);
        producer.Aux = new CallInfo { Target = 0x2000, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node low = Add(Op.Proj, VT.I64, producer); low.Imm = CallResult.IntReturn;
        Node high = Add(Op.Proj, VT.I64, producer); high.Imm = CallResult.IntReturn2;
        Node toLow = At(-64), toHigh = At(-56);
        Add(Op.Store, VT.None, toLow, low); Add(Op.Store, VT.None, toHigh, high);
        Node call = Add(Op.Call, VT.None, wrongSlot ? toHigh : toLow);
        call.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node readLow = Add(Op.Load, VT.I64, toLow), readHigh = Add(Op.Load, VT.I64, toHigh);
        Add(Op.Return, VT.None, readLow, readHigh);
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
        knownFrameTypes: FrameTypes).Build();
}
