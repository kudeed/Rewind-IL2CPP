using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using ModelType = Rewind.Model.TypeDef;

// Stage9 preparation only. These scenarios have NOT been compiled or executed.
internal static class ZeroTailStoreCases
{
    private static int _checks, _positive, _negative, _graphs;
    private static void Check(bool ok, string message)
    { if (!ok) throw new InvalidOperationException(message); _checks++; }

    internal static void Run()
    {
        void Accept(string label, ZeroTailProofFixture f)
        {
            HStmt[] statements = f.Hir.Statements.ToArray();
            Node[] native = f.Block.Nodes.ToArray();
            HExpr source = f.ReferenceWrite.Value;
            Check(f.Match(), label);
            Check(statements.SequenceEqual(f.Hir.Statements) && native.SequenceEqual(f.Block.Nodes) &&
                ReferenceEquals(source, f.ReferenceWrite.Value), label + ": observes, never rewrites");
            _positive++;
        }
        void Reject(string label, Action<ZeroTailProofFixture> change)
        {
            var f = new ZeroTailProofFixture(); change(f);
            Check(!f.Match(), label); _negative++;
        }
        foreach (string shape in new[] { "enum_bool", "enum_padding", "int_int", "int_padding", "bool_bool" })
            Accept("all original metadata tail layouts: " + shape, new(shape));
        var derived = new ZeroTailProofFixture(); derived.DerivedArgument();
        Accept("exact declared base reference accepts existing derived this assignment", derived);
        var literal = new ZeroTailProofFixture("int_padding"); literal.StringLiteral();
        Accept("existing string metadata literal is not reevaluated", literal);
        var captured = new ZeroTailProofFixture(); captured.CapturedParameter();
        Accept("same original parameter HLocal binding remains", captured);
        var pure = new ZeroTailProofFixture(); pure.Insert(new Node { Op = Op.Add, Type = VT.I64, In = [pure.Stack, pure.Constant(4)] });
        Accept("pure address arithmetic does not change field assignments", pure);
        var tail = new ZeroTailProofFixture(); tail.Call.Op = Op.TailCall; tail.ManagedVoid = true;
        Accept("void tail preserves the existing stores and return", tail);

        Reject("second lane is another reference, not scalar padding", f => f.Data.Token.Fields[1].Type = f.Data.Host.Sig);
        Reject("bool at byte12 is real: omitted assignment must reject", f => f.Hir.Statements.Remove(f.TailWrites[1]));
        Reject("bool at byte12 cannot be initialized true", f => f.TailWrites[1].Value = new HConst(true, f.Bool));
        Reject("tail enum zero cannot become nonzero", f => f.TailWrites[0].Value = new HConst(1, f.Enum.Sig));
        Reject("tail field write is not copied to a different local", f => ((HField)f.TailWrites[0].Target).Object =
            new HLocal(new HVar { Type = f.Data.Token.Sig, AddressTaken = true }) { Type = f.Data.Token.Sig });
        Reject("source opaque is not a reference witness", f => f.ReferenceWrite.Value = new HOpaque("unknown") { Type = f.Data.Host.Sig });
        Reject("source native value cannot be replaced by numeric bits", f => f.LowStore.In[1] = f.Constant(0));
        Reject("source binding must be the retained original expression", f => f.Binding = new HArg(7) { Type = f.Data.Host.Sig });
        Reject("unrelated class source cannot be retagged", f => {
            f.ReferenceWrite.Value = f.Binding = new HArg(0) { Type = f.Data.Token.BaseType };
        });
        Reject("unknown/call source cannot be introduced", f => {
            f.ReferenceWrite.Value = f.Binding = new HCall { Method = f.Data.Caller, Type = f.Data.Host.Sig };
        });
        Reject("dead private frame must retain deferred field read and null exception", f => {
            // No later read/escape of this frame. Old helper removal let DeadStores
            // delete all fields, including the sole potentially throwing HField.
            f.FieldSource();
        });
        Reject("dead private frame must retain captured field-load producer", f => {
            // The HLocal annotation does not prove its source harmless: after the
            // sole frame consumer dies, HirCleanup can remove this capture too.
            f.FieldSource();
            var captured = new HVar { Type = f.Data.Host.Sig };
            var value = new HLocal(captured) { Type = captured.Type };
            f.Hir.Statements.Insert(0, new HAssign(value, f.ReferenceWrite.Value) { Address = f.Source.Addr });
            f.Binding = f.ReferenceWrite.Value = new HLocal(captured) { Type = captured.Type };
        });
        Reject("tail native word is exactly zero", f => f.ZeroStore.In[1].Imm = 1);
        Reject("four-byte native zero does not cover bool and remaining bytes", f => f.ZeroStore.In[1].Type = VT.I32);
        Reject("tail cannot overlap first reference word", f => f.ZeroStore.In[0] = f.At(-64));
        Reject("tail store cannot extend into another value", f => f.ZeroStore.In[0] = f.At(-48));
        Reject("original pair stores have one native instruction identity", f => f.ZeroStore.Addr += 4);
        Reject("annotated store is not an ordinary STP word", f => f.LowStore.Aux = new object());
        Reject("reference store cannot disappear", f => f.Block.Nodes.Remove(f.LowStore));
        Reject("cross-block native store is not adjacent", f => f.ZeroStore.Block = f.Other);
        Reject("intervening native call is not skipped", f => f.Insert(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo() }));
        Reject("intervening native read is not skipped", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(-64)] }));
        Reject("intervening branch is not skipped", f => f.Insert(new Node { Op = Op.Branch }));
        Reject("intervening HIR effect is not skipped", f => f.Hir.Statements.Insert(1, new HEval(new HOpaque("keep"))));
        Reject("wrong marked word is held", f => f.Call.In[0] = f.At(-56));
        Reject("helper argument must be original x0 only", f => ((CallInfo)f.Call.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("indirect helper is not the identified contract", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("nonvoid tail cannot lose a return", f => f.Call.Op = Op.TailCall);
        Reject("physical helper result used elsewhere is retained", f => {
            var projection = new Node { Op = Op.Proj, Type = VT.I64, In = [f.Call], Block = f.Other, Imm = CallResult.IntReturn2 };
            f.Other.Nodes.Add(projection); f.Used.Add(projection);
        });
        Reject("32-bit model cannot reuse 64-bit reference evidence", f => f.PointerSize = 4);
        Reject("slot above the owned frame is outside scope", f => f.FrameOffset = 0);
        Reject("addressable exact owner is required", f => f.Owner.Variable.AddressTaken = false);
        Reject("explicit or union layout is not accepted", f => f.Data.Token.Flags =
            (f.Data.Token.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout);
        Reject("unknown raw instance size cannot supply padding proof", f => f.Data.Token.Sizes = new RawTypeSizes(0, -1, 0, 0));
        Reject("cached layout cannot hide changed field offset", f => { _ = f.Layouts.Of(f.Data.Token.Sig); f.Data.Token.Fields[2].Offset = 29; });
        Reject("cached layout cannot hide new overlapping field", f => { _ = f.Layouts.Of(f.Data.Token.Sig);
            f.Data.Token.Fields = [.. f.Data.Token.Fields, new FieldDef { DeclaringType = f.Data.Token, Type = f.Bool, Offset = 28, Attrs = 6 }];
        });
        Reject("cached layout cannot hide packing change", f => { _ = f.Layouts.Of(f.Data.Token.Sig); f.Data.Token.PackingSize = 4; });
        Reject("enum underlying width must remain original32", f => f.Enum.EnumUnderlyingType = f.Data.Long);

        var graph = new ZeroTailGraphFixture(); HMethod body = graph.Build(); _graphs++;
        Check(!body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)), "production helper gate observes complete reference+zero pair");
        var calls = new List<HCall>(); var assignments = new List<HAssign>();
        foreach (HBlock block in body.Blocks)
            foreach (HStmt statement in block.Statements)
            {
                if (statement is HAssign assignment) assignments.Add(assignment);
                FinallyFolding.Visit(statement, e => { if (e is HCall call) calls.Add(call); });
            }
        Check(calls.Count(c => ReferenceEquals(c.Method, graph.Sentinel)) == 1 &&
            calls.Count(c => ReferenceEquals(c.Method, graph.Send)) == 1,
            "original required calls remain once, before and after local initialization");
        Check(calls.FindIndex(c => ReferenceEquals(c.Method, graph.Sentinel)) <
            calls.FindIndex(c => ReferenceEquals(c.Method, graph.Send)), "producer/class-init-like required effect order is unchanged");
        Check(assignments.Any(a => a.Target is HField field && ReferenceEquals(field.Field, graph.Data.Data.Token.Fields[2]) &&
            a.Value is HConst { Value: false }), "real bool at byte12 is explicitly zeroed in production lowering");
        foreach (var variant in new[] { "unproved_helper", "wrong_mark", "alias", "nonzero_tail" })
        {
            var bad = new ZeroTailGraphFixture(variant); _graphs++;
            Check(bad.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "production rejection: " + variant);
        }
        Console.WriteLine($"ZERO_TAIL_STORE_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative} graphs={_graphs}");
    }
}

internal sealed class ZeroTailProofFixture
{
    internal readonly SingleReferenceMetadata Data = new();
    internal readonly ModelType Enum;
    internal readonly TypeSig Bool;
    internal readonly LayoutCalculator Layouts;
    internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
    internal readonly Block Block = new(), Other = new();
    internal readonly HBlock Hir = new();
    internal readonly HLocal Owner;
    internal readonly HAssign ReferenceWrite;
    internal readonly HAssign[] TailWrites;
    internal Node Source;
    internal HExpr Binding;
    internal readonly Node LowStore, ZeroStore, Call;
    internal readonly HashSet<Node> Used = [];
    internal bool ManagedVoid;
    internal int PointerSize = 8, FrameOffset = -64;

    internal ZeroTailProofFixture(string shape = "enum_bool")
    {
        Bool = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        Enum = new ModelType { Index = Data.Model.Types.Length, Name = "TailEnum", Assembly = Data.Host.Assembly,
            IsValueType = true, IsEnum = true, Flags = 0x109, BaseType = Data.Token.BaseType, EnumUnderlyingType = Data.Int,
            Sizes = new RawTypeSizes(20, 4, 0, 0) };
        Enum.Sig = Data.Model.Sigs.TypeDef(Enum);
        Enum.Fields = [new FieldDef { Index = 91, DeclaringType = Enum, Name = "value__", Type = Data.Int, Offset = 16, Attrs = 6 }];
        Data.Model.Types = [.. Data.Model.Types, Enum];
        bool strings = shape.StartsWith("int", StringComparison.Ordinal) || shape == "bool_bool";
        TypeSig reference = strings ? Data.Model.Sigs.Primitive(Il2CppTypeEnum.String) : Data.Host.Sig;
        var tails = shape switch
        {
            "enum_bool" => new[] { (Enum.Sig, 8), (Bool, 12) },
            "enum_padding" => new[] { (Enum.Sig, 8) },
            "int_int" => new[] { (Data.Int, 8), (Data.Int, 12) },
            "int_padding" => new[] { (Data.Int, 8) },
            "bool_bool" => new[] { (Bool, 8), (Bool, 9) },
            _ => throw new ArgumentException(shape),
        };
        Data.Token.Sizes = new RawTypeSizes(32, strings ? 16 : -1, 0, 0);
        Data.Token.Fields = [new FieldDef { Index = 80, DeclaringType = Data.Token, Name = "Reference", Type = reference, Offset = 16, Attrs = 6 },
            .. tails.Select((t, i) => new FieldDef { Index = 81 + i, DeclaringType = Data.Token, Name = "Tail" + i, Type = t.Item1, Offset = 16 + t.Item2, Attrs = 6 })];
        Data.Model.Fields = [.. Data.Token.Fields, .. Enum.Fields];
        Layouts = new LayoutCalculator(Data.Model);
        Owner = new HLocal(new HVar { Type = Data.Token.Sig, AddressTaken = true }) { Type = Data.Token.Sig };
        Source = new Node { Op = Op.Param, Type = VT.I64, Imm = 0 };
        Binding = new HArg(0) { Type = reference };
        HField Target(FieldDef field) => new() { Object = new HLocal(Owner.Variable) { Type = Data.Token.Sig },
            Field = field, Type = field.Type, DeclaringType = Data.Token.Sig };
        ReferenceWrite = new HAssign(Target(Data.Token.Fields[0]), Binding) { Address = 0x1010 };
        TailWrites = Data.Token.Fields.Skip(1).Select(field => new HAssign(Target(field),
            new HConst(ReferenceEquals(field.Type, Bool) ? (object)false : 0, field.Type)) { Address = 0x1010 }).ToArray();
        Hir.Statements.Add(ReferenceWrite); Hir.Statements.AddRange(TailWrites);
        LowStore = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1010, In = [At(-64), Source] };
        ZeroStore = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1010, In = [At(-56), Constant(0)] };
        Call = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1014, In = [At(-64)],
            Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.AddRange([LowStore, ZeroStore, Call]);
    }
    internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    internal Node At(long at) => new() { Op = Op.Add, Type = VT.I64, In = [Stack, Constant(at)] };
    internal void Insert(Node n) { n.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), n); }
    internal void DerivedArgument()
    {
        var child = new ModelType { Index = Data.Model.Types.Length, Name = "Derived", Assembly = Data.Host.Assembly,
            Flags = 1, BaseType = Data.Host.Sig };
        child.Sig = Data.Model.Sigs.TypeDef(child); Data.Model.Types = [.. Data.Model.Types, child];
        Binding = ReferenceWrite.Value = new HArg(-1) { Type = child.Sig };
    }
    internal void StringLiteral()
    {
        Source.Op = Op.SlotValue; Binding = ReferenceWrite.Value = new HConst("original source", Data.Token.Fields[0].Type);
    }
    internal void CapturedParameter()
    {
        var variable = new HVar { Type = Data.Host.Sig };
        Binding = ReferenceWrite.Value = new HLocal(variable) { Type = variable.Type };
        Hir.Statements.Insert(0, new HAssign(new HLocal(variable) { Type = variable.Type }, new HArg(0) { Type = variable.Type }) { Address = 0x1000 });
    }
    internal void FieldSource()
    {
        var field = new FieldDef { Index = 92, DeclaringType = Data.Host, Name = "ExistingReference",
            Type = Data.Host.Sig, Offset = 16, Attrs = 6 };
        Data.Host.Fields = [field];
        var owner = new HArg(-1) { Type = Data.Host.Sig };
        Binding = ReferenceWrite.Value = new HField { Field = field, Object = owner, DeclaringType = Data.Host.Sig, Type = field.Type };
        Source = new Node { Op = Op.Load, Type = VT.I64, Block = Block, Addr = 0x1008,
            In = [new Node { Op = Op.Add, Type = VT.I64, In = [new Node { Op = Op.Param, Type = VT.I64 }, Constant(16)] }] };
        LowStore.In[1] = Source; Block.Nodes.Insert(0, Source);
    }
    internal bool Match()
    {
        var evidence = new ManagedZeroTailStoreBarrierProof.Evidence(LowStore, ZeroStore, ReferenceWrite, TailWrites,
            Binding, Owner, Stack, FrameOffset, Layouts, [Block, Other], PointerSize);
        return ManagedZeroTailStoreBarrierProof.CanElide(evidence, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
    }
}

internal sealed class ZeroTailGraphFixture
{
    internal readonly ZeroTailProofFixture Data = new();
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodDef Caller, Sentinel, Send;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
    internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
    internal readonly Dictionary<int, TypeSig> FrameTypes = [];

    internal ZeroTailGraphFixture(string variant = "")
    {
        var model = Data.Data.Model; var host = Data.Data.Host;
        TypeSig @void = model.Sigs.Primitive(Il2CppTypeEnum.Void);
        Caller = new MethodDef { Index = 1, Name = "InitializeAndSend", DeclaringType = host,
            Flags = MethodDef.Static | 6, ReturnType = @void,
            Parameters = [new ParamDef { Position = 0, Name = "source", Type = host.Sig }] };
        Sentinel = new MethodDef { Index = 2, Name = "ExistingRequiredEffect", DeclaringType = host,
            Flags = MethodDef.Static | 6, ReturnType = @void, Parameters = [] };
        Send = new MethodDef { Index = 3, Name = "ConsumeOriginalEvent", DeclaringType = host,
            Flags = MethodDef.Static | 6, ReturnType = @void,
            Parameters = [new ParamDef { Position = 0, Name = "message", Type = Data.Data.Token.Sig }] };
        model.Methods = host.Methods = [Caller, Sentinel, Send];
        model.MethodsByAddress.Add(0x2000, [Sentinel]); model.MethodsByAddress.Add(0x3000, [Send]);
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing complete mark-only contract")
            { ManagedStoreBarrierOnly = variant != "unproved_helper", Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(model, helpers); Function.Blocks.Add(Block);
        FrameTypes[-64] = Data.Data.Token.Sig;
        if (variant == "alias") FrameTypes[-56] = Data.Data.Long;
        Node Param(int register)
        { Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n; }
        Node stack = Param(31), source = Param(0);
        Node Constant(long value)
        { Node n = Function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
        Node Add(Op op, VT type, params Node[] inputs)
        { Node n = Function.NewNode(op, type, Block, inputs); n.Addr = 0x1000 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(n); return n; }
        Node info = Constant(0), lowAt = Add(Op.Add, VT.I64, stack, Constant(-64)), highAt = Add(Op.Add, VT.I64, stack, Constant(-56));
        Node sentinel = Add(Op.Call, VT.None, info);
        sentinel.Aux = new CallInfo { Target = 0x2000, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node lowStore = Add(Op.Store, VT.None, lowAt, source);
        Node highStore = Add(Op.Store, VT.None, highAt, Constant(variant == "nonzero_tail" ? 1 : 0));
        lowStore.Addr = highStore.Addr = 0x1010;
        Node barrier = Add(Op.Call, VT.None, variant == "wrong_mark" ? highAt : lowAt);
        barrier.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node lowRead = Add(Op.Load, VT.I64, lowAt), highRead = Add(Op.Load, VT.I64, highAt);
        Node send = Add(Op.Call, VT.None, lowRead, highRead, info);
        send.Aux = new CallInfo { Target = 0x3000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        Add(Op.Return, VT.None);
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
        knownFrameTypes: FrameTypes).Build();
}
