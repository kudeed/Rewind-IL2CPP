using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class ScalarFrameLifetimeCases
{
    internal const string Conflict = "a reference stored in a scalar-only stack object";

    internal static void Run()
    {
        int positive = 0, negative = 0;
        // The original 0600126E pattern has a nullable-sized value at SP+48,
        // then a reference/token pair saved after a class-init branch. Register
        // copies disappear in SSA; neither their names nor this physical offset
        // participates in the production proof.
        foreach (int bytes in new[] { 8, 16 })
        foreach (bool crossing in new[] { false, true })
        foreach (int offset in new[] { -96, -192 })
        {
            var graph = new ScalarFrameGraph(bytes, crossing, offset);
            var (beforeBuilder, before) = graph.Build();
            Program.Check(beforeBuilder.FrameConflicts.Contains(offset) && before.Problems.Contains(Conflict),
                $"scalar frame {bytes}/{crossing}/{offset}: a typed reference cannot become the old scalar fields");
            Node[] effects = graph.Effects(); ulong[] pcs = effects.Select(n => n.Addr).ToArray();
            int split = graph.Split(beforeBuilder);
            Program.Check(split > 0 && graph.Offset(graph.ReferenceStore) != graph.Offset(graph.OldStore),
                "the existing reaching-definition pass separates the incompatible lifetimes");
            Program.Check(effects.SequenceEqual(graph.Effects()) && pcs.SequenceEqual(effects.Select(n => n.Addr)),
                "all original producer/init/consumer/store/read effects and native PCs remain");
            var (_, after) = graph.Build();
            Program.Check(!after.Problems.Contains(Conflict), "the rebuilt reference has its own frame lifetime");
            Program.Check(!Program.Expressions(after).OfType<HOpaque>().Any(),
                "the actual production HIR has no unresolved native placeholder after separation");
            Program.Check(!Program.Expressions(after).OfType<HConv>().Any(c =>
                c.Operand.Type?.Key == graph.F.Payload.Sig.Key),
                "no numeric conversion camouflages the saved managed reference");
            Program.Check(Program.Expressions(after).OfType<HCall>().Count(c =>
                ReferenceEquals(c.Method, graph.Produce)) == 1,
                "the real aggregate producer is retained exactly once");
            if (crossing)
                Program.Check(Program.Expressions(after).OfType<HCall>().Count(c =>
                    ReferenceEquals(c.Method, graph.Initialize)) == 1,
                    "the conditional initialization effect is retained exactly once");
            positive++;
        }

        foreach (var (name, arrange) in new (string, Action<ScalarFrameGraph>)[]
        {
            ("zero-is-not-reference-evidence", g => g.UseConstant(0)),
            ("nonzero-integer-is-not-reference-evidence", g => g.UseConstant(17)),
            ("typed-number-is-not-reference-evidence", g => g.ReferenceStore.In[1] = g.Number),
            ("unknown-object-is-not-reference-evidence", g => g.F.PairFields[0].Type = g.F.Object.Sig),
            ("primitive-object-is-not-reference-evidence", g => g.F.PairFields[0].Type =
                g.F.Model.Sigs.Primitive(Il2CppTypeEnum.Object)),
            ("primitive-object-with-definition-is-not-reference-evidence", g => g.F.PairFields[0].Type =
                g.F.Model.Sigs.Primitive(Il2CppTypeEnum.Object, g.F.Object)),
            ("partial-register-width", g => g.ReferenceStore.In[1].Type = VT.I32),
            ("reference-containing-owner", g => g.MakeReferenceOwner()),
            ("overlapping-scalar-layout", g => g.Scalar.Fields[1].Offset = 16),
            ("native-pointer-field", g => g.Scalar.Fields[1].Type = g.F.Model.Sigs.Primitive(Il2CppTypeEnum.I))
        })
        {
            var graph = new ScalarFrameGraph(8, true, -96); arrange(graph);
            string original = graph.F.IrSnapshot();
            var (_, body) = graph.Build();
            Program.Check(!body.Problems.Contains(Conflict), name + ": no new scalar-only conflict witness");
            Program.Check(graph.F.IrSnapshot() == original, name + ": refusal does not change MIR");
            negative++;
        }

        var escaped = new ScalarFrameGraph(8, true, -96); escaped.EscapeOldAddress();
        var (escapedBuilder, escapedBody) = escaped.Build();
        Program.Check(escapedBody.Problems.Contains(Conflict), "the conflict still exists when the address escapes");
        string escapedBefore = escaped.F.IrSnapshot();
        Program.Check(escaped.Split(escapedBuilder) == 0 && escaped.F.IrSnapshot() == escapedBefore,
            "a new conflict never bypasses the existing unknown-address-escape refusal");
        negative++;

        var overlap = new ScalarFrameGraph(16, true, -96); overlap.KeepOldUpperHalf();
        var (overlapBuilder, overlapBody) = overlap.Build();
        Program.Check(overlapBody.Problems.Contains(Conflict), "partial overwrite has a real contradictory reference");
        string overlapBefore = overlap.F.IrSnapshot();
        Program.Check(overlap.Split(overlapBuilder) == 0 && overlap.F.IrSnapshot() == overlapBefore,
            "a whole read of new-low plus old-high keeps both epochs together");
        negative++;
        Console.WriteLine($"SCALAR_FRAME_LIFETIME_PASS positive={positive} negative={negative} original_hits_claimed=0");
    }
}

internal sealed class ScalarFrameGraph
{
    internal readonly Fixture F = new();
    internal readonly TypeDef Scalar, Owner;
    internal readonly MethodDef Consume, Produce, Initialize;
    internal readonly Node OldStore, ReferenceStore, UpperStore, Number;
    private readonly Node _stack;
    private readonly Block _entry, _stored;
    private readonly int _bytes, _offset;

    internal ScalarFrameGraph(int bytes, bool crossing, int offset)
    {
        _bytes = bytes; _offset = offset;
        F.PairFields[0].Type = F.Payload.Sig;
        F.PairFields[1].Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        F.Caller.Parameters = [new() { Position = 0, Name = "payload", Type = F.Payload.Sig },
            new() { Position = 1, Name = "number", Type = F.Long },
            new() { Position = 2, Name = "initialize", Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean) }];
        F.Caller.ReturnType = F.Payload.Sig;
        Scalar = ValueType(6, "SmallScalar", 8);
        Scalar.Fields = [Field(2, Scalar, "Has", F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean), 16),
            Field(3, Scalar, "Value", F.Model.Sigs.Primitive(Il2CppTypeEnum.I4), 20)];
        Owner = bytes == 8 ? Scalar : ValueType(7, "NestedScalar", 16);
        if (bytes == 16)
            Owner.Fields = [Field(4, Owner, "Low", Scalar.Sig, 16), Field(5, Owner, "High", F.Long, 24)];
        TypeSig nothing = F.Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        Consume = Method(4, "ObserveOld", 0xB100, nothing,
            [new() { Position = 0, Name = "value", Type = F.Model.Sigs.ByRef(Owner.Sig) }]);
        Produce = Method(5, "Produce", 0xB200, F.Pair.Sig,
            [new() { Position = 0, Name = "value", Type = F.Payload.Sig },
             new() { Position = 1, Name = "token", Type = F.Long }]);
        Initialize = Method(6, "Initialize", 0xB300, nothing, []);
        F.Model.Types = bytes == 8 ? [.. F.Model.Types, Scalar] : [.. F.Model.Types, Scalar, Owner];
        F.Model.Fields = bytes == 8 ? [.. F.Model.Fields, .. Scalar.Fields] :
            [.. F.Model.Fields, .. Scalar.Fields, .. Owner.Fields];
        F.Model.Methods = [.. F.Model.Methods, Consume, Produce, Initialize];
        F.Host.Methods = [F.Caller, F.Stage, Consume, Produce, Initialize];
        F.Function.Blocks.Clear(); F.Function.Params.Clear();
        _entry = NewBlock(0); _stored = crossing ? NewBlock(2) : _entry;
        _stack = Param(F.Function.Regs.StackPointer); Node payload = Param(0);
        Number = Param(1); Node condition = Param(2);
        OldStore = N(_entry, Op.Store, VT.None, Address(_entry, offset), Constant(_entry, 0));
        if (bytes == 16) N(_entry, Op.Store, VT.None, Address(_entry, offset + 8), Constant(_entry, 0));
        Call(_entry, Consume, Address(_entry, offset));
        Node producer = Call(_entry, Produce, payload, Number);
        Node low = Projection(_entry, producer, CallResult.IntReturn);
        Node high = Projection(_entry, producer, CallResult.IntReturn2);
        if (crossing)
        {
            Block slow = NewBlock(1);
            F.Function.Blocks.Remove(_stored); F.Function.Blocks.Add(_stored);
            N(_entry, Op.Branch, VT.None, condition); Link(_entry, slow); Link(_entry, _stored);
            Call(slow, Initialize); N(slow, Op.Jump, VT.None); Link(slow, _stored);
        }
        ReferenceStore = N(_stored, Op.Store, VT.None, Address(_stored, offset), low);
        UpperStore = N(_stored, Op.Store, VT.None, Address(_stored, offset + 8), high);
        UpperStore.Addr = ReferenceStore.Addr;
        Node loaded = N(_stored, Op.Load, VT.I64, Address(_stored, offset));
        N(_stored, Op.Return, VT.None, loaded);
    }

    internal (HirBuilder Builder, HMethod Body) Build()
    {
        var lifted = new LiftedMethod { Method = F.Caller, Function = F.Function,
            Abi = F.Analysis.Abi.For(F.Caller, [], []), Normalization = new NormalizeResult() };
        var builder = new HirBuilder(F.Analysis, lifted); HMethod body = builder.Build();
        for (int round = 0; round < 4 && (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined); round++)
        {
            builder = new HirBuilder(F.Analysis, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
            body = builder.Build();
        }
        return (builder, body);
    }

    internal int Split(HirBuilder builder) => StackSplitting.Run(F.Function, builder.FrameConflicts,
        (call, _) => call.Aux is CallInfo ci && ci.Target == Consume.Address ? _bytes : StackPromotion.NotTaken,
        (_, _) => false, (_, _) => true, reach: builder.ReachThrough);
    internal Node[] Effects() => F.Function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.IsEffect).ToArray();
    internal int Offset(Node store) => checked((int)store.In[0].In[1].Imm);
    internal void UseConstant(long value) => ReferenceStore.In[1] = F.Constant(_entry, value);
    internal void MakeReferenceOwner()
    {
        Scalar.Fields[0].Type = F.Payload.Sig;
        Scalar.Fields = [Scalar.Fields[0]];
    }
    internal void EscapeOldAddress()
    {
        Node ret = _stored.Terminator!;
        Node destination = F.Insert(ret, Op.Add, VT.I64, _stack, F.Constant(_stored, -320));
        Node address = F.Insert(ret, Op.Add, VT.I64, _stack, F.Constant(_stored, _offset));
        F.Insert(ret, Op.Store, VT.None, destination, address);
    }
    internal void KeepOldUpperHalf()
    {
        UpperStore.Dead = true; _stored.Nodes.Remove(UpperStore);
        Node ret = _stored.Terminator!;
        Node address = F.Insert(ret, Op.Add, VT.I64, _stack, F.Constant(_stored, _offset));
        Node observed = F.Insert(ret, Op.Call, VT.None, address);
        observed.Aux = new CallInfo { Target = Consume.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
    }
    private TypeDef ValueType(int index, string name, int bytes)
    {
        var type = new TypeDef { Index = index, Namespace = "ScalarFrameFixture", Name = name,
            Assembly = F.Host.Assembly, IsValueType = true,
            Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed, Sizes = new RawTypeSizes((uint)(16 + bytes), bytes, 0, 0) };
        type.Sig = F.Model.Sigs.TypeDef(type); type.Assembly.Types.Add(type); return type;
    }
    private static FieldDef Field(int index, TypeDef owner, string name, TypeSig type, int offset) =>
        new() { Index = index, DeclaringType = owner, Name = name, Type = type, Offset = offset, Attrs = 6 };
    private MethodDef Method(int index, string name, ulong address, TypeSig returned, ParamDef[] parameters)
    {
        var method = new MethodDef { Index = index, Name = name, DeclaringType = F.Host, Address = address,
            ReturnType = returned, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, Parameters = parameters };
        F.Model.MethodsByAddress[address] = [method]; return method;
    }
    private Block NewBlock(int id)
    {
        var block = new Block { Id = id, Start = (ulong)(0x8000 + id * 0x400), End = (ulong)(0x8400 + id * 0x400) };
        F.Function.Blocks.Add(block); F.Function.Address = 0x8000; F.Function.End = 0x9000; return block;
    }
    private Node Param(int register)
    {
        Node node = F.Function.NewNode(Op.Param, VT.I64, null); node.Imm = register;
        F.Function.Params[register] = node; return node;
    }
    private Node N(Block block, Op op, VT type, params Node[] inputs) => F.Add(block, op, type, inputs);
    private Node Constant(Block block, long value) { Node node = N(block, Op.Const, VT.I64); node.Imm = value; return node; }
    private Node Address(Block block, int offset) => N(block, Op.Add, VT.I64, _stack, Constant(block, offset));
    private Node Projection(Block block, Node call, int lane)
    {
        Node node = N(block, Op.Proj, VT.I64, call); node.Imm = lane; node.Addr = call.Addr; return node;
    }
    private Node Call(Block block, MethodDef method, params Node[] inputs)
    {
        Node node = N(block, Op.Call, VT.None, inputs);
        node.Aux = new CallInfo { Target = method.Address, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
        return node;
    }
    private static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
}
