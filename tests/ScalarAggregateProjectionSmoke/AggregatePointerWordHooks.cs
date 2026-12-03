using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class AggregatePointerWordHooks
{
    private static int checks;
    private static int nextType = 29000;
    private static void Require(bool ok, string label)
    {
        checks++;
        if (!ok) throw new InvalidOperationException(label);
    }

    internal static void Run(Il2CppModel model, ProgramAnalysis program)
    {
        checks = 0;
        TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
        TypeSig pointer = model.Sigs.Pointer(model.Sigs.Primitive(Il2CppTypeEnum.Void));
        var assembly = new AssemblyModel { Name = "AggregatePointerWordFixture" };
        var pair = Pair(model, assembly, pointer, i8, high: false);
        FieldDef buffer = pair.Fields[0];
        using (var context = new BuilderHooks.Context(model, program, pair.Sig,
            [new FieldSlot(buffer, pointer, 0, 8), new FieldSlot(pair.Fields[1], i8, 8, 8)]))
        {
            HExpr source = new HField { Object = new HArg(0) { Type = pair.Sig },
                Field = buffer, DeclaringType = pair.Sig, Type = pointer };
            var word = new Node { Id = 1, Op = Op.Param, Type = VT.I64 };
            var semantic = new SParts([new Part(0, 8, source)], 8);
            context.Semantics[word] = semantic;
            Require(BuilderHooks.Invoke(context.Builder, "AggregateReferenceAddressBase", word, semantic)
                is SVal { Expr: var typed } && ReferenceEquals(typed, source), "whole pointer word retains exact producer");
            Require(ReferenceEquals(BuilderHooks.Invoke(context.Builder, "Value", word), source),
                "value path retains pointer type");

            var zero = new Node { Id = 2, Op = Op.Const, Type = VT.I64, Imm = 0 };
            foreach (VT width in new[] { VT.I32, VT.I64 })
            {
                var load = new Node { Id = 3, Op = Op.Load, Type = width, In = [word], Addr = 0x1040 };
                var loaded = (SVal)BuilderHooks.Invoke(context.Builder, "LoadSem", load)!;
                Require(loaded.Expr is HDeref { Pointer: var address, Type: PrimitiveSig element } &&
                    ReferenceEquals(address, source) &&
                    element.Element == (width == VT.I32 ? Il2CppTypeEnum.I4 : Il2CppTypeEnum.I8),
                    "void pointer preserves actual native scalar load width");
            }
            var nativeLoad = new Node { Id = 4, Op = Op.Load, Type = VT.I64, In = [zero], Addr = 0x1080 };
            var captured = (Sem)BuilderHooks.Invoke(context.Builder, "MaterializeParts", semantic, nativeLoad)!;
            context.Semantics[nativeLoad] = captured;
            int statements = context.Block.Statements.Count;
            HExpr saved = (HExpr)BuilderHooks.Invoke(context.Builder, "Value", nativeLoad)!;
            Require(saved is HLocal { Type: PointerSig { ElementType.IsVoid: true } } &&
                context.Block.Statements.Count == statements, "captured pointer is not reread");
            Require(BuilderHooks.Invoke(context.Builder, "AggregateReferenceAddressBase", nativeLoad, captured)
                is SVal { Expr: var same } && ReferenceEquals(saved, same), "address and value share pointer snapshot");

            void Reject(string name, Node node, SParts parts) =>
                Require(ReferenceEquals(BuilderHooks.Invoke(context.Builder, "AggregateReferenceAddressBase", node, parts), parts), name);
            Reject("partial pointer", word, new SParts([new Part(0, 4, source)], 8));
            Reject("nonzero leaf offset", word, new SParts([new Part(4, 8, source)], 8));
            Reject("padded word", word, new SParts([new Part(0, 8, source)], 16));
            Reject("mixed word", word, new SParts([new Part(0, 4, source), new Part(4, 4, new HConst(0, i4))], 8));
            Reject("integer is not a pointer", word, new SParts([new Part(0, 8, new HConst(1L, i8))], 8));
            TypeSig open = model.Sigs.Pointer(new GenericParamSig(new GenericParam { Name = "T", Position = 0 }));
            Reject("open pointer element", word, new SParts([new Part(0, 8, new HArg(0) { Type = open })], 8));
            Reject("managed byref not broadened", word, new SParts([new Part(0, 8, new HArg(0) { Type = model.Sigs.ByRef(i4) })], 8));
            Reject("wrong register bank", new Node { Type = VT.F64 }, semantic);
            Reject("narrow carrier", new Node { Type = VT.I32 }, semantic);
            Reject("dead carrier", new Node { Type = VT.I64, Dead = true }, semantic);
        }

        foreach (bool high in new[] { false, true })
        foreach (bool nested in new[] { false, true })
        foreach (VT width in new[] { VT.I32, VT.I64 })
            Build(model, program, assembly, pointer, i8, high, nested, width);
        Console.WriteLine($"AGGREGATE_POINTER_WORD_V13_PASS checks={checks} builder_cases=8");
    }

    private static TypeDef Pair(Il2CppModel model, AssemblyModel assembly, TypeSig pointer, TypeSig i8, bool high)
    {
        var pair = new TypeDef { Index = ++nextType, Namespace = "Fixture", Name = "PointerPair" + nextType,
            Assembly = assembly, Flags = 1 | TypeDef.SequentialLayout, IsValueType = true,
            Sizes = new RawTypeSizes(32, 16, 0, 0) };
        pair.Sig = model.Sigs.TypeDef(pair);
        pair.Fields = [
            new FieldDef { DeclaringType = pair, Name = "Buffer", Type = pointer, Attrs = 6, Offset = high ? 24 : 16 },
            new FieldDef { DeclaringType = pair, Name = "Length", Type = i8, Attrs = 6, Offset = high ? 16 : 24 },
        ];
        return pair;
    }

    private static void Build(Il2CppModel model, ProgramAnalysis program, AssemblyModel assembly,
        TypeSig pointer, TypeSig i8, bool high, bool nested, VT width)
    {
        TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeDef pair = Pair(model, assembly, pointer, i8, high);
        TypeSig parameter = pair.Sig;
        if (nested)
        {
            var outer = new TypeDef { Index = ++nextType, Namespace = "Fixture", Name = "Outer" + nextType,
                Assembly = assembly, Flags = 1 | TypeDef.SequentialLayout, IsValueType = true,
                Sizes = new RawTypeSizes(32, 16, 0, 0) };
            outer.Sig = model.Sigs.TypeDef(outer);
            outer.Fields = [new FieldDef { DeclaringType = outer, Name = "Inner", Type = pair.Sig, Attrs = 6, Offset = 16 }];
            parameter = outer.Sig;
        }
        var host = new TypeDef { Index = ++nextType, Name = "Host" + nextType, Assembly = assembly, Flags = 1 };
        host.Sig = model.Sigs.TypeDef(host);
        var method = new MethodDef { DeclaringType = host, Name = "Probe", Flags = MethodDef.Static | 6,
            ReturnType = width == VT.I32 ? i4 : i8,
            Parameters = [new ParamDef { Position = 0, Type = parameter }, new ParamDef { Position = 1, Type = i4 }] };
        var block = new Block { Id = 0, Start = 0x1000, End = 0x1080 };
        var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
        for (int i = 0; i < 3; i++)
        {
            Node arg = fn.NewNode(Op.Param, VT.I64, null); arg.Imm = i; fn.Params[i] = arg;
        }
        Node At(Op op, VT type, params Node[] inputs)
        {
            Node node = fn.NewNode(op, type, block, inputs);
            node.Addr = block.Start + (ulong)block.Nodes.Count * 4; block.Nodes.Add(node); return node;
        }
        Node C(long value) { Node n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
        Node index = At(Op.Trunc, VT.I32, fn.Params[2]);
        Node extended = At(Op.SExt, VT.I64, index);
        Node scaled = At(Op.Mul, VT.I64, extended, C(12));
        Node address = At(Op.Add, VT.I64, fn.Params[high ? 1 : 0], scaled);
        Node load = At(Op.Load, width, address);
        At(Op.Return, VT.None, load);
        var body = new HirBuilder(program, new LiftedMethod { Normalization = new NormalizeResult(), Method = method,
            Abi = program.Abi.For(method, [], []), Function = fn }).Build();
        var expressions = new List<HExpr>();
        foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
            FinallyFolding.Visit(statement, expressions.Add);
        Require(body.Problems.Count == 0 && !expressions.OfType<HOpaque>().Any(),
            $"ordinary pointer aggregate ABI: high={high} nested={nested} width={width}: {string.Join("; ", body.Problems)}");
        Require(!expressions.OfType<HElement>().Any() && !expressions.OfType<HArrayLength>().Any(),
            "raw pointer access adds no managed array indexing or bounds checks");
        Require(expressions.OfType<HDeref>().Any(d => d.Type?.Key == method.ReturnType.Key),
            "native load width determines scalar type");
        Require(expressions.OfType<HBinary>().Any(b => b.Op == HBinaryOp.Mul &&
            b.Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } &&
            b.Right is HConst { Value: long stride } && stride == 12),
            "index remains full-width before multiplying by stride");
    }
}
