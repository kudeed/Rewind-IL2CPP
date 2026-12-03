using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Prepared source only. Root runs this once with the future centralized Rewind batch.
internal static class AggregateReferenceWordHooks
{
    private static int _checks;
    private static int _nextType = 28000;

    private static void Require(bool value, string why)
    {
        _checks++;
        if (!value) throw new InvalidOperationException(why);
    }

    internal static void Run(Il2CppModel model, ProgramAnalysis program)
    {
        _checks = 0;
        TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
        var assembly = new AssemblyModel { Name = "AggregateReferenceWordFixture" };
        TypeDef NewType(string name, bool value, int size)
        {
            var type = new TypeDef { Index = ++_nextType, Namespace = "Fixture", Name = name,
                IsValueType = value, Flags = 1 | TypeDef.SequentialLayout, Assembly = assembly,
                Sizes = new RawTypeSizes(checked((uint)(16 + size)), value ? size : -1, 0, 0) };
            type.Sig = model.Sigs.TypeDef(type);
            return type;
        }
        TypeDef holder = NewType("Holder", false, 8);
        var field = new FieldDef { DeclaringType = holder, Name = "Value", Type = i4, Attrs = 6, Offset = 16 };
        holder.Fields = [field];
        TypeDef pair = NewType("Pair", true, 16);
        var reference = new FieldDef { DeclaringType = pair, Name = "Reference", Type = holder.Sig, Attrs = 6, Offset = 16 };
        var number = new FieldDef { DeclaringType = pair, Name = "Number", Type = i8, Attrs = 6, Offset = 24 };
        pair.Fields = [reference, number];

        using (var context = new BuilderHooks.Context(model, program, pair.Sig,
            [new FieldSlot(reference, holder.Sig, 0, 8), new FieldSlot(number, i8, 8, 8)]))
        {
            HExpr source = new HField { Object = new HArg(0) { Type = pair.Sig },
                Field = reference, DeclaringType = pair.Sig, Type = holder.Sig };
            var word = new Node { Id = 1, Op = Op.Param, Type = VT.I64 };
            var semantic = new SParts([new Part(0, 8, source)], 8);
            context.Semantics[word] = semantic;
            Require(BuilderHooks.Invoke(context.Builder, "AggregateReferenceAddressBase", word, semantic)
                is SVal { Expr: var typed } && ReferenceEquals(typed, source), "whole word keeps exact typed producer");
            Require(ReferenceEquals(BuilderHooks.Invoke(context.Builder, "Value", word), source),
                "value path must not first produce reference_as_number");

            var zero = new Node { Id = 2, Op = Op.Const, Type = VT.I64, Imm = 0 };
            foreach (Op op in new[] { Op.CmpEq, Op.CmpNe })
            {
                var comparison = new Node { Id = 3, Op = op, Type = VT.I1, In = [word, zero] };
                var result = (SVal)BuilderHooks.Invoke(context.Builder, "CompareSem", comparison)!;
                Require(result.Expr is HCompare { Left: var left, Right: HConst { Value: null } } &&
                    ReferenceEquals(left, source), "full original CBZ/CBNZ keeps managed null semantics");
            }
            var sixteen = new Node { Id = 4, Op = Op.Const, Type = VT.I64, Imm = 16 };
            var address = new Node { Id = 5, Op = Op.Add, Type = VT.I64, In = [word, sixteen] };
            var load = new Node { Id = 6, Op = Op.Load, Type = VT.I32, In = [address], Addr = 0x1040 };
            var loaded = (SVal)BuilderHooks.Invoke(context.Builder, "LoadSem", load)!;
            Require(loaded.Expr is HField { Object: var receiver, Field: var exact } &&
                ReferenceEquals(receiver, source) && ReferenceEquals(exact, field),
                "a reference aggregate word becomes the original typed field receiver");

            // A real scheduled load captures the reference first. Viewing the saved word must
            // neither reread a mutated source nor add another source evaluation.
            var nativeLoad = new Node { Id = 7, Op = Op.Load, Type = VT.I64, In = [zero], Addr = 0x1080 };
            var captured = (Sem)BuilderHooks.Invoke(context.Builder, "MaterializeParts", semantic, nativeLoad)!;
            context.Semantics[nativeLoad] = captured;
            int statementCount = context.Block.Statements.Count;
            HExpr saved = (HExpr)BuilderHooks.Invoke(context.Builder, "Value", nativeLoad)!;
            Require(saved is HLocal && context.Block.Statements.Count == statementCount,
                "materialized reference remains its original local with no new evaluations");
            Require(BuilderHooks.Invoke(context.Builder, "AggregateReferenceAddressBase", nativeLoad, captured)
                is SVal { Expr: var addressSaved } && ReferenceEquals(saved, addressSaved),
                "address and value consumers share the same reference snapshot");

            void Reject(string name, Node native, SParts parts)
            {
                object? result = BuilderHooks.Invoke(context.Builder, "AggregateReferenceAddressBase", native, parts);
                Require(ReferenceEquals(result, parts), name + " must retain unresolved/original semantics");
            }
            Reject("32-bit carrier", new Node { Type = VT.I32 }, semantic);
            Reject("floating bank", new Node { Type = VT.F64 }, semantic);
            Reject("dead carrier", new Node { Type = VT.I64, Dead = true }, semantic);
            Reject("partial pointer", word, new SParts([new Part(0, 4, source)], 8));
            Reject("nonzero part offset", word, new SParts([new Part(4, 8, source)], 8));
            Reject("padding", word, new SParts([new Part(0, 8, source)], 16));
            Reject("mixed words", word, new SParts([new Part(0, 8, source), new Part(8, 8, new HConst(1L, i8))], 16));
            Reject("numeric word", word, new SParts([new Part(0, 8, new HConst(1L, i8))], 8));
            TypeSig open = new SzArraySig(new GenericParamSig(new GenericParam { Name = "T", Position = 0 }));
            Reject("open reference element", word, new SParts([new Part(0, 8, new HArg(0) { Type = open })], 8));

            var one = new Node { Id = 8, Op = Op.Const, Type = VT.I64, Imm = 1 };
            var arithmetic = new Node { Id = 9, Op = Op.And, Type = VT.I64, In = [word, one] };
            var numeric = (SVal)BuilderHooks.Invoke(context.Builder, "BinarySem", arithmetic)!;
            Require(numeric.Expr is HOpaque { Text: "reference_arithmetic" },
                "actual reference arithmetic must stay a gap");
        }

        // Exercise ordinary HirBuilder.Build, so ABI-created SParts are tested rather than
        // relying only on manually seeded semantics. Both reference-word positions and
        // nested Sequence/Tween-like aggregates retain their original field path.
        foreach (bool high in new[] { false, true })
        foreach (bool nested in new[] { false, true })
            RunBuilder(model, program, assembly, holder, field, high, nested, false);
        RunBuilder(model, program, assembly, holder, field, false, false, true);
        Console.WriteLine($"AGGREGATE_REFERENCE_WORD_V12_PASS checks={_checks}");
    }

    private static void RunBuilder(Il2CppModel model, ProgramAnalysis program, AssemblyModel assembly,
        TypeDef holder, FieldDef field, bool high, bool nested, bool returnReference)
    {
        TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
        var pair = new TypeDef { Index = ++_nextType, Namespace = "Fixture", Name = "Pair" + _nextType,
            Assembly = assembly, Flags = 1 | TypeDef.SequentialLayout, IsValueType = true,
            Sizes = new RawTypeSizes(32, 16, 0, 0) };
        pair.Sig = model.Sigs.TypeDef(pair);
        pair.Fields =
        [
            new FieldDef { DeclaringType = pair, Name = "Reference", Type = holder.Sig, Attrs = 6, Offset = high ? 24 : 16 },
            new FieldDef { DeclaringType = pair, Name = "Number", Type = i8, Attrs = 6, Offset = high ? 16 : 24 },
        ];
        TypeSig parameter = pair.Sig;
        if (nested)
        {
            var outer = new TypeDef { Index = ++_nextType, Namespace = "Fixture", Name = "Outer" + _nextType,
                Assembly = assembly, Flags = 1 | TypeDef.SequentialLayout, IsValueType = true,
                Sizes = new RawTypeSizes(32, 16, 0, 0) };
            outer.Sig = model.Sigs.TypeDef(outer);
            outer.Fields = [new FieldDef { DeclaringType = outer, Name = "Root", Type = pair.Sig, Attrs = 6, Offset = 16 }];
            parameter = outer.Sig;
        }
        var host = new TypeDef { Index = ++_nextType, Namespace = "Fixture", Name = "Host" + _nextType,
            Assembly = assembly, Flags = 1 };
        host.Sig = model.Sigs.TypeDef(host);
        var method = new MethodDef { DeclaringType = host, Name = "Probe", Flags = MethodDef.Static | 6,
            ReturnType = returnReference ? holder.Sig : i4,
            Parameters = [new ParamDef { Position = 0, Type = parameter }] };
        var entry = new Block { Id = 0, Start = 0x1000, End = 0x1040 };
        var read = new Block { Id = 1, Start = 0x1040, End = 0x1080 };
        var empty = new Block { Id = 2, Start = 0x1080, End = 0x10C0 };
        var function = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, read, empty] };
        Node At(Block block, Op op, VT width, params Node[] inputs)
        {
            Node node = function.NewNode(op, width, block, inputs);
            node.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(node);
            return node;
        }
        Node Constant(Block block, long number, VT width = VT.I64)
        {
            Node node = At(block, Op.Const, width); node.Imm = number; return node;
        }
        for (int i = 0; i < 2; i++)
        {
            Node arg = function.NewNode(Op.Param, VT.I64, null); arg.Imm = i; function.Params[i] = arg;
        }
        Node source = function.Params[high ? 1 : 0];
        Node nonnull = At(entry, Op.CmpNe, VT.I1, source, Constant(entry, 0));
        At(entry, Op.Branch, VT.None, nonnull);
        entry.Succs.AddRange([read, empty]); read.Preds.Add(entry); empty.Preds.Add(entry);
        if (returnReference)
            At(read, Op.Return, VT.None, source);
        else
        {
            Node address = At(read, Op.Add, VT.I64, source, Constant(read, 16));
            Node value = At(read, Op.Load, VT.I32, address);
            At(read, Op.Return, VT.None, value);
        }
        At(empty, Op.Return, VT.None, Constant(empty, returnReference ? 0 : -1, returnReference ? VT.I64 : VT.I32));
        MethodAbi abi = program.Abi.For(method, [], []);
        var body = new HirBuilder(program, new LiftedMethod { Normalization = new NormalizeResult(), Method = method, Abi = abi, Function = function }).Build();
        var expressions = new List<HExpr>();
        foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
            FinallyFolding.Visit(statement, expressions.Add);
        Require(body.Problems.Count == 0 && !expressions.OfType<HOpaque>().Any(),
            $"ordinary ABI aggregate words must lower without gaps: high={high} nested={nested} return={returnReference}");
        Require(expressions.OfType<HCompare>().Any(c => c.Right is HConst { Value: null }),
            "ordinary ABI null branch retains null reference comparison");
        if (!returnReference)
            Require(expressions.OfType<HField>().Count(f => ReferenceEquals(f.Field, field)) == 1,
                "ordinary ABI field read must remain exactly once");
    }
}
