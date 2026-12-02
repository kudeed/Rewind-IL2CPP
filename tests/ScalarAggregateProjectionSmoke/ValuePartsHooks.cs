using System.Linq.Expressions;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ValueHookSupport
{
    private static int _nextType = 20_000;
    internal static int Checks { get; private set; }
    internal static void ResetChecks() => Checks = 0;
    internal static void Require(bool value, string message)
    {
        Checks++;
        if (!value) throw new Exception(message);
    }

    internal static TypeDef Define(Il2CppModel model, string name, bool valueType,
        params (string Name, TypeSig Type, int Offset)[] fields)
    {
        var type = new TypeDef { Index = ++_nextType, Name = name, Flags = 1, IsValueType = valueType,
            Assembly = new AssemblyModel { Name = "ValuePartsHookFixture" } };
        type.Sig = model.Sigs.TypeDef(type);
        type.Fields = fields.Select((field, index) => new FieldDef { Index = index, Name = field.Name,
            DeclaringType = type, Type = field.Type, Attrs = 6, Offset = 16 + field.Offset }).ToArray();
        return type;
    }

    internal static void Install(BuilderHooks.Context context, params Node[] nodes)
    {
        Block block = BuilderHooks.Field<Block>(context.Builder, "_block");
        block.Nodes.Clear();
        block.Nodes.AddRange(nodes);
        var uses = BuilderHooks.Field<Dictionary<Node, List<Node>>>(context.Builder, "_uses");
        var positions = BuilderHooks.Field<Dictionary<Node, int>>(context.Builder, "_position");
        uses.Clear(); positions.Clear();
        for (int i = 0; i < nodes.Length; i++)
        {
            Node node = nodes[i]; node.Block = block; positions.Add(node, i);
            foreach (Node input in node.In)
            {
                if (!uses.TryGetValue(input, out List<Node>? found)) uses.Add(input, found = []);
                found.Add(node);
            }
        }
    }
}

internal static class ValuePartsHooks
{
    internal static int ShapeCases { get; private set; }
    private const ulong CallPc = 0x6100, LoadPc = 0x6120, EffectPc = 0x6130, StorePc = 0x6138;

    internal static int Run(Il2CppModel model, ProgramAnalysis program)
    {
        int checks = 0;
        ShapeCases = 0;
        void Case(string name, bool overwrite, bool alias = false, bool nullSource = false, bool padded = false, bool wrapped = false, bool array = false)
        {
            TypeSig i2 = model.Sigs.Primitive(Il2CppTypeEnum.I2);
            TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
            TypeSig i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            TypeDef definition = ValueHookSupport.Define(model, "PartsProbe" + checks, false,
                ("Prefix", i8, 0), ("Left", i2, 8), ("Right", i2, 10), ("Tag", i4, 12), ("Token", i2, 16));
            using var context = new BuilderHooks.Context(model, program, definition.Sig, []);
            HirBuilder builder = context.Builder;
            HMethod method = BuilderHooks.Field<HMethod>(builder, "_h");
            TypeSig producedType = array ? model.Sigs.SzArray(definition.Sig) : wrapped ? model.Sigs.Primitive(Il2CppTypeEnum.Object) : definition.Sig;
            var produce = new MethodDef { Name = "Produce", DeclaringType = definition, Flags = MethodDef.Static | 6,
                ReturnType = producedType, Parameters = [new ParamDef { Position = 0, Type = definition.Sig }] };
            var getIndex = new MethodDef { Name = "NextIndex", DeclaringType = definition, Flags = MethodDef.Static | 6,
                ReturnType = i8, Parameters = [] };
            var mutate = new MethodDef { Name = "Mutate", DeclaringType = definition, Flags = MethodDef.Static | 6,
                ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Position = 0, Type = definition.Sig }] };
            var argument = new Node { Id = 1, Op = Op.Param, Type = VT.I64 };
            var call = new Node { Id = 2, Op = Op.Call, Addr = CallPc, Aux = new CallInfo { Target = 0x9000 }, In = [argument] };
            var producer = new Node { Id = 3, Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn, Addr = CallPc, In = [call] };
            var sourceCall = new Node { Id = 20, Op = Op.Call, Addr = CallPc - 4, Aux = new CallInfo { Target = 0x8FFC }, In = [argument] };
            var sourceProjection = new Node { Id = 21, Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn, Addr = sourceCall.Addr, In = [sourceCall] };
            if (wrapped) call.In = [sourceProjection]; // real CastClass-helper shape: object producer then checked view
            var indexCall = new Node { Id = 12, Op = Op.Call, Addr = CallPc + 4, Aux = new CallInfo { Target = 0x9008 } };
            var indexProjection = new Node { Id = 13, Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn, Addr = indexCall.Addr, In = [indexCall] };
            var indexNarrow = new Node { Id = 23, Op = Op.Trunc, Type = VT.I32, Addr = 0x6108, In = [indexProjection] };
            var indexWide = new Node { Id = 14, Op = Op.SExt, Type = VT.I64, Addr = 0x610C, In = [indexNarrow] };
            var eight = new Node { Id = 15, Op = Op.Const, Type = VT.I64, Imm = 8 };
            var scaled = new Node { Id = 16, Op = Op.Mul, Type = VT.I64, Addr = 0x610C, In = [indexWide, eight] };
            var dataOffset = new Node { Id = 17, Op = Op.Const, Type = VT.I64, Imm = 32 };
            var arrayData = new Node { Id = 18, Op = Op.Add, Type = VT.I64, Addr = 0x610C, In = [producer, dataOffset] };
            var elementAddress = new Node { Id = 19, Op = Op.Add, Type = VT.I64, Addr = 0x610C, In = [arrayData, scaled] };
            var element = new Node { Id = 22, Op = Op.Load, Type = VT.I64, Addr = 0x6110, In = [elementAddress] };
            Node ownerNode = array ? element : producer;
            var displacement = new Node { Id = 4, Op = Op.Const, Type = VT.I64, Imm = padded ? 32 : 24 };
            var address = new Node { Id = 5, Op = Op.Add, Type = VT.I64, Addr = LoadPc, In = [ownerNode, displacement] };
            var load = new Node { Id = 6, Op = Op.Load, Type = VT.I64, Addr = LoadPc, In = [address] };
            var effect = new Node { Id = 7, Op = Op.Call, Addr = EffectPc, Aux = new CallInfo { Target = 0x9004 }, In = [argument] };
            var firstTarget = new Node { Id = 10, Op = Op.Param, Type = VT.I64, Imm = 2 };
            var secondTarget = new Node { Id = 11, Op = Op.Param, Type = VT.I64, Imm = 3 };
            var firstUse = new Node { Id = 8, Op = Op.Store, Addr = StorePc, In = [firstTarget, load] };
            var secondUse = new Node { Id = 9, Op = Op.Store, Addr = StorePc + 4, In = [secondTarget, load] };
            var native = new List<Node>();
            if (wrapped) native.AddRange([sourceCall, sourceProjection]);
            native.AddRange([call, producer]);
            if (array) native.AddRange([indexCall, indexProjection, indexNarrow, indexWide, scaled, arrayData, elementAddress, element]);
            native.AddRange([address, load]);
            if (overwrite) native.Add(effect);
            native.AddRange([firstUse, secondUse]);
            ValueHookSupport.Install(context, native.ToArray());
            context.Semantics[argument] = new SVal(new HArg(0) { Type = definition.Sig });
            BuilderHooks.Invoke(builder, "DecideMaterialization");
            var planned = BuilderHooks.Field<HashSet<Node>>(builder, "_materialize");
            ValueHookSupport.Require(planned.Contains(load), name + ": the native multi-use load must be materialized.");
            var originalCall = new HCall { Method = produce, Arguments = [new HArg(0) { Type = definition.Sig }], Type = producedType };
            if (wrapped)
            {
                BuilderHooks.Invoke(builder, "FinishCall", sourceCall, originalCall, ReturnKind.Integer, producedType, false);
                HExpr wrappedSource = ((SVal)context.Semantics[sourceProjection]).Expr;
                ValueHookSupport.Require(wrappedSource is HCall, name + ": inner object producer was unexpectedly saved.");
                // HirBuilder.Calls CastClass helper emits this exact wrapper through FinishCall.
                var cast = new HTypeExpr(HTypeOp.CastClass, definition.Sig, wrappedSource) { Type = definition.Sig };
                BuilderHooks.Invoke(builder, "FinishCall", call, cast, ReturnKind.Integer, definition.Sig, false);
            }
            else BuilderHooks.Invoke(builder, "FinishCall", call, originalCall, ReturnKind.Integer, producedType, false);
            if (array)
            {
                BuilderHooks.Invoke(builder, "FinishCall", indexCall, new HCall { Method = getIndex, Type = i8 }, ReturnKind.Integer, i8, false);
                ValueHookSupport.Require(context.Semantics[indexProjection] is SVal { Expr: HCall } && !planned.Contains(element),
                    name + ": exercise a folded index under the real array-element LoadSem.");
            }
            else ValueHookSupport.Require(!planned.Contains(producer) && context.Semantics[producer] is SVal { Expr: not HLocal },
                name + ": source expression was unexpectedly already saved.");
            BuilderHooks.Invoke(builder, "Materialize", load);
            HExpr originalOwner = ((SVal)context.Semantics[ownerNode]).Expr;
            var captured = context.Semantics[load] as SParts ?? throw new Exception(name + ": expected real LoadSem SParts.");
            int[] expectedOffsets = padded ? [0] : [0, 2, 4];
            int[] expectedSizes = padded ? [2] : [2, 2, 4];
            FieldDef[] fields = padded ? [definition.Fields[4]] : [definition.Fields[1], definition.Fields[2], definition.Fields[3]];
            ValueHookSupport.Require(captured.Size == 8 && captured.Parts.Count == fields.Length, name + ": native padded width was lost.");
            for (int i = 0; i < fields.Length; i++)
                ValueHookSupport.Require(captured.Parts[i].Offset == expectedOffsets[i] && captured.Parts[i].Size == expectedSizes[i] &&
                    captured.Parts[i].Value is HLocal local && local.Type?.Key == fields[i].Type.Key,
                    name + ": typed leaf offset/size/type changed.");
            HAssign[] reads = context.Block.Statements.OfType<HAssign>().Where(a => a.Value is HField).ToArray();
            HAssign[] owners = context.Block.Statements.OfType<HAssign>().Where(a => ReferenceEquals(a.Value, originalOwner)).ToArray();
            ValueHookSupport.Require(reads.Length == fields.Length && reads.All(a => a.Address == LoadPc), name + ": leaf native location was lost.");
            ValueHookSupport.Require(owners.Length == 1 && owners[0].Address == (array ? element.Addr : CallPc) &&
                context.Block.Statements.IndexOf(owners[0]) < context.Block.Statements.IndexOf(reads[0]),
                name + ": owner value must be saved once before any leaf read, at its exact source PC.");
            if (array)
                ValueHookSupport.Require(originalOwner is HElement { Index: HConv { Kind: HConvKind.I4, Operand: HCall } },
                    name + ": real native Trunc/array-index call wrapper was not exercised.");
            if (wrapped)
                ValueHookSupport.Require(originalOwner is HTypeExpr { Op: HTypeOp.CastClass, Operand: HCall }, name + ": checked wrapper was not exercised.");
            if (overwrite)
                context.Block.Statements.Add(new HEval(new HCall { Method = mutate,
                    Arguments = [new HArg(0) { Type = definition.Sig }], Type = mutate.ReturnType }) { Address = EffectPc });
            var outputs = fields.Select(field => method.NewLocal(field.Type, "observed")).ToArray();
            List<Part> destinations = fields.Select((field, i) =>
            {
                HExpr target = alias ? new HField { Object = new HArg(0) { Type = definition.Sig },
                    Field = fields[i == 0 ? 1 : i == 1 ? 0 : i], DeclaringType = definition.Sig, Type = field.Type }
                    : new HLocal(outputs[i]) { Type = field.Type };
                return new Part(expectedOffsets[i], expectedSizes[i], target);
            }).ToList();
            BuilderHooks.Invoke(builder, "StoreParts", destinations, load, StorePc);
            // A second consumer must reuse the same native value, even after aliased writes.
            for (int i = 0; i < outputs.Length; i++)
                context.Block.Statements.Add(new HAssign(new HLocal(outputs[i]) { Type = outputs[i].Type }, captured.Parts[i].Value) { Address = StorePc + 4 });
            Func<PartsProbe?, int[]> recovered = Compile(context.Block.Statements, method.Locals, outputs, definition, produce, mutate, getIndex);
            var source = new PartsProbe { Prefix = 123456789, Left = -121, Right = 233, Tag = 0x12345678, Token = -321 };
            PartsTrace.Reset(nullSource);
            if (nullSource)
            {
                Exception? thrown = null;
                try { recovered(null); } catch (Exception e) { thrown = e; }
                ValueHookSupport.Require(thrown is NullReferenceException, name + ": load must fault before the later throwing effect.");
                ValueHookSupport.Require(PartsTrace.Events.SequenceEqual(["producer"]), name + ": an effect or repeated producer ran before the load fault.");
            }
            else
            {
                int[] expected = padded ? [-321] : [-121, 233, 0x12345678];
                ValueHookSupport.Require(recovered(source).SequenceEqual(expected), name + ": consumed the overwritten fields instead of the native loaded value.");
                string[] trace = [.. (array ? new[] { "array_producer", "index_producer" } : new[] { "producer" }),
                    .. fields.Select(f => "read:" + f.Name), .. (overwrite ? new[] { "effect" } : Array.Empty<string>())];
                ValueHookSupport.Require(PartsTrace.Events.SequenceEqual(trace), name + ": source evaluation count or effect order changed.");
                if (alias)
                    ValueHookSupport.Require(source.Left == 233 && source.Right == -121 && source.Tag == 0x12345678,
                        name + ": first aliased destination changed a later source component.");
            }
            ValueHookSupport.Require(method.Problems.Count == 0, name + ": fixture introduced recovery gaps.");
            checks++;
        }
        Case("no overwrite, repeated consumers", overwrite: false);
        Case("checked wrapper before overwrite", overwrite: true, wrapped: true);
        Case("array index producer and aliased reversed stores", overwrite: true, alias: true, array: true);
        Case("padded signed token", overwrite: true, padded: true);
        Case("null checked source before throwing effect", overwrite: true, nullSource: true, wrapped: true);
        PartialStructArrayPlace(model, program);
        ShapeCases++;
        return checks;
    }

    private static void PartialStructArrayPlace(Il2CppModel model, ProgramAnalysis program)
    {
        TypeSig i2 = model.Sigs.Primitive(Il2CppTypeEnum.I2), i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4),
            i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8), argumentType = model.Sigs.Primitive(Il2CppTypeEnum.Object);
        TypeDef elementType = ValueHookSupport.Define(model, "PartialStructArrayElement", true,
            ("left", i2, 0), ("right", i2, 2), ("tag", i4, 4), ("unreadTail", i8, 8));
        TypeSig arrayType = model.Sigs.SzArray(elementType.Sig);
        using var context = new BuilderHooks.Context(model, program, argumentType, []);
        HirBuilder builder = context.Builder;
        HMethod method = BuilderHooks.Field<HMethod>(builder, "_h");
        var arrayMethod = new MethodDef { Name = "GetArray", DeclaringType = elementType, Flags = MethodDef.Static | 6,
            ReturnType = arrayType, Parameters = [new ParamDef { Position = 0, Type = argumentType }] };
        var indexMethod = new MethodDef { Name = "GetIndex", DeclaringType = elementType, Flags = MethodDef.Static | 6,
            ReturnType = i8, Parameters = [] };
        var argument = new Node { Id = 1, Op = Op.Param, Type = VT.I64 };
        var arrayCall = new Node { Id = 2, Op = Op.Call, Addr = 0x7200, Aux = new CallInfo { Target = 0xB000 }, In = [argument] };
        var array = new Node { Id = 3, Op = Op.Proj, Type = VT.I64, Addr = arrayCall.Addr, Imm = CallResult.IntReturn, In = [arrayCall] };
        var indexCall = new Node { Id = 4, Op = Op.Call, Addr = 0x7204, Aux = new CallInfo { Target = 0xB004 } };
        var index = new Node { Id = 5, Op = Op.Proj, Type = VT.I64, Addr = indexCall.Addr, Imm = CallResult.IntReturn, In = [indexCall] };
        var narrow = new Node { Id = 6, Op = Op.Trunc, Type = VT.I32, Addr = 0x7208, In = [index] };
        var wide = new Node { Id = 7, Op = Op.SExt, Type = VT.I64, Addr = 0x720C, In = [narrow] };
        var stride = new Node { Id = 8, Op = Op.Const, Type = VT.I64, Imm = 16 };
        var scaled = new Node { Id = 9, Op = Op.Mul, Type = VT.I64, Addr = 0x720C, In = [wide, stride] };
        var header = new Node { Id = 10, Op = Op.Const, Type = VT.I64, Imm = 32 };
        var data = new Node { Id = 11, Op = Op.Add, Type = VT.I64, Addr = 0x720C, In = [array, header] };
        var address = new Node { Id = 12, Op = Op.Add, Type = VT.I64, Addr = 0x720C, In = [data, scaled] };
        var load = new Node { Id = 13, Op = Op.Load, Type = VT.I64, Addr = 0x7210, In = [address] };
        var destination = new Node { Id = 14, Op = Op.Param, Type = VT.I64, Imm = 1 };
        var first = new Node { Id = 15, Op = Op.Store, Addr = 0x7214, In = [destination, load] };
        var second = new Node { Id = 16, Op = Op.Store, Addr = 0x7218, In = [destination, load] };
        ValueHookSupport.Install(context, arrayCall, array, indexCall, index, narrow, wide, scaled, data, address, load, first, second);
        context.Semantics[argument] = new SVal(new HArg(0) { Type = argumentType });
        BuilderHooks.Invoke(builder, "DecideMaterialization");
        BuilderHooks.Invoke(builder, "FinishCall", arrayCall,
            new HCall { Method = arrayMethod, Arguments = [new HArg(0) { Type = argumentType }], Type = arrayType }, ReturnKind.Integer, arrayType, false);
        BuilderHooks.Invoke(builder, "FinishCall", indexCall,
            new HCall { Method = indexMethod, Type = i8 }, ReturnKind.Integer, i8, false);
        ValueHookSupport.Require(context.Semantics[index] is SVal { Expr: HCall }, "Partial struct-array fixture must exercise a folded index call.");
        BuilderHooks.Invoke(builder, "Materialize", load);
        var captured = context.Semantics[load] as SParts ?? throw new Exception("Expected partial struct-array SParts from real LoadSem.");
        ValueHookSupport.Require(program.Layouts.Of(elementType.Sig).Size == 16 && captured.Size == 8 &&
            captured.Parts.Select(p => (p.Offset, p.Size)).SequenceEqual(new[] { (0, 2), (2, 2), (4, 4) }),
            "An eight-byte load must not widen to the complete sixteen-byte struct element.");
        var fields = new List<HField>();
        var calls = new List<HCall>();
        foreach (HStmt statement in context.Block.Statements)
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HField field) fields.Add(field);
                if (expression is HCall call) calls.Add(call);
            });
        ValueHookSupport.Require(fields.Count == 3 && fields.Select(f => f.Field).SequenceEqual(elementType.Fields.Take(3)) &&
            fields.All(f => !ReferenceEquals(f.Field, elementType.Fields[3])),
            "Only the three requested leaves may be read; unreadTail must remain unread.");
        ValueHookSupport.Require(calls.Count(c => ReferenceEquals(c.Method, arrayMethod)) == 1 &&
            calls.Count(c => ReferenceEquals(c.Method, indexMethod)) == 1 && calls.Count == 2,
            "Partial struct-array normalization must evaluate array/index producers once each.");
        ValueHookSupport.Require(method.Locals.All(v => v.Type.Key != elementType.Sig.Key) &&
            context.Block.Statements.OfType<HAssign>().All(a => a.Target.Type?.Key != elementType.Sig.Key),
            "Do not materialize the whole struct location to save its index or receiver.");
        ValueHookSupport.Require(fields.All(f => f.Object is HElement { Array: HLocal, Index: HLocal } location &&
            location.Type?.Key == elementType.Sig.Key),
            "The struct array element must stay a location with saved array/index values.");
        var places = fields.Select(f => (HElement)f.Object!).ToArray();
        ValueHookSupport.Require(places.All(p => ReferenceEquals(p, places[0])), "Every requested leaf must use the same normalized array-element place.");
        HAssign[] reads = context.Block.Statements.OfType<HAssign>().Where(a => a.Value is HField).ToArray();
        ValueHookSupport.Require(reads.Length == 3 && reads.All(a => a.Address == load.Addr) && method.Problems.Count == 0,
            "Partial struct-array leaf PCs or recovery obligations changed.");
    }

    private static Func<PartsProbe?, int[]> Compile(List<HStmt> statements, List<HVar> variables, HVar[] outputs,
        TypeDef definition, MethodDef produce, MethodDef mutate, MethodDef getIndex)
    {
        var input = Expression.Parameter(typeof(PartsProbe), "source");
        Type Clr(TypeSig type) => type.Key == definition.Sig.Key ? typeof(PartsProbe) : type is SzArraySig ? typeof(PartsProbe[]) : type is PrimitiveSig p ? p.Element switch
        {
            Il2CppTypeEnum.I2 => typeof(short), Il2CppTypeEnum.I4 => typeof(int), Il2CppTypeEnum.I8 => typeof(long),
            Il2CppTypeEnum.Void => typeof(void), Il2CppTypeEnum.Object => typeof(object), _ => throw new Exception("Unexpected fixture primitive " + p.Element),
        } : throw new Exception("Unexpected fixture type " + type.DisplayName);
        var locals = variables.ToDictionary(v => v, v => Expression.Variable(Clr(v.Type), v.Name + v.Index));
        MethodInfo observe = typeof(PartsTrace).GetMethod(nameof(PartsTrace.Read))!;
        Expression Expr(HExpr expression, bool target = false)
        {
            return expression switch
            {
                HArg { Index: 0 } => input,
                HLocal local => locals[local.Variable],
                HField { Object: { } owner } field => Field(field, owner, target),
                HConst constant => Expression.Constant(constant.Value, Clr(constant.Type!)),
                HConv conversion => Expression.Convert(Expr(conversion.Operand), Clr(conversion.Type!)),
                HTypeExpr { Op: HTypeOp.CastClass, Operand: { } value } cast => Expression.Convert(Expr(value), Clr(cast.Target)),
                HElement element => Expression.ArrayIndex(Expr(element.Array), Expression.Convert(Expr(element.Index), typeof(int))),
                HCall call when ReferenceEquals(call.Method, produce) => Expression.Call(typeof(PartsTrace).GetMethod(
                    produce.ReturnType is SzArraySig ? nameof(PartsTrace.ProduceArray) : produce.ReturnType is PrimitiveSig ? nameof(PartsTrace.ProduceObject) : nameof(PartsTrace.Produce))!, call.Arguments.Select(a => Expr(a))),
                HCall call when ReferenceEquals(call.Method, getIndex) => Expression.Call(typeof(PartsTrace).GetMethod(nameof(PartsTrace.NextIndex))!),
                HCall call when ReferenceEquals(call.Method, mutate) => Expression.Call(typeof(PartsTrace).GetMethod(nameof(PartsTrace.Mutate))!, call.Arguments.Select(a => Expr(a))),
                _ => throw new Exception("Unexpected executable fixture expression " + expression.GetType().Name),
            };
        }
        Expression Field(HField field, HExpr owner, bool target)
        {
            Expression value = Expression.Field(Expr(owner), typeof(PartsProbe).GetField(field.Field.Name)!);
            // The observer returns the original typed field value unchanged. Only source reads are counted;
            // target address evaluation remains a normal CLR lvalue, so null/assignment behavior is real.
            return target ? value : Expression.Call(observe.MakeGenericMethod(value.Type), Expression.Constant(field.Field.Name), value);
        }
        var body = new List<Expression>();
        foreach (HStmt statement in statements)
            body.Add(statement switch
            {
                HAssign assignment => Expression.Assign(Expr(assignment.Target, true), Expr(assignment.Value)),
                HEval evaluation => Expr(evaluation.Expression),
                _ => throw new Exception("Unexpected executable fixture statement " + statement.GetType().Name),
            });
        body.Add(Expression.NewArrayInit(typeof(int), outputs.Select(v => Expression.Convert(locals[v], typeof(int)))));
        return Expression.Lambda<Func<PartsProbe?, int[]>>(Expression.Block(locals.Values, body), input).Compile();
    }
}

internal sealed class PartsProbe
{
    public long Prefix;
    public short Left;
    public short Right;
    public int Tag;
    public short Token;
}

internal static class PartsTrace
{
    public static readonly List<string> Events = [];
    private static bool _throwEffect;
    public static void Reset(bool throwEffect) { Events.Clear(); _throwEffect = throwEffect; }
    public static T Read<T>(string name, T value) { Events.Add("read:" + name); return value; }
    public static PartsProbe? Produce(PartsProbe? source) { Events.Add("producer"); return source; }
    public static object? ProduceObject(PartsProbe? source) { Events.Add("producer"); return source; }
    public static PartsProbe?[] ProduceArray(PartsProbe? source) { Events.Add("array_producer"); return [source]; }
    public static long NextIndex() { Events.Add("index_producer"); return 0; }
    public static void Mutate(PartsProbe? source)
    {
        Events.Add("effect");
        if (_throwEffect) throw new InvalidOperationException("Later effect must not replace the earlier load fault.");
        if (source != null) { source.Left = 0; source.Right = 0; source.Tag = 0; source.Token = 0; }
    }
}
