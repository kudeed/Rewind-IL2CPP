using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class IncomingReferenceStaticStoreCases
{
    internal static void Run()
    {
        int checks = 0, positives = 0, negatives = 0;
        void Check(bool value, string label)
        { if (!value) throw new InvalidOperationException(label); checks++; }
        foreach (int count in new[] { 1, 2, 7 })
        {
            var f = new IncomingReferenceStaticStoreFixture(count);
            Node[] nodes = f.F.Block.Nodes.ToArray(); HStmt[] statements = f.F.Hir.Statements.ToArray();
            Check(!f.F.CallerAbi.Known && f.F.Data.Generic.Flags == 0 && f.F.Data.Generic.Constraints.Length == 1,
                "the original self-class constraint, not a shared-code annotation, proves each incoming T");
            Check(f.F.Match(), "the exact ABI locates MethodInfo after " + count + " retained reference arguments");
            Check(nodes.SequenceEqual(f.F.Block.Nodes) && statements.SequenceEqual(f.F.Hir.Statements) &&
                f.F.Assignment.Value is HArg { Index: var index } && index == count - 1,
                "root proof keeps the exact source, store, metadata reloads and graph");
            positives++;
        }

        void Reject(string label, Action<IncomingReferenceStaticStoreFixture> change, bool record = false)
        {
            var f = new IncomingReferenceStaticStoreFixture();
            Check(f.F.Match(), "negative fixture starts from the admitted setter: " + label);
            change(f); if (record) f.F.Record();
            Check(!f.F.Match(), label); negatives++;
        }
        Reject("unconstrained T remains unknown even with ReferenceParameters", f => f.F.Data.Generic.Constraints = [], true);
        Reject("a conflicting value-type constraint remains unknown", f =>
            f.F.Data.Generic.Flags = GenericParam.NotNullableValueTypeConstraint, true);
        Reject("a same-position parameter from another lexical owner is not this T", f =>
            f.F.Data.Generic.OwnerType = f.F.Factory.DeclaringType, true);
        Reject("class and method parameter domains cannot alias", f => f.F.Data.Generic.IsMethodParameter = true, true);
        Reject("generic position must still name the exact original parameter", f => f.F.Data.Generic.Position = 1, true);
        Reject("scalar argument declarations do not inherit a reference-shaped ABI", f =>
            f.F.Caller.Parameters[0].Type = f.F.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8), true);
        Reject("byref arguments are not managed references passed by value", f =>
            f.F.Caller.Parameters[0].Type = f.F.Data.Model.Sigs.ByRef(f.F.Data.Parameter), true);
        Reject("an instance receiver changes the native prefix", f => f.F.Caller.Flags &= unchecked((ushort)~MethodDef.Static), true);
        Reject("unmanaged declarations are not this address-root contract", f => f.F.Caller.Flags |= MethodDef.PInvokeImpl, true);
        Reject("a non-void declaration cannot inherit the setter ABI", f => f.F.Caller.ReturnType = f.F.Data.Parameter, true);
        Reject("a metadata alias for another model row is not the current method", f => f.F.Data.Model.Methods[0] = f.F.Factory, true);
        Reject("MethodInfo cannot occupy the value register", f =>
            f.F.CallerAbi.Params[1] = f.F.CallerAbi.Params[1] with { Position = 0 });
        Reject("a missing MethodInfo role is not inferred from its pointer", f => f.F.CallerAbi.Params.RemoveAt(1));
        Reject("duplicate MethodInfo is not a complete ABI", f => f.F.CallerAbi.Params.Add(f.F.CallerAbi.Params[1]));
        Reject("MethodInfo does not carry a managed argument index", f =>
            f.F.CallerAbi.Params[1] = f.F.CallerAbi.Params[1] with { ArgumentIndex = 0 });
        Reject("MethodInfo does not carry a managed type", f =>
            f.F.CallerAbi.Params[1] = f.F.CallerAbi.Params[1] with { Type = f.F.Data.Parameter });
        Reject("stack MethodInfo is outside the bounded register contract", f =>
            f.F.CallerAbi.Params[1] = f.F.CallerAbi.Params[1] with { Position = 8 });
        Reject("argument physical position is checked independently", f =>
            f.F.CallerAbi.Params[0] = f.F.CallerAbi.Params[0] with { Position = 1 });
        Reject("argument ABI type must be the exact original substitution", f =>
            f.F.CallerAbi.Params[0] = f.F.CallerAbi.Params[0] with { Type = f.F.Data.Text });
        Reject("a split argument is not one reference", f =>
            f.F.CallerAbi.Params[0] = f.F.CallerAbi.Params[0] with { Count = 2 });
        Reject("argument width is independently checked", f =>
            f.F.CallerAbi.Params[0] = f.F.CallerAbi.Params[0] with { Size = 4 });
        Reject("FP and indirect arguments cannot shift MethodInfo", f =>
            f.F.CallerAbi.Params[0] = f.F.CallerAbi.Params[0] with { Pass = PassKind.Indirect });
        Reject("fully-shared runtime conventions retain the marker", f => f.F.CallerAbi.UsesFullySharedRuntime = true);
        Reject("hidden return-buffer conventions retain the marker", f => f.F.CallerAbi.UsesFullySharedReturnBuffer = true);
        Reject("incoming metadata Param cannot be replaced by a copied register", f =>
            f.F.Function.Params[f.F.Function.Regs.IntArgs[1]] = new Node { Op = Op.Param, Type = VT.I64, Imm = 1 });
        Reject("incoming argument node must remain in its exact physical register", f => f.Arguments[0].Imm = 3);
        Reject("incoming source cannot be replaced with an identically typed local", f =>
            f.F.Semantics[f.Arguments[0]] = new SVal(new HLocal(new HVar { Type = f.F.Data.Parameter })));
        Reject("incoming source HArg index is not a type-only assertion", f =>
            f.F.Semantics[f.Arguments[0]] = new SVal(new HArg(1) { Type = f.F.Data.Parameter }));
        Reject("the retained assignment remains the exact argument expression", f =>
            f.F.Assignment.Value = new HArg(1) { Type = f.F.Data.Parameter });
        Reject("an effect between store and marker is not removed", f =>
            f.F.Insert(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x8800 } }));
        Reject("an ordinary faulting read between store and marker is not metadata", f =>
            f.F.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.F.Store.In[0]] }));
        Reject("a live return of the native helper remains observable", f => f.F.LiveProjection(CallResult.IntReturn));
        Reject("another generic static offset is not the retained slot", f =>
            f.F.Marker.In[0] = f.F.At(f.F.Reloads[^1], 24));
        Reject("the retained static assignment cannot cross a block or EH boundary", f => f.F.Marker.Block = f.F.Other);

        var graph = new IncomingReferenceStaticStoreGraph();
        HMethod body = graph.Build();
        Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Expressions(body).OfType<HOpaque>().Any(),
            "the complete native lock/store/cleanup graph builds with no native gap: " + string.Join("; ", body.Problems));
        Check(body.TryRegions.Count == 1 &&
            body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Count(a => a.Target is HField h && ReferenceEquals(h.Field, graph.F.F.Target.Field)) == 1,
            "the actual builder retains the protected reference store and original catch region");
        int runtime = IncomingReferenceStaticStoreRuntime.Verify(graph, body, Check);
        Console.WriteLine($"INCOMING_REFERENCE_STATIC_STORE_SMOKE_PASS positives={positives} negatives={negatives} whole_clr={runtime} checks={checks}");
    }

    internal static IEnumerable<HExpr> Expressions(HMethod body) => body.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } value } => Walk(value), HBranch b => Walk(b.Condition),
        HThrow { Exception: { } error } => Walk(error), HSwitch s1 => Walk(s1.Value), _ => [],
    });
    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HOpaque o => o.Operands, HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right],
            HConv c => [c.Operand], HUnary u => [u.Operand], HField { Object: { } o } => [o],
            HCall c => c.This is { } receiver ? new[] { receiver }.Concat(c.Arguments) : c.Arguments,
            HAddressOf a => [a.Target], HDeref d => [d.Pointer], HTypeExpr { Operand: { } o } => [o],
            HSelect s => [s.Condition, s.WhenTrue, s.WhenFalse], _ => [],
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}

// Adapt the existing metadata-reload proof fixture. No competing ABI classifier,
// native marker proof, or static layout implementation is introduced here.
internal sealed class IncomingReferenceStaticStoreFixture
{
    internal readonly MetadataStaticStoreFixture F = new(record: false);
    internal readonly Node[] Arguments;
    internal readonly FieldDef Lock;

    internal IncomingReferenceStaticStoreFixture(int count = 1)
    {
        F.Caller.Name = "Set"; F.Caller.ReturnType = F.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        F.Caller.Parameters = Enumerable.Range(0, count).Select(i => new ParamDef
            { Position = i, Name = "value" + i, Type = F.Data.Parameter }).ToArray();
        F.CallerAbi.Return = ReturnKind.Void; F.CallerAbi.ReturnType = F.Caller.ReturnType;
        F.CallerAbi.ReturnSize = 0; F.CallerAbi.ReturnCount = 1; F.CallerAbi.ReturnIsDouble = false;
        F.CallerAbi.Known = false; F.CallerAbi.Params.Clear(); F.Function.Params.Clear();
        Arguments = new Node[count];
        for (int i = 0; i < count; i++)
        {
            F.CallerAbi.Params.Add(new(ParamRole.Argument, i, F.Data.Parameter, PassKind.Integer, i, false, 8));
            var native = new Node { Op = Op.Param, Type = VT.I64, Imm = F.Function.Regs.IntArgs[i] };
            Arguments[i] = native; F.Function.Params.Add(F.Function.Regs.IntArgs[i], native);
            F.Semantics[native] = new SVal(new HArg(i) { Type = F.Data.Parameter });
        }
        F.CallerAbi.Params.Add(new(ParamRole.MethodInfo, -1, null, PassKind.Integer, count, false, 8));
        F.MethodInfo.Imm = F.Function.Regs.IntArgs[count]; F.Function.Params.Add(F.Function.Regs.IntArgs[count], F.MethodInfo);
        F.Block.Nodes.Remove(F.Projection.In[0]); F.Block.Nodes.Remove(F.Projection); F.Builder.ChosenCalls.Clear();
        F.Store.In[1] = Arguments[^1]; F.Assignment.Value = ((SVal)F.Semantics[Arguments[^1]]).Expr;
        FieldDef Prefix(int index, string name) => new() { Index = index, Name = name, DeclaringType = F.Data.Owner,
            Type = F.Data.Text, Attrs = FieldDef.Static | 1, Offset = 0 };
        Lock = new FieldDef { Index = 53, Name = "Lock", DeclaringType = F.Data.Owner,
            Type = F.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object), Attrs = FieldDef.Static | 1, Offset = 0 };
        F.Data.Owner.Fields = [Prefix(51, "Prefix"), Prefix(52, "Name"), F.Target.Field, Lock];
        F.Data.Model.Fields = F.Data.Owner.Fields;
        F.Store.In[0] = F.At(F.StoreLoads[^1], 16); F.Marker.In[0] = F.At(F.Reloads[^1], 16);
        foreach (Node load in new[] { F.StoreLoads[2], F.Reloads[2] }) load.In[0].In[1].Imm = 24;
        F.Record();
    }
}
