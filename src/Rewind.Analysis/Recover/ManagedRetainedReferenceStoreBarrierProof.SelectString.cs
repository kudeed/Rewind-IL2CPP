using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// A source-only extension for the original byte-field test selecting two
// metadata string literals. The typed assignment, both field reads and Select
// stay exactly where the builder emitted them. No general Shape rule changes.
internal static partial class ManagedRetainedReferenceStoreBarrierProof
{
    internal sealed record SelectStringSourceRead(Node Store, HSelect Value, Func<bool> Current);

    private static SelectStringSourceRead? CaptureSelectStringSource(Node store, HExpr source,
        LayoutCalculator layouts, SigFactory sigs, Il2CppModel? model, Func<Node, HExpr?>? semantic)
    {
        if (model == null || semantic == null || model.Image.Arch != CpuArch.Arm64 ||
            model.Image.Os != TargetOs.Android || model.Image.PointerSize != 8 ||
            store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null,
                In.Length: 2, Addr: > 0, Block: { } block } ||
            source is not HSelect { WhenTrue: HConst { Value: string left } yes,
                WhenFalse: HConst { Value: string right } no } select ||
            !ReferenceEquals(select.Type, sigs.Primitive(Il2CppTypeEnum.String)) ||
            !ReferenceEquals(yes.Type, select.Type) || !ReferenceEquals(no.Type, select.Type) ||
            store.In[1] is not { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null,
                In.Length: 3, Block: { } sourceBlock } native ||
            !ReferenceEquals(sourceBlock, block)) return null;

        HExpr condition = select.Condition;
        HUnary? inversion = condition as HUnary;
        HExpr tested = inversion?.Operand ?? condition;
        if (inversion != null && inversion.Op != HUnaryOp.LogicalNot ||
            !ReferenceEquals(condition.Type, sigs.Primitive(Il2CppTypeEnum.Boolean)) ||
            tested is not HField { Object: HField { Object: HLocal root } owner } flag ||
            root.Variable.AddressTaken || !ReferenceEquals(root.Type, root.Variable.Type) ||
            !OrdinaryClass(root.Variable.Type) ||
            !ReferenceEquals(flag.Type, sigs.Primitive(Il2CppTypeEnum.Boolean)) ||
            !OrdinaryClass(owner.Type!) ||
            !Field(flag, layouts, sigs, out FieldSlot flagSlot) || flagSlot.Size != 1 ||
            !Field(owner, layouts, sigs, out FieldSlot ownerSlot) || ownerSlot.Size != 8 ||
            !Shape(flag, layouts, sigs, allowCall: false, out ExpressionLink[] shape)) return null;

        Node test = native.In[0];
        if (test is not { Type: VT.I1, Dead: false, Aux: null, In.Length: 2 } ||
            test.Op != (inversion == null ? Op.CmpNe : Op.CmpEq) ||
            test.In[1] is not { Op: Op.Const, Type: VT.I32, Dead: false, Aux: null, In.Length: 0, UImm: 0 } ||
            test.In[0] is not { Op: Op.ZExt, Type: VT.I32, Dead: false, Aux: null, In.Length: 1 } widened ||
            widened.In[0] is not { Op: Op.Load, Type: VT.I8, Dead: false, Aux: null, In.Length: 1, Addr: > 0 } flagLoad ||
            !SelectFieldAddress(flagLoad.In[0], out Node ownerLoad, out long flagOffset) || flagOffset != flagSlot.Offset ||
            ownerLoad is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1, Addr: > 0 } ||
            !SelectFieldAddress(ownerLoad.In[0], out Node original, out long ownerOffset) || ownerOffset != ownerSlot.Offset ||
            !SelectLiteral(native.In[1], yes, semantic) || !SelectLiteral(native.In[2], no, semantic) ||
            semantic(original) is not { } rootBinding || !SameExpression(root, rootBinding) ||
            semantic(ownerLoad) is not { } ownerBinding || !SameExpression(owner, ownerBinding) ||
            semantic(flagLoad) is not { } flagBinding || !SameExpression(flag, flagBinding)) return null;

        Node[] ordered = [ownerLoad, flagLoad, widened, test, native, store];
        int[] positions = ordered.Select(n => block.Nodes.IndexOf(n)).ToArray();
        if (ordered.Any(n => !ReferenceEquals(n.Block, block)) || positions.Any(i => i < 0) ||
            !positions.SequenceEqual(positions.OrderBy(i => i)) || positions.Distinct().Count() != ordered.Length ||
            ownerLoad.Addr >= flagLoad.Addr || flagLoad.Addr > native.Addr || native.Addr > store.Addr ||
            !block.Nodes.Skip(positions[0]).Take(positions[^1] - positions[0] + 1)
                .Where(n => !n.Dead && n.IsEffect).SequenceEqual(new[] { ownerLoad, flagLoad, store }) ||
            !MetadataStaticStoreBarrierProof.CaptureProducerGraph(store, out var graph)) return null;

        // Bind the actual model fields as well as cached and newly computed layouts.
        // Freeze all declaring-type siblings: an old layout cannot hide a new overlap.
        HField[] fields = [owner, flag];
        var checks = new List<Func<bool>>();
        foreach (HField field in fields)
        {
            TypeDef definition = field.Field.DeclaringType;
            if (definition.Index < 0 || definition.Index >= model.Types.Length ||
                !ReferenceEquals(model.Types[definition.Index], definition) ||
                field.Field.Index < 0 || field.Field.Index >= model.Fields.Length ||
                !ReferenceEquals(model.Fields[field.Field.Index], field.Field)) return null;
            FieldDef[] members = definition.Fields.ToArray();
            checks.Add(() => definition.Fields.SequenceEqual(members) &&
                definition.Index >= 0 && definition.Index < model.Types.Length &&
                ReferenceEquals(model.Types[definition.Index], definition));
            foreach (FieldDef member in members)
            {
                TypeDef declaring = member.DeclaringType; TypeSig type = member.Type;
                int offset = member.Offset, index = member.Index; uint token = member.Token; var attrs = member.Attrs;
                checks.Add(() => ReferenceEquals(member.DeclaringType, declaring) &&
                    ReferenceEquals(member.Type, type) && member.Offset == offset && member.Index == index &&
                    member.Token == token && member.Attrs == attrs);
            }
            int fieldIndex = field.Field.Index;
            checks.Add(() => fieldIndex < model.Fields.Length && ReferenceEquals(model.Fields[fieldIndex], field.Field));
        }
        TypeSig[] types = shape.Select(p => p.Type).Append(select.Type!).Distinct().ToArray();
        Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, types);
        Func<bool>? classMetadata = CaptureCastMetadata([root.Variable.Type, owner.Type!]);
        TypeSig[] extents = fields.SelectMany(f => layouts.Of(f.Object!.Type!).Fields.Select(s => s.Type))
            .Concat(types).Distinct().ToArray();
        Func<bool>? canonicalExtents = ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, layouts, extents);
        if (metadata == null || classMetadata == null || canonicalExtents == null) return null;
        bool FreshFields()
        {
            var fresh = new LayoutCalculator(model) { ReuseBaseTailPadding = layouts.ReuseBaseTailPadding };
            return Field(owner, fresh, sigs, out FieldSlot own) && own == ownerSlot &&
                Field(flag, fresh, sigs, out FieldSlot bit) && bit == flagSlot &&
                Field(owner, layouts, sigs, out FieldSlot cachedOwner) && cachedOwner == own &&
                Field(flag, layouts, sigs, out FieldSlot cachedFlag) && cachedFlag == bit;
        }
        HVar variable = root.Variable; TypeSig rootType = variable.Type;
        TypeSig stringType = select.Type!, boolType = condition.Type!;
        Node[] blockNodes = block.Nodes.ToArray(); int scope = block.Scope;
        Func<bool> current = () => checks.All(check => check()) && metadata() && classMetadata() && canonicalExtents() && FreshFields() &&
            model.Image.Arch == CpuArch.Arm64 && model.Image.Os == TargetOs.Android && model.Image.PointerSize == 8 &&
            block.Scope == scope && block.Nodes.SequenceEqual(blockNodes) &&
            graph.All(p => MetadataStaticStoreBarrierProof.ProducerUnchanged(p) &&
                (p.Node.Block == null || p.Node.Block.Nodes.Contains(p.Node) || p.Node.Block.Phis.Contains(p.Node))) &&
            ReferenceEquals(select.Type, stringType) && ReferenceEquals(select.Condition, condition) &&
            ReferenceEquals(select.WhenTrue, yes) && ReferenceEquals(select.WhenFalse, no) &&
            ReferenceEquals(yes.Type, stringType) && ReferenceEquals(no.Type, stringType) &&
            Equals(yes.Value, left) && Equals(no.Value, right) && ReferenceEquals(condition.Type, boolType) &&
            (inversion == null || inversion.Op == HUnaryOp.LogicalNot && ReferenceEquals(inversion.Operand, flag)) &&
            ReferenceEquals(root.Variable, variable) && ReferenceEquals(root.Type, rootType) &&
            ReferenceEquals(variable.Type, rootType) && !variable.AddressTaken &&
            Shape(flag, layouts, sigs, false, out ExpressionLink[] now) && SameShape(shape, now) &&
            semantic(original) is { } rb && SameExpression(root, rb) &&
            semantic(ownerLoad) is { } ob && SameExpression(owner, ob) &&
            semantic(flagLoad) is { } fb && SameExpression(flag, fb) &&
            SelectLiteral(native.In[1], yes, semantic) && SelectLiteral(native.In[2], no, semantic);
        var proof = new SelectStringSourceRead(store, select, current);
        return current() ? proof : null;
    }

    private static bool SelectLiteral(Node native, HConst literal, Func<Node, HExpr?> semantic) =>
        native is { Op: Op.SlotValue, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: > 0 } &&
        semantic(native) is HConst { Value: string text } bound && ReferenceEquals(bound.Type, literal.Type) &&
        literal.Value is string expected && string.Equals(text, expected, StringComparison.Ordinal);

    private static bool SelectFieldAddress(Node address, out Node owner, out long offset)
    {
        owner = address; offset = 0;
        if (address is not { Op: Op.Add, Type: VT.I64, Dead: false, Aux: null, In.Length: 2 } ||
            address.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: >= 0 and <= 65536 })
            return false;
        owner = address.In[0]; offset = address.In[1].Imm;
        return owner is { Type: VT.I64, Dead: false };
    }

    private static bool ValidSelectStringSource(SelectStringSourceRead p, Node store, HExpr value) =>
        ReferenceEquals(p.Store, store) && ReferenceEquals(p.Value, value) && p.Current();
}
