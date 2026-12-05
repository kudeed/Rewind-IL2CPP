using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, (HField Field, Func<bool> Bound)> _staticArrayOwners = [];

    // Reuse the captured owner; do not evaluate its static field/getter again.
    // The complete TypeInfo -> static_fields -> reference-slot path comes from
    // the existing original metadata and independent static-layout proofs.
    private bool OriginalStaticArrayOwner(Node load, HField source)
    {
        if (_staticArrayOwners.TryGetValue(load, out var previous))
            return ReferenceEquals(previous.Field, source) && previous.Bound();

        bool Valid(out MetadataStaticStoreBarrierProof.Path? path)
        {
            path = null;
            FieldDef field = source.Field;
            TypeDef owner = field.DeclaringType;
            if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
                load is not { Dead: false, Op: Op.Load, Type: VT.I64, Aux: null,
                    In.Length: 1, Addr: > 0, Block: { } block } ||
                !_fn.Blocks.Contains(block) || !block.Nodes.Contains(load) || !_cfg.IsReachable(block) ||
                !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, load) ||
                source.Object != null || source.Type is not TypeDefSig value ||
                value.Definition.IsValueType || value.Definition.IsInterface || value.Definition.IsGenericDefinition ||
                owner.IsValueType || owner.IsInterface || owner.IsGenericDefinition ||
                owner.Index < 0 || owner.Index >= _m.Types.Length || !ReferenceEquals(_m.Types[owner.Index], owner) ||
                value.Definition.Index < 0 || value.Definition.Index >= _m.Types.Length ||
                !ReferenceEquals(_m.Types[value.Definition.Index], value.Definition) ||
                !ReferenceEquals(value.Definition.Sig, value) ||
                field.Index < 0 || field.Index >= _m.Fields.Length || !ReferenceEquals(_m.Fields[field.Index], field) ||
                !ReferenceEquals(field.Type, source.Type) ||
                source.DeclaringType != null && !ReferenceEquals(source.DeclaringType, owner.Sig) ||
                CaptureMetadataStaticPath(load.In[0]) is not { } found ||
                !ReferenceEquals(found.Owner, owner.Sig) ||
                found.Root is not { Dead: false, Op: Op.SlotValue, Type: VT.I64, Aux: null, In.Length: 0 } ||
                found.RootIdentity != "TypeInfo:" + owner.Sig.Key ||
                found.Steps.Length != 1 || found.Steps[0].Role != "Il2CppClass.static_fields" ||
                found.Steps[0].Identity != owner.Sig.Key || found.Steps[0].Offset != _p.Klass.StaticFields ||
                !ReferenceConstrainedStaticLayout.TryField(found.Owner, field, source.Type,
                    found.FieldOffset, _p.Layouts, _m.Sigs)) return false;
            Node step = found.Steps[0].Load;
            if (step is not { Dead: false, Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1, Block: { } before } ||
                !_fn.Blocks.Contains(before) || !before.Nodes.Contains(step) ||
                !_cfg.IsReachable(before) || before.Scope != block.Scope ||
                (ReferenceEquals(before, block)
                    ? before.Nodes.IndexOf(step) >= before.Nodes.IndexOf(load)
                    : !_cfg.Dominates(before, block))) return false;
            path = found;
            return true;
        }

        if (!Valid(out var initial)) return false;
        MetadataStaticStoreBarrierProof.Path captured = initial!;
        FieldDef field = source.Field;
        TypeDef owner = field.DeclaringType, valueType = source.Type!.Definition!;
        TypeSig ownerSig = owner.Sig, valueSig = source.Type!;
        TypeSig? declaring = source.DeclaringType, ownerBase = owner.BaseType, valueBase = valueType.BaseType;
        uint ownerFlags = owner.Flags, valueFlags = valueType.Flags;
        int ownerIndex = owner.Index, valueIndex = valueType.Index, packing = owner.PackingSize;
        var sizes = owner.Sizes;
        var assembly = owner.Assembly;
        string assemblyName = assembly.Name, imageName = assembly.ImageName;
        string ownerName = owner.Name, ownerNamespace = owner.Namespace, ownerKey = ownerSig.Key;
        string valueName = valueType.Name, valueNamespace = valueType.Namespace, valueKey = valueSig.Key;
        var ownerGenerics = owner.GenericParameters;
        var valueGenerics = valueType.GenericParameters;
        FieldDef[] fieldArray = owner.Fields;
        var fields = fieldArray.Select(f => (Field: f, f.Index, f.Name, f.Token, f.Attrs, f.Offset,
            f.Type, f.DeclaringType)).ToArray();
        int staticFieldsOffset = _p.Klass.StaticFields;
        var checks = new List<Func<bool>>();
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>(); pending.Push(load);
        while (pending.Count != 0)
        {
            Node node = pending.Pop();
            if (!seen.Add(node)) continue;
            if (seen.Count > 32 || node.Dead || node.Aux != null || node.Type != VT.I64 ||
                node.Op is not (Op.Load or Op.Add or Op.Sub or Op.Const or Op.SlotValue)) return false;
            Op op = node.Op; VT type = node.Type; long immediate = node.Imm;
            ulong address = node.Addr; Block? block = node.Block;
            Node[] inputArray = node.In, inputs = [.. node.In];
            checks.Add(() => !node.Dead && node.Op == op && node.Type == type && node.Imm == immediate &&
                node.Addr == address && node.Aux == null && ReferenceEquals(node.Block, block) &&
                ReferenceEquals(node.In, inputArray) && node.In.SequenceEqual(inputs));
            foreach (Node input in inputs) pending.Push(input);
        }
        bool Bound()
        {
            if (!ReferenceEquals(source.Field, field) || source.Object != null ||
                !ReferenceEquals(source.Type, valueSig) || !ReferenceEquals(source.DeclaringType, declaring) ||
                !ReferenceEquals(field.DeclaringType, owner) || owner.Index != ownerIndex || owner.Flags != ownerFlags ||
                valueType.Index != valueIndex || valueType.Flags != valueFlags ||
                !ReferenceEquals(owner.Sig, ownerSig) || !ReferenceEquals(valueType.Sig, valueSig) ||
                owner.Sig.Key != ownerKey || valueSig.Key != valueKey ||
                owner.Name != ownerName || owner.Namespace != ownerNamespace ||
                valueType.Name != valueName || valueType.Namespace != valueNamespace ||
                !ReferenceEquals(owner.BaseType, ownerBase) || !ReferenceEquals(valueType.BaseType, valueBase) ||
                !ReferenceEquals(owner.Assembly, assembly) || assembly.Name != assemblyName || assembly.ImageName != imageName ||
                !ReferenceEquals(owner.GenericParameters, ownerGenerics) || ownerGenerics.Length != 0 ||
                !ReferenceEquals(valueType.GenericParameters, valueGenerics) || valueGenerics.Length != 0 ||
                owner.PackingSize != packing || owner.Sizes != sizes ||
                !ReferenceEquals(owner.Fields, fieldArray) || !owner.Fields.SequenceEqual(fields.Select(f => f.Field)) ||
                fields.Any(f => f.Field.Index != f.Index || f.Field.Name != f.Name || f.Field.Token != f.Token ||
                    f.Field.Attrs != f.Attrs || f.Field.Offset != f.Offset ||
                    !ReferenceEquals(f.Field.Type, f.Type) || !ReferenceEquals(f.Field.DeclaringType, f.DeclaringType)) ||
                _p.Klass.StaticFields != staticFieldsOffset || !checks.All(check => check()) ||
                !Valid(out var current) || current == null) return false;
            return ReferenceEquals(current.Root, captured.Root) && current.RootIdentity == captured.RootIdentity &&
                ReferenceEquals(current.Owner, captured.Owner) && current.FieldOffset == captured.FieldOffset &&
                current.Steps.Length == 1 && ReferenceEquals(current.Steps[0].Load, captured.Steps[0].Load) &&
                current.Steps[0].Role == captured.Steps[0].Role &&
                current.Steps[0].Offset == captured.Steps[0].Offset &&
                current.Steps[0].Identity == captured.Steps[0].Identity;
        }
        if (!Bound()) return false;
        _staticArrayOwners.Add(load, (source, Bound));
        return true;
    }
}
