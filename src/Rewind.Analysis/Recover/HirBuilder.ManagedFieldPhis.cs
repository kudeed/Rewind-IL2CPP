using Rewind.Analysis.Hir;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly HashSet<Node> _managedFieldAddressPhis = [];

    // A loop can start at &Type.head and continue at &current.next. The merge is a
    // managed reference to a reference field, not either field's value or its metadata
    // descriptor. Establish the type before frame/call peeks can cache an untyped load.
    private void PlanManagedFieldAddressPhis()
    {
        if (!MergedAddresses || NoMergedAddresses || NoStaticRefs) return;
        var cfg = new Cfg(_fn);
        foreach (Block block in _fn.Blocks)
            foreach (Node phi in block.Phis)
            {
                if (!ValidManagedFieldPhi(phi, cfg) || phi.Dead || phi.Type.Bytes() != _ptr || phi.In.Length is < 2 or > 8 ||
                    phi.In.Length != block.Preds.Count || !FieldAddressReadAtMerge(phi, block) ||
                    ManagedFieldPointee(phi) is not { } element)
                    continue;
                TypeSig reference = _m.Sigs.ByRef(element);
                HVar variable = _h.NewLocal(reference, "m");
                _phiVar[phi] = variable;
                _phiOfVar[variable] = phi;
                _mergedAddresses.Add(phi);
                MergedAddressVariables.Add(variable);
                _managedFieldAddressPhis.Add(phi);
                _sem[phi] = new SVal(new HLocal(variable) { Type = reference });
            }
    }

    private bool ValidManagedFieldPhi(Node phi, Cfg cfg) =>
        phi is { Op: Op.Phi, Dead: false, Type: VT.I64, Block: { } block } &&
        _fn.Blocks.Contains(block) && block.Phis.Contains(phi) && cfg.IsReachable(block) &&
        phi.In.Length is >= 2 and <= 8 && phi.In.Length == block.Preds.Count &&
        block.Preds.Distinct().Count() == block.Preds.Count &&
        block.Preds.All(p => _fn.Blocks.Contains(p) && cfg.IsReachable(p) && p.Succs.Contains(block)) &&
        phi.In.All(n => !n.Dead && n.Type == VT.I64) && GroundedIndexGraph(phi);

    // Taking an instance field address may itself null-check. Restrict this new type proof
    // to a merge whose first potentially observable operation already dereferences it, in
    // the same exception scope as every incoming edge. No call/store/check moves ahead of it.
    private bool FieldAddressReadAtMerge(Node phi, Block block)
    {
        if (block.Preds.Any(p => p.Scope != block.Scope) ||
            block.Phis.Count(p => !p.Dead && p.Type != VT.Flags) != 1) return false;
        foreach (Node node in block.Nodes)
        {
            if (node.Dead) continue;
            if (node.Op == Op.Load && node.In.Length == 1 && ReferenceEquals(node.In[0], phi))
                return OrdinaryFieldReferenceLoad(node);
            if (node.Op is not (Op.Const or Op.Param or Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or Op.Xor or
                Op.Shl or Op.ShrU or Op.ShrS or Op.Neg or Op.Not or Op.Trunc or Op.ZExt or Op.SExt or Op.Concat or
                Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU or Op.Select)) return false;
        }
        return false;
    }

    private TypeSig? ManagedFieldPointee(Node root)
    {
        // A concrete static field anchors the proof. A self-referential load/add cycle
        // alone supplies no type, nor does the signature of a later consumer.
        TypeSig? candidate = null;
        var anchors = new HashSet<Node>();
        bool FindAnchors(Node node, int depth)
        {
            if (depth > 16 || node.Dead || node.Type != VT.I64) return false;
            if (!anchors.Add(node)) return true;
            if (node.Op == Op.Phi)
                return ValidManagedFieldPhi(node, new Cfg(_fn)) && node.In.All(input => FindAnchors(input, depth + 1));
            if (ManagedStaticField(node) is not { } field) return true;
            if (candidate != null && candidate.Key != field.Key) return false;
            candidate = field;
            return true;
        }
        if (!FindAnchors(root, 0) || candidate == null) return null;

        var visiting = new HashSet<Node>();
        int budget = 128;
        TypeSig? AddressType(Node node)
        {
            if (--budget < 0 || node.Dead || node.Type.Bytes() != _ptr) return null;
            if (ReferenceEquals(node, root)) return candidate;
            if (_sem.TryGetValue(node, out Sem? known))
            {
                if (known is SRef reference && ManagedReferenceType(reference.Type)) return reference.Type;
                if (known is SVal { Type: ByRefSig byref } && ManagedReferenceType(byref.ElementType)) return byref.ElementType;
            }
            if (ManagedStaticField(node) is { } field) return field;
            if (!visiting.Add(node)) return null;
            try
            {
                if (node.Op == Op.Phi && ValidManagedFieldPhi(node, new Cfg(_fn)))
                {
                    TypeSig? common = null;
                    foreach (Node input in node.In)
                    {
                        TypeSig? incoming = AddressType(input);
                        if (incoming == null || common != null && common.Key != incoming.Key) return null;
                        common = incoming;
                    }
                    return common;
                }
                if (!ManagedFieldOffset(node, out Node owner, out long offset) ||
                    ValueType(owner) is not { } ownerType) return null;
                return ExactManagedReferenceField(ownerType, offset, false);
            }
            finally { visiting.Remove(node); }
        }
        TypeSig? ValueType(Node node)
        {
            if (--budget < 0 || node.Dead || node.Type.Bytes() != _ptr) return null;
            if (_sem.TryGetValue(node, out Sem? known) && known is SVal { Type: { } type } &&
                ManagedReferenceType(type)) return type;
            // Read exactly the complete reference word at the proven address. This is
            // a type query only: do not Eval/cache the load or move it across a call.
            return OrdinaryFieldReferenceLoad(node) ? AddressType(node.In[0]) : null;
        }
        foreach (Node input in root.In)
            if (AddressType(input) is not { } incoming || incoming.Key != candidate.Key) return null;
        return candidate;
    }

    private static bool ManagedFieldClosedSignature(TypeSig type, int budget = 32) => budget > 0 && type switch
    {
        PrimitiveSig => true,
        TypeDefSig t => t.Definition.GenericParameters.Length == 0,
        GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(a => ManagedFieldClosedSignature(a, budget - 1)),
        SzArraySig a => ManagedFieldClosedSignature(a.ElementType, budget - 1),
        ArraySig a => ManagedFieldClosedSignature(a.ElementType, budget - 1),
        PointerSig p => ManagedFieldClosedSignature(p.ElementType, budget - 1),
        ByRefSig r => ManagedFieldClosedSignature(r.ElementType, budget - 1),
        _ => false
    };

    private bool ManagedReferenceType(TypeSig type) =>
        IsReference(type) && Nameable(type) && ManagedFieldClosedSignature(type) &&
        _p.Layouts.SizeOf(type) is { Known: true } size && size.Size == _ptr;

    private static bool ManagedFieldOffset(Node node, out Node owner, out long offset)
    {
        owner = node;
        offset = 0;
        if (node.Op != Op.Add || node.In.Length != 2) return false;
        if (node.In[1].IsConst) { owner = node.In[0]; offset = IrBuilder.SImm(node.In[1]); return true; }
        if (node.In[0].IsConst) { owner = node.In[1]; offset = IrBuilder.SImm(node.In[0]); return true; }
        return false;
    }

    private TypeSig? ManagedStaticField(Node address)
    {
        long offset = 0;
        Node data = address;
        if (ManagedFieldOffset(address, out Node start, out long displacement))
        {
            data = start;
            offset = displacement;
        }
        TypeSig? owner = _sem.GetValueOrDefault(data) is SStatics statics ? statics.Type : null;
        if (owner == null && OrdinaryFieldReferenceLoad(data) &&
            ManagedFieldOffset(data.In[0], out Node klass, out long member) && member == _p.Klass.StaticFields)
        {
            Sem? meaning = _sem.GetValueOrDefault(klass);
            if (meaning == null && klass.Op == Op.SlotValue) meaning = SlotSem(klass);
            if (meaning == null && OrdinaryFieldReferenceLoad(klass) && klass.In is [{ IsConst: true } slot])
            {
                if (_p.Defaults.Slots.TryGetValue(slot.UImm, out TypeDef? definition)) meaning = new SKlass(definition.Sig);
                else if (_m.ResolveUsageSlot(slot.UImm) is { Kind: UsageKind.TypeInfo, Type: { } type }) meaning = new SKlass(type);
            }
            if (meaning is SKlass known) owner = known.Type;
        }
        return owner == null ? null : ExactManagedReferenceField(owner, offset, true);
    }

    private TypeSig? ExactManagedReferenceField(TypeSig owner, long offset, bool isStatic, FieldDef? required = null)
    {
        if (offset < 0 || offset > int.MaxValue || !Nameable(owner) ||
            !ManagedFieldClosedSignature(owner) || owner.Definition is not { IsValueType: false, IsInterface: false })
            return null;
        var fields = new List<FieldSlot>();
        var seen = new HashSet<TypeDef>();
        for (TypeSig? current = owner; current?.Definition is { } definition;)
        {
            if (seen.Count >= 32 || !seen.Add(definition) || !ManagedFieldClosedSignature(current)) return null;
            if (isStatic) fields.AddRange(_p.Layouts.Statics(current));
            else
            {
                if (_p.Layouts.Of(current) is not { Known: true } layout) return null;
                fields.AddRange(layout.Fields);
            }
            if (isStatic || definition.BaseType == null) break;
            current = _m.Sigs.Substitute(definition.BaseType, current is GenericInstSig g ? g.Arguments : [], []);
        }
        FieldSlot? match = null;
        foreach (FieldSlot field in fields)
        {
            if (field.Size <= 0 || _p.Layouts.SizeOf(field.Type) is not { Known: true } size || size.Size != field.Size)
                return null;
            if (offset >= (long)field.Offset + field.Size || offset + _ptr <= field.Offset) continue;
            if (match != null || field.Offset != offset || field.Size != _ptr || field.Field.IsStatic != isStatic ||
                field.Field.IsLiteral || !ManagedReferenceType(field.Type)) return null;
            match = field;
        }
        return match is { } exact && (required == null || ReferenceEquals(exact.Field, required)) ? exact.Type : null;
    }

    private bool OrdinaryFieldReferenceLoad(Node node)
    {
        if (node.Dead || !PlainMemoryPartOperation(node, 8) || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || node.Op != Op.Load || node.Type != VT.I64 ||
            node.In.Length != 1 || node.Addr == 0 || !_m.Image.TrySpan(node.Addr, 4, out _)) return false;
        A64Instruction instruction = A64Decoder.Decode(_m.Image.U32(node.Addr), node.Addr);
        return instruction.Op == A64Op.Ldr && !instruction.Vector && !instruction.Signed && instruction.Size == 8 &&
            instruction.Mode is not (A64Mode.PreIndex or A64Mode.PostIndex);
    }

    private bool IsManagedFieldPhiReference(HVar variable) =>
        _phiOfVar.TryGetValue(variable, out Node? phi) && _managedFieldAddressPhis.Contains(phi);

    // Recheck the final HIR definition, after folds and owner refinement. Only a real
    // complete reference field is a target; a numeric address or a reread owner is not.
    private bool ManagedFieldMergeTarget(HExpr location, TypeSig element)
    {
        if (location is not HField field || field.Type?.Key != element.Key || !ManagedReferenceType(element)) return false;
        TypeSig owner = field.DeclaringType ?? field.Field.DeclaringType.Sig;
        bool isStatic = field.Object == null;
        if (field.Field.IsStatic != isStatic || !ReferenceEquals(owner.Definition, field.Field.DeclaringType)) return false;
        if (!isStatic && (field.Object is not (HLocal or HArg) || field.Object.Type is not { } actual ||
            !ManagedReferenceType(actual) || !IsAssignable(actual, owner))) return false;
        IEnumerable<FieldSlot> fields = isStatic ? _p.Layouts.Statics(owner) : _p.Layouts.Of(owner).Fields;
        FieldSlot[] matches = fields.Where(slot => ReferenceEquals(slot.Field, field.Field)).ToArray();
        return matches.Length == 1 && ExactManagedReferenceField(owner, matches[0].Offset, isStatic, field.Field)?.Key == element.Key;
    }
}
