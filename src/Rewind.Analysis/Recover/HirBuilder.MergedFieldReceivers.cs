using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A common receiver need not be an object phi: the same SSA object can
    // reach a compiler-shared tail after different successful native casts.
    // Request the existing whole-block split; do not speculate either field or
    // add a new runtime type test. The next ordinary HIR build uses each edge's
    // original cast proof and replaces this build's unresolved diagnostics.
    public HashSet<Block> MergedFieldReceivers { get; } = [];

    private bool PlanMergedCheckedFieldReceiver(Node obj, TypeSig staticType, int offset, int size)
    {
        if (NoCheckedFieldReceivers || size is not (1 or 2 or 4 or 8) || offset < _header ||
            staticType is not TypeDefSig
            { Definition: { IsValueType: false, IsInterface: false, IsGenericDefinition: false } source } ||
            _cfg == null || _block is not { } join || !_cfg.IsReachable(join) ||
            _node is not { Op: Op.Load or Op.Store, Block: { } site, Dead: false } || !ReferenceEquals(site, join) ||
            !join.Nodes.Contains(_node) || _node.In.Length != (_node.Op == Op.Load ? 1 : 2) ||
            (_node.Op == Op.Load ? _node.Type : _node.In[1].Type).Bytes() != size ||
            !ClassMerges.CanSplitCheckedReceiverBlock(_fn, join)) return false;
        var candidates = new Dictionary<string, TypeDefSig>();
        foreach (CastFact fact in _l.Normalization.Casts)
            if (ReferenceEquals(fact.Object, obj) && EvalKlass(fact.Klass) is TypeDefSig candidate &&
                candidate.Definition is { IsValueType: false, IsInterface: false, IsGenericDefinition: false } owner &&
                !ReferenceEquals(owner, source) && IsNonGenericReceiverOwner(owner, source))
                candidates.TryAdd(candidate.Key, candidate);
        if (candidates.Count < 2 || candidates.Count > 32) return false;
        var selected = new HashSet<string>();
        TypeSig? fieldType = null;
        foreach (Block predecessor in join.Preds)
        {
            TypeDefSig? checkedAs = null;
            foreach (TypeDefSig candidate in candidates.Values)
            {
                if (!CheckedReceiverAtExit(obj, candidate, predecessor)) continue;
                // The type proof is selected before field offsets are inspected.
                // Two proven types on one edge cannot be resolved by its layout.
                if (checkedAs != null) return false;
                checkedAs = candidate;
            }
            if (checkedAs == null) return false;
            TypeLayout layout = _p.Layouts.Of(checkedAs);
            if (!layout.Known || (long)offset + size > layout.Size) return false;
            FieldSlot[] touching = layout.Fields.Where(f =>
                (long)f.Offset < (long)offset + size && (long)offset < (long)f.Offset + f.Size).ToArray();
            if (touching.Length != 1) return false;
            FieldSlot field = touching[0];
            if (field.Offset != offset || field.Size != size || field.Field.Offset != offset || field.Field.IsStatic ||
                (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                !ReferenceEquals(field.Field.DeclaringType, checkedAs.Definition) ||
                field.Type.Key != field.Field.Type.Key || Open(field.Type) ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true, Size: > 0 } extent || extent.Size != size ||
                !MergedReceiverScalar(field.Type) || fieldType != null && fieldType.Key != field.Type.Key) return false;
            fieldType = field.Type;
            selected.Add(checkedAs.Key);
        }
        if (selected.Count < 2) return false;
        MergedFieldReceivers.Add(join);
        return true;
    }

    private static bool MergedReceiverScalar(TypeSig type) => type.Definition is { IsEnum: true } ||
        type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 };

    // The existing per-use receiver rule, queried at an incoming block's exit.
    // Unlike a speculative same-block read, no SafeToReorder escape is allowed:
    // that edge must have actually completed the check before its terminator.
    private bool CheckedReceiverAtExit(Node obj, TypeSig required, Block predecessor)
    {
        if (!_cfg.IsReachable(predecessor) || predecessor.Terminator is not { } last) return false;
        int exit = predecessor.Nodes.IndexOf(last);
        if (exit < 0) return false;
        var checks = new HashSet<Block>();
        foreach (CastFact fact in _l.Normalization.Casts)
        {
            if (!ReferenceEquals(fact.Object, obj) || !_fn.Blocks.Contains(fact.At) || !_cfg.IsReachable(fact.At) ||
                EvalKlass(fact.Klass) is not { } type || type.Key != required.Key) continue;
            if (ReferenceEquals(fact.At, predecessor) && CheckPosition(predecessor, fact.From, fact.Over) <= exit) return true;
            checks.Add(fact.At);
        }
        if (checks.Count == 0) return false;
        var seen = new HashSet<Block>();
        var pending = new Stack<Block>(); pending.Push(_fn.Entry);
        while (pending.TryPop(out Block? block))
        {
            if (!seen.Add(block)) continue;
            if (ReferenceEquals(block, predecessor)) return false;
            if (checks.Contains(block)) continue;
            foreach (Block successor in block.Succs) pending.Push(successor);
        }
        return true;
    }
}
