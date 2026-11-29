using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly record struct FrameCopyTypeKey(Block Block, int Start, Node Source, long SourceOffset, string Type);
    private sealed class FrameCopyType(TypeSig type, int size)
    {
        public readonly TypeSig Type = type;
        public readonly bool[] Bytes = new bool[size];
        public readonly HashSet<Node> Stores = [];
    }
    private readonly Dictionary<FrameCopyTypeKey, FrameCopyType> _frameCopyTypes = [];

    // A compiler can save a struct in pieces while overwriting its original fields between those
    // reads. Such a sequence must not become one later/earlier whole-value read. Its complete copied
    // layout still identifies the destination storage, without moving or deleting any operation.
    private void ObserveFrameCopyType(Node store)
    {
        if (NoCopyTypes || _frameCopyTypes.Count >= 512 || _fn.TryRegions.Count != 0 || store.Block == null ||
            store.Op != Op.Store || store.In.Length != 2 ||
            store.In[1] is not { Op: Op.Load, In.Length: 1, Dead: false } load ||
            !ReferenceDefinitionDominates(load, store) ||
            StackOffsetOf(store.In[0], 0) is not int destination || destination >= 0 ||
            StackOffsetOf(load.In[0], 0) != null) return;
        int width = load.Type.Bytes();
        if (width is not (1 or 2 or 4 or 8) || store.In[1].Type.Bytes() != width ||
            !PlainMemoryPartOperation(load, width) || !PlainMemoryPartOperation(store, width)) return;
        AddressParts source = Decompose(load.In[0]);
        if (source.Base == null || source.Index != null || source.Scale < 0) return;
        TypeSig? type = source.BaseSem switch
        {
            SRef reference => reference.Type,
            SVal { Type: ByRefSig reference } => reference.ElementType,
            SVal { Type: PointerSig pointer } => pointer.ElementType,
            SVal { Type: { } value } when IsReference(value) => value,
            SNewObject value => value.Type,
            _ => null,
        };
        long inside = source.Offset;
        for (int depth = 0; depth < 16 && type != null; depth++)
        {
            if (!Nameable(type) || Open(type) || inside < 0 || inside > int.MaxValue ||
                _p.Layouts.Of(type) is not { Known: true, Size: > 0 } layout ||
                width > (long)layout.Size - inside) break;
            if (IsStructType(type) && layout.Size is > 8 and <= 4096 &&
                RuntimeIndependentStorage(type, unmanaged: true))
            {
                long start = (long)destination - inside;
                if (start >= int.MinValue && start < 0 && start + layout.Size <= 0)
                {
                    var key = new FrameCopyTypeKey(store.Block, (int)start, source.Base, source.Offset - inside, type.Key);
                    if (!_frameCopyTypes.TryGetValue(key, out FrameCopyType? copy))
                        _frameCopyTypes[key] = copy = new(type, layout.Size);
                    for (int b = (int)inside; b < inside + width; b++) copy.Bytes[b] = true;
                    copy.Stores.Add(store);
                }
            }
            FieldSlot[] fields = layout.Fields.Where(field => field.Offset <= inside && field.Size > 0 &&
                inside + width <= (long)field.Offset + field.Size && field.Offset >= 0 &&
                (long)field.Offset + field.Size <= layout.Size).ToArray();
            if (fields.Length != 1 || _p.Layouts.SizeOf(fields[0].Type) is not { Known: true } fieldSize ||
                fieldSize.Size != fields[0].Size) break;
            inside -= fields[0].Offset;
            type = fields[0].Type;
        }
    }

    private void RefineCopiedFrameTypes()
    {
        if (NoCopyTypes || _frameCopyTypes.Count == 0) return;
        var complete = _frameCopyTypes.Where(pair => pair.Value.Bytes.All(covered => covered))
            .GroupBy(pair => pair.Key.Start)
            .Select(group => group.OrderByDescending(pair => pair.Value.Bytes.Length).ToArray())
            .Where(group => group.Where(pair => pair.Value.Bytes.Length == group[0].Value.Bytes.Length)
                .Select(pair => pair.Value.Type.Key).Distinct().Count() == 1)
            .Select(group => group[0]).OrderByDescending(pair => pair.Value.Bytes.Length).ToArray();
        bool ExactView(TypeSig enclosing, int inside, TypeSig expected)
        {
            if (_p.Layouts.SizeOf(expected) is not { Known: true, Size: > 0 } extent) return false;
            for (int depth = 0; depth < 16; depth++)
            {
                if (inside == 0 && enclosing.Key == expected.Key) return true;
                if (!IsStructType(enclosing) || _p.Layouts.Of(enclosing) is not { Known: true } layout) return false;
                FieldSlot[] fields = layout.Fields.Where(field => field.Offset <= inside && field.Offset >= 0 &&
                    inside + (long)extent.Size <= (long)field.Offset + field.Size &&
                    (long)field.Offset + field.Size <= layout.Size).ToArray();
                if (fields.Length != 1) return false;
                inside -= fields[0].Offset; enclosing = fields[0].Type;
            }
            return false;
        }
        var selected = new List<(int Start, int End)>();
        foreach (var (key, copy) in complete)
        {
            int start = key.Start, end = start + copy.Bytes.Length;
            if (selected.Any(prior => prior.Start < end && start < prior.End) ||
                FrameConflicts.Any(at => at >= start && at < end) ||
                _frameTypes.Concat(RefinedFrameTypes).Any(pair => pair.Key < end &&
                    (long)pair.Key + Math.Max(1, _p.Layouts.SizeOf(pair.Value).Size) > start &&
                    (pair.Key < start || !ExactView(copy.Type, pair.Key - start, pair.Value)))) continue;

            // A competing complete copy or an address parked in memory could refer to another
            // lifetime/alias. Keep the existing conflict machinery rather than assigning it this view.
            bool invalid = _frameCopyTypes.Any(pair => pair.Key.Start < end &&
                (long)pair.Key.Start + pair.Value.Bytes.Length > start && pair.Value.Bytes.All(x => x) &&
                (pair.Key.Start < start || (long)pair.Key.Start + pair.Value.Bytes.Length > end ||
                 !ExactView(copy.Type, pair.Key.Start - start, pair.Value.Type)));
            foreach (Block block in _fn.Blocks)
            {
                if (invalid) break;
                foreach (Node node in block.Nodes)
                {
                    if (node.Dead || node.Op != Op.Store || node.In.Length != 2) continue;
                    if (ContainsFixedFrame(node.In[1]))
                    {
                        FrameOffsetProof? exported = FrameOffsets(node.In[1], node);
                        if (exported is not { Frame: true } || exported.Range.Low < end) { invalid = true; break; }
                    }
                    if (StackOffsetOf(node.In[0], 0) is not int at ||
                        at >= end || (long)at + node.In[1].Type.Bytes() <= start || copy.Stores.Contains(node)) continue;
                    if (at < start || (long)at + node.In[1].Type.Bytes() > end ||
                        !node.In[1].IsConstValue(0) && !IndexedFrameScalar(node.In[1], start, end, node, []))
                    { invalid = true; break; }
                }
            }
            if (invalid) continue;
            selected.Add((start, end));
            if (_frameTypes.TryGetValue(start, out TypeSig? current) && current.Key == copy.Type.Key) continue;
            foreach (int inner in RefinedFrameTypes.Keys.Where(at => at >= start && at < end).ToArray())
                RefinedFrameTypes.Remove(inner); // every removed view was proved an exact inline field above
            RefinedFrameTypes[start] = copy.Type;
            FrameTypesRefined = true; // reuse HIR convergence; native memory operations stay untouched
        }
    }
}
