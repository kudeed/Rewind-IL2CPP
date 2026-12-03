using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record FragmentWrite(HBlock Block, int Before, HStmt? Previous, ulong Address, int Start, int End);
    private sealed record FragmentField(int Offset, int Size, HExpr Destination, HExpr Source);
    private sealed record FragmentCopy(PendingCopy Copy, HVar Destination, HVar Source, int Offset);

    // A typed value path only: no heap receiver, pointer arithmetic, dereference, or union choice.
    private bool FragmentLocalPath(HExpr expression, out HVar root, out int offset, int depth = 0)
    {
        root = null!; offset = 0;
        if (depth > 16) return false;
        if (expression is HLocal local && IsStructType(local.Variable.Type) && !Open(local.Variable.Type))
        { root = local.Variable; return _p.Layouts.Of(root.Type).Known; }
        if (expression is not HField { Object: { Type: { } owner } parent } field ||
            !IsStructType(owner) || Open(owner) ||
            !FragmentLocalPath(parent, out root, out offset, depth + 1)) return false;
        TypeLayout layout = _p.Layouts.Of(owner);
        FieldSlot[] slots = layout.Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
        if (!layout.Known || slots.Length != 1 || slots[0].Offset < 0 || slots[0].Size <= 0 ||
            slots[0].Offset + slots[0].Size > layout.Size || field.Type?.Key != slots[0].Type.Key) return false;
        offset += slots[0].Offset;
        return offset <= 65536;
    }

    // Nested snapshots can describe the two halves of one reference field at different owner
    // levels. Rejoin them only through their actual captured source, never by equal type/size.
    private bool FragmentSource(HVar snapshot, out HVar root, out int offset)
    {
        root = null!; offset = 0;
        HExpr current = new HLocal(snapshot) { Type = snapshot.Type };
        var seen = new HashSet<HVar>();
        for (int depth = 0; depth < 16; depth++)
        {
            if (!FragmentLocalPath(current, out root, out int at) || !seen.Add(root)) return false;
            offset += at;
            HVar captured = root;
            var saved = _snapshots.Where(s => ReferenceEquals(s.Variable, captured)).ToArray();
            if (saved.Length == 0) return offset <= 65536;
            if (saved.Length != 1) return false;
            current = saved[0].Owner;
        }
        return false;
    }

    private bool FragmentFields(TypeSig type, HExpr destination, HExpr source, int at,
        List<FragmentField> fields, int depth = 0)
    {
        if (depth > 16 || fields.Count > 128 || Open(type) || !IsStructType(type)) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size is <= 0 or > 65536 || layout.Fields.Length == 0) return false;
        int end = 0;
        foreach (FieldSlot slot in layout.Fields.OrderBy(s => s.Offset))
        {
            if (slot.Offset < end || slot.Size <= 0 || slot.Offset + slot.Size > layout.Size ||
                slot.Offset > end && !IsPadding(type, end, slot.Offset - end)) return false;
            var target = new HField { Object = HirCopy.Of(destination), Field = slot.Field, DeclaringType = type, Type = slot.Type };
            var original = new HField { Object = HirCopy.Of(source), Field = slot.Field, DeclaringType = type, Type = slot.Type };
            if (IsStructType(slot.Type))
            {
                if (!FragmentFields(slot.Type, target, original, at + slot.Offset, fields, depth + 1)) return false;
            }
            else
            {
                var size = _p.Layouts.SizeOf(slot.Type);
                if (!size.Known || size.Size != slot.Size || slot.Size is not (1 or 2 or 4 or 8) ||
                    slot.Type is ByRefSig || Open(slot.Type)) return false;
                fields.Add(new(at + slot.Offset, slot.Size, target, original));
            }
            end = slot.Offset + slot.Size;
        }
        return end == layout.Size || IsPadding(type, end, layout.Size - end);
    }

    private bool ImmutableFragmentSource(HVar variable, HBlock destination,
        Dictionary<HBlock, Block> originals, out HBlock definitionBlock, out int definitionIndex)
    {
        definitionBlock = null!; definitionIndex = -1;
        if (_pendingCopies.Any(copy => FragmentLocalPath(copy.Destination, out HVar written, out _) &&
            ReferenceEquals(written, variable))) return false;
        foreach (HBlock block in _h.Blocks)
            for (int i = 0; i < block.Statements.Count; i++)
            {
                HStmt statement = block.Statements[i];
                if (statement is HAssign assignment &&
                    FragmentLocalPath(assignment.Target, out HVar assigned, out _) && ReferenceEquals(assigned, variable))
                {
                    if (assignment.Target is not HLocal || definitionBlock != null) return false;
                    definitionBlock = block; definitionIndex = i;
                }
                bool escapes = false;
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HAddressOf or HCall or HNewObject or HOpaque &&
                        ConstructorFolding.Mentions(expression, variable)) escapes = true;
                });
                if (escapes) return false;
            }
        if (definitionBlock == null || definitionBlock.Scope != -1 ||
            !originals.TryGetValue(definitionBlock, out Block? native) ||
            !originals.TryGetValue(destination, out Block? use) || !_cfg.Dominates(native, use)) return false;
        // One syntactic assignment inside a loop is not an immutable source.
        var pending = new Stack<Block>(native.Succs);
        var visited = new HashSet<Block>();
        while (pending.TryPop(out Block? block))
        {
            if (ReferenceEquals(block, native)) return false;
            if (!visited.Add(block)) continue;
            if (visited.Count > 4096) return false;
            foreach (Block next in block.Succs) pending.Push(next);
        }
        foreach (var saved in _snapshots)
            if (FragmentSource(saved.Variable, out HVar origin, out _) && ReferenceEquals(origin, variable) &&
                (!originals.TryGetValue(saved.Block, out Block? read) || !_cfg.Dominates(native, read) ||
                 ReferenceEquals(saved.Block, definitionBlock) && definitionIndex >= saved.After)) return false;
        return true;
    }

    private bool FragmentScalarRead(HExpr expression) => expression switch
    {
        HConst or HLocal or HArg => true,
        HField field => FragmentLocalPath(field, out _, out _),
        HUnary unary => FragmentScalarRead(unary.Operand),
        HBinary binary => IsPure(binary) && FragmentScalarRead(binary.Left) && FragmentScalarRead(binary.Right),
        HCompare comparison => FragmentScalarRead(comparison.Left) && FragmentScalarRead(comparison.Right),
        HConv conversion => conversion.Kind < HConvKind.OvfI1 && FragmentScalarRead(conversion.Operand),
        HSelect choice => FragmentScalarRead(choice.Condition) && FragmentScalarRead(choice.WhenTrue) && FragmentScalarRead(choice.WhenFalse),
        HTypeExpr { Op: HTypeOp.Default } => true,
        _ => false,
    };

    private bool FragmentWriteWindow(HBlock block, int first, int last, HVar destination, FragmentField field)
    {
        if (block.Scope != -1 || first < 0 || last < first || last > block.Statements.Count) return false;
        for (int i = first; i < last; i++)
        {
            // A delayed reference half must not cross a call, heap/pointer read, throw, branch,
            // aliased write, destination observation, or overwrite of the field being completed.
            if (block.Statements[i] is not HAssign assignment || !FragmentScalarRead(assignment.Value) ||
                ConstructorFolding.Mentions(assignment.Value, destination)) return false;
            if (assignment.Target is HLocal local)
            {
                if (ReferenceEquals(local.Variable, destination)) return false;
            }
            else if (!FragmentLocalPath(assignment.Target, out HVar written, out int at)) return false;
            else if (ReferenceEquals(written, destination))
            {
                var size = _p.Layouts.SizeOf(assignment.Target.Type!);
                if (!size.Known || at < field.Offset + field.Size && field.Offset < at + size.Size) return false;
            }
        }
        return true;
    }

    // Run before statement folding changes recorded positions. Whole PParts assignments stay
    // where they were; only fully covered missing fields are restored. No whole-struct write
    // can erase an independently changed field (for example a per-iteration area constraint).
    private void CompleteFragmentedFields()
    {
        if (_pendingCopies.Count == 0) return;
        var originals = _hblock.ToDictionary(p => p.Value, p => p.Key);
        var candidates = new List<FragmentCopy>();
        var rejected = new HashSet<HVar>();
        foreach (PendingCopy copy in _pendingCopies)
        {
            if (!FragmentLocalPath(copy.Destination, out HVar destination, out int at)) continue;
            if (!FragmentSource(copy.Snapshot, out HVar source, out int from) || from != at ||
                source.Type.Key != destination.Type.Key || ReferenceEquals(source, destination) || copy.Writes.Count == 0)
            { rejected.Add(destination); continue; }
            candidates.Add(new(copy, destination, source, at));
        }
        var insertions = new Dictionary<HBlock, List<(int Before, HStmt Statement)>>();
        var completed = new List<PendingCopy>();
        foreach (var group in candidates.GroupBy(c => c.Destination))
        {
            HVar destination = group.Key;
            FragmentCopy[] copies = group.ToArray();
            HVar source = copies[0].Source;
            if (rejected.Contains(destination) || copies.Any(c => !ReferenceEquals(c.Source, source))) continue;
            var writes = copies.SelectMany(c => c.Copy.Writes.Select(w =>
                new FragmentWrite(w.Block, w.Before, w.Previous, w.Address, w.Start + c.Offset, w.End + c.Offset))).ToArray();
            HBlock block = writes[0].Block;
            if (writes.Any(w => !ReferenceEquals(w.Block, block) || w.Before <= 0 || w.Before > block.Statements.Count ||
                !ReferenceEquals(w.Previous, block.Statements[w.Before - 1]) || w.Start < 0 || w.End <= w.Start ||
                w.End > _p.Layouts.Of(destination.Type).Size) ||
                !ImmutableFragmentSource(source, block, originals, out HBlock defined, out int definitionIndex) ||
                ReferenceEquals(defined, block) && writes.Min(w => w.Before) <= definitionIndex) continue;
            var fields = new List<FragmentField>();
            if (!FragmentFields(destination.Type, new HLocal(destination) { Type = destination.Type },
                new HLocal(source) { Type = source.Type }, 0, fields)) continue;
            var planned = new List<(int Before, HStmt Statement)>();
            bool valid = true;
            foreach (FragmentField field in fields)
            {
                FragmentWrite[] touching = writes.Where(w => w.Start < field.Offset + field.Size && field.Offset < w.End).ToArray();
                if (touching.Length == 0) continue;
                int covered = field.Offset;
                foreach (FragmentWrite write in touching.OrderBy(w => w.Start))
                {
                    if (write.Start > covered) break;
                    covered = Math.Max(covered, write.End);
                }
                int first = touching.Min(w => w.Before), last = touching.Max(w => w.Before);
                if (covered < field.Offset + field.Size || !FragmentWriteWindow(block, first, last, destination, field))
                { valid = false; break; }
                planned.Add((last, new HAssign(field.Destination, field.Source)
                { Address = touching.OrderBy(w => w.Before).Last().Address }));
            }
            if (!valid || planned.Count == 0) continue;
            if (!insertions.TryGetValue(block, out var into)) insertions[block] = into = [];
            into.AddRange(planned);
            completed.AddRange(copies.Select(c => c.Copy));
        }
        foreach (var (block, planned) in insertions)
            foreach (var position in planned.GroupBy(p => p.Before).OrderByDescending(p => p.Key))
                block.Statements.InsertRange(position.Key, position.Select(p => p.Statement));
        foreach (PendingCopy copy in completed) _pendingCopies.Remove(copy);
    }
}
