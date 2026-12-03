using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;
using FrameCopyState = Rewind.Analysis.Recover.ManagedFrameSingleReferenceCopyBarrierProof.FrameState;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedRetainedReferenceStoreBarrierProof
{
    internal sealed record FrameCopySnapshot(HLocal Local, HField Field, HAssign Definition);
    internal sealed record FrameCopyWitness(FrameLocalWitness First, FrameLocalWitness Second,
        Node TailStore, HAssign TailAssignment, HLocal TailTarget, HConv TailValue, HConv TailBits,
        HLocal Source, TypeSig SourceType, int SourceOffset, int TargetOffset, int SecondOffset, int TailOffset,
        HField[] Fields, FrameCopySnapshot[] Snapshots, HBlock Current, int Scope,
        FrameCopyState Frame, Func<bool> Bound, Func<bool> MetadataUnchanged,
        FrameZeroNative[] Native, KeyValuePair<int, TypeSig>[] Types,
        KeyValuePair<(int Offset, string TypeKey), HVar>[] Variables, TypeSig[] VariableTypes,
        KeyValuePair<int, int>[] RawCells);


    // Parts materialization preserves its original HField assignment, but unlike SVal
    // materialization it does not register _fieldTemps. Bind only that exact short lane.
    internal static FrameCopySnapshot? CaptureFrameCopyPartsSnapshot(SParts parts, HLocal local,
        Node load, HAssign[] definitions, SigFactory sigs)
    {
        TypeSig shortType = sigs.Primitive(Il2CppTypeEnum.I2);
        if (local.Variable.AddressTaken || !ReferenceEquals(local.Type, shortType) ||
            !ReferenceEquals(local.Variable.Type, shortType) ||
            load is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1, Addr: > 0 } ||
            parts.Size != 8 || parts.Parts.Count != 1 ||
            parts.Parts[0] is not { Offset: 0, Size: 2 } part || !ReferenceEquals(part.Value, local) ||
            definitions.Length != 1 ||
            definitions[0] is not { Target: HLocal target, Value: HField { Object: HLocal } field } definition ||
            !ReferenceEquals(target.Variable, local.Variable) || !ReferenceEquals(target.Type, shortType) ||
            !ReferenceEquals(field.Type, shortType) || !ReferenceEquals(field.Field.Type, shortType) ||
            field.Field.IsStatic || definition.Address != load.Addr) return null;
        return new(local, field, definition);
    }

    // One complete 24-byte frame value, with exactly two GC words and a short tail.
    // Each destination is an independently owned 8-byte logical cell: StackSplitting
    // can move the three lifetimes separately. Native PC/word order stays exact.
    // All loads and all three assignments remain. Only the later mark-only call can go.
    internal static FrameCopyWitness? RecordFrameCopy(FrameLocalWitness first, FrameLocalWitness second,
        Node tailStore, HAssign tailAssignment, HLocal source, int sourceOffset,
        HField[] fields, FrameCopySnapshot[] snapshots, HBlock current, FrameCopyState frame,
        Il2CppModel model, Func<bool> bound)
    {
        if (source.Type is not { IsValueType: true } sourceType || fields.Length != 3 || snapshots.Length != 2 ||
            tailAssignment.Target is not HLocal target ||
            tailAssignment.Value is not HConv { Kind: HConvKind.U8, Operand: HConv { Kind: HConvKind.U2 } bits } value ||
            tailStore.In.Length != 2 || first.Store.In.Length != 2 || second.Store.In.Length != 2 ||
            !At(tailStore.In[0], first.Stack, out long tailOffset) || tailOffset < int.MinValue || tailOffset > -8 ||
            frame.Types.Count > 96 || frame.Variables.Count > 96)
            return null;
        TypeSig[] roots = [sourceType, .. frame.Types.Values, .. frame.Variables.Values.Select(v => v.Type)];
        Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(first.Layouts, roots);
        Func<bool>? extents = ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, first.Layouts, roots);
        if (metadata == null || extents == null ||
            FrameCopyNodes([first.Store, second.Store, tailStore], first.Stack) is not { } nodes) return null;
        var proof = new FrameCopyWitness(first, second, tailStore, tailAssignment, target, value, bits,
            source, sourceType, sourceOffset, first.Offset, second.Offset, (int)tailOffset, fields.ToArray(), snapshots.ToArray(), current,
            current.Scope, frame, bound, () => metadata() && extents(),
            nodes.Select(n => new FrameZeroNative(n, n.Op, n.Type, n.Imm, n.In.ToArray(), n.Block, n.Addr)).ToArray(),
            frame.Types.ToArray(), frame.Variables.ToArray(), frame.Variables.Values.Select(v => v.Type).ToArray(),
            frame.RawCells.ToArray());
        return ValidFrameCopy(proof, out _) ? proof : null;
    }

    internal static bool CanElide(FrameCopyWitness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!ValidFrameCopy(p, out Block? block) || !ReferenceEquals(current, p.Current) ||
            address == null || call is not { Type: VT.None, Dead: false } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.First.Stack, out long marked) || marked != p.TargetOffset) return false;
        int before = block!.Nodes.IndexOf(p.TailStore), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        foreach (Node node in p.First.Blocks.SelectMany(b => b.Nodes))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;
        return true;
    }

    private static bool ValidFrameCopy(FrameCopyWitness p, out Block? block)
    {
        block = null;
        if (!p.Bound() || !p.MetadataUnchanged() ||
            !ValidateFrameLocal(p.First, out Block? native) || !ValidateFrameLocal(p.Second, out Block? secondBlock) ||
            native == null || !ReferenceEquals(native, secondBlock) ||
            !ReferenceEquals(p.First.Function, p.Second.Function) || !ReferenceEquals(p.First.Stack, p.Second.Stack) ||
            p.First.SourceCallAbi != null || p.Second.SourceCallAbi != null ||
            p.First.SourceLane != null || p.Second.SourceLane != null ||
            p.Current.Scope != p.Scope || native.Scope != p.Scope ||
            p.Current.Statements.Count < 3 ||
            !ReferenceEquals(p.Current.Statements[^3], p.First.Assignment) ||
            !ReferenceEquals(p.Current.Statements[^2], p.Second.Assignment) ||
            !ReferenceEquals(p.Current.Statements[^1], p.TailAssignment) ||
            p.Frame.Types.Count != p.Types.Length || p.Frame.Variables.Count != p.Variables.Length ||
            p.Frame.RawCells.Count != p.RawCells.Length ||
            !p.Types.All(e => p.Frame.Types.TryGetValue(e.Key, out TypeSig? t) && ReferenceEquals(t, e.Value)) ||
            !p.Variables.Select((e, i) => p.Frame.Variables.TryGetValue(e.Key, out HVar? v) &&
                ReferenceEquals(v, e.Value) && ReferenceEquals(v.Type, p.VariableTypes[i])).All(x => x) ||
            !p.RawCells.All(e => p.Frame.RawCells.TryGetValue(e.Key, out int n) && n == e.Value) ||
            !p.Native.All(n => !n.Node.Dead && n.Node.Aux == null && n.Node.Op == n.Op &&
                n.Node.Type == n.Type && n.Node.Imm == n.Immediate && n.Node.Addr == n.Pc &&
                ReferenceEquals(n.Node.Block, n.Block) && n.Node.In.SequenceEqual(n.Inputs))) return false;

        var sigs = p.First.Sigs;
        TypeSig i2 = sigs.Primitive(Il2CppTypeEnum.I2), u2 = sigs.Primitive(Il2CppTypeEnum.U2);
        TypeSig i8 = sigs.Primitive(Il2CppTypeEnum.I8), u8 = sigs.Primitive(Il2CppTypeEnum.U8);
        if (!ReferenceEquals(p.Source.Type, p.SourceType) || !ReferenceEquals(p.Source.Variable.Type, p.SourceType) ||
            !p.Source.Variable.AddressTaken || p.SourceType.Definition is not { IsValueType: true, IsEnum: false } definition ||
            !Closed(p.SourceType) ||
            !ParametricReferenceFieldLayout.CompleteLayout(p.SourceType, p.First.Layouts, sigs) ||
            p.First.Layouts.Of(p.SourceType) is not { Known: true, Size: 24, Align: 8, DataSize: 18 } layout ||
            layout.Fields.Length != 3 ||
            !ReferenceEquals(p.TailAssignment.Target, p.TailTarget) ||
            !ReferenceEquals(p.TailAssignment.Value, p.TailValue) ||
            p.TailAssignment.Address != p.TailStore.Addr ||
            !ReferenceEquals(p.TailTarget.Type, i8) || !ReferenceEquals(p.TailTarget.Variable.Type, i8) ||
            !p.TailTarget.Variable.AddressTaken ||
            p.TailValue.Kind != HConvKind.U8 || !ReferenceEquals(p.TailValue.Type, u8) ||
            !ReferenceEquals(p.TailValue.Operand, p.TailBits) ||
            p.TailBits.Kind != HConvKind.U2 || !ReferenceEquals(p.TailBits.Type, u2) ||
            !ReferenceEquals(p.TailBits.Operand, p.Snapshots[1].Local) ||
            p.SourceOffset > -24 || p.TargetOffset > -8 || p.SecondOffset > -8 || p.TailOffset > -8 ||
            (p.SourceOffset & 7) != 0 || (p.TargetOffset & 7) != 0 || (p.SecondOffset & 7) != 0 || (p.TailOffset & 7) != 0 ||
            p.First.Offset != p.TargetOffset || p.Second.Offset != p.SecondOffset) return false;
        int[] destinations = [p.TargetOffset, p.SecondOffset, p.TailOffset];
        if (destinations.Any(at => Overlap(p.SourceOffset, 24, at, 8)) ||
            Overlap(destinations[0], 8, destinations[1], 8) || Overlap(destinations[0], 8, destinations[2], 8) ||
            Overlap(destinations[1], 8, destinations[2], 8)) return false;

        FieldSlot[] slots = layout.Fields.OrderBy(f => f.Offset).ToArray();
        for (int i = 0; i < 3; i++)
        {
            HField field = p.Fields[i]; FieldSlot slot = slots[i];
            if (slot.Offset != i * 8 || slot.Size != (i == 2 ? 2 : 8) ||
                !ReferenceEquals(slot.Field, field.Field) || field.Field.IsStatic ||
                !ReferenceEquals(field.Field.DeclaringType, definition) ||
                !ReferenceEquals(field.DeclaringType, p.SourceType) || !ReferenceEquals(field.Type, slot.Type) ||
                field.Object is not HLocal owner || !ReferenceEquals(owner.Variable, p.Source.Variable) ||
                !ReferenceEquals(owner.Type, p.SourceType) ||
                (i == 2 ? !ReferenceEquals(slot.Type, i2) || !ReferenceEquals(field.Field.Type, i2)
                    : !ReferenceType(slot.Type) || p.First.Layouts.SizeOf(slot.Type) is not { Known: true, Size: 8 }))
                return false;
        }
        if (!ReferenceEquals(p.First.Value, p.Fields[0]) ||
            !ReferenceEquals(p.Second.Value, p.Snapshots[0].Local) ||
            !ReferenceEquals(p.First.Type, slots[0].Type) || !ReferenceEquals(p.Second.Type, slots[1].Type) ||
            !FrameCopyOwner(p, p.SourceOffset, p.SourceType, p.Source.Variable, 24, tail: false) ||
            !FrameCopyOwner(p, p.TargetOffset, p.First.Type, p.First.Variable, 8, tail: false) ||
            !FrameCopyOwner(p, p.SecondOffset, p.Second.Type, p.Second.Variable, 8, tail: false) ||
            !FrameCopyOwner(p, p.TailOffset, i8, p.TailTarget.Variable, 8, tail: true)) return false;

        Node[] stores = [p.First.Store, p.Second.Store, p.TailStore];
        var loads = new Node[3];
        for (int i = 0; i < 3; i++)
        {
            Node store = stores[i];
            if (store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } ||
                !ReferenceEquals(store.Block, native) || store.Addr == 0 ||
                store.In[1] is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } load ||
                !ReferenceEquals(load.Block, native) || load.Addr == 0 ||
                !At(store.In[0], p.First.Stack, out long destination) || destination != destinations[i] ||
                !At(load.In[0], p.First.Stack, out long source) || source != (long)p.SourceOffset + i * 8) return false;
            loads[i] = load;
        }
        if (loads[0].Addr != loads[1].Addr || loads[2].Addr != loads[0].Addr + 4 ||
            stores[0].Addr != stores[1].Addr || stores[2].Addr != stores[0].Addr + 4) return false;
        Node[] effects = [.. loads, .. stores];
        int[] indices = effects.Select(n => native.Nodes.IndexOf(n)).ToArray();
        if (indices.Any(i => i < 0) || !indices.SequenceEqual(indices.OrderBy(i => i)) ||
            indices.Distinct().Count() != 6) return false;
        if (!native.Nodes.Skip(indices[0]).Take(indices[^1] - indices[0] + 1)
                .Where(n => !n.Dead && n.IsEffect).SequenceEqual(effects)) return false;
        for (int i = 0; i < 2; i++)
        {
            var snapshot = p.Snapshots[i]; HField field = p.Fields[i + 1];
            int defined = p.Current.Statements.IndexOf(snapshot.Definition);
            if (!ReferenceEquals(snapshot.Field, field) ||
                !ReferenceEquals(snapshot.Definition.Value, field) ||
                snapshot.Definition.Target is not HLocal target ||
                !ReferenceEquals(target.Variable, snapshot.Local.Variable) ||
                !ReferenceEquals(target.Type, field.Type) || !ReferenceEquals(snapshot.Local.Type, field.Type) ||
                !ReferenceEquals(snapshot.Local.Variable.Type, field.Type) || snapshot.Local.Variable.AddressTaken ||
                snapshot.Definition.Address != loads[i + 1].Addr ||
                defined < 0 || defined >= p.Current.Statements.Count - 3) return false;
        }
        block = native;
        return true;
    }

    private static bool FrameCopyOwner(FrameCopyWitness p, int offset, TypeSig type, HVar variable, int size, bool tail)
    {
        if (offset >= 0 || (offset & 7) != 0 || !variable.AddressTaken ||
            !ReferenceEquals(variable.Type, type) ||
            !p.Frame.Variables.TryGetValue((offset, type.Key), out HVar? actual) ||
            !ReferenceEquals(actual, variable) ||
            p.Frame.Conflicts.Any(n => n >= offset && n < (long)offset + size) ||
            p.Frame.ScalarConflicts.Any(n => n >= offset && n < (long)offset + size)) return false;
        bool typed = p.Frame.Types.TryGetValue(offset, out TypeSig? declared);
        if (typed ? !ReferenceEquals(declared, type) : !tail) return false;
        foreach (var entry in p.Frame.Types)
        {
            if (entry.Key == offset && ReferenceEquals(entry.Value, type)) continue;
            var extent = p.First.Layouts.SizeOf(entry.Value);
            if (!extent.Known || Overlap(offset, size, entry.Key, Math.Max(1, extent.Size))) return false;
        }
        foreach (var entry in p.Frame.Variables)
        {
            if (entry.Key == (offset, type.Key) && ReferenceEquals(entry.Value, variable)) continue;
            if (ReferenceEquals(entry.Value, variable)) return false;
            var extent = p.First.Layouts.SizeOf(entry.Value.Type);
            if (!extent.Known || Overlap(offset, size, entry.Key.Offset, Math.Max(1, extent.Size))) return false;
        }
        foreach (var entry in p.Frame.RawCells)
        {
            if (tail && !typed && entry.Key == offset && entry.Value == 8) continue;
            if (Overlap(offset, size, entry.Key, entry.Value)) return false;
        }
        return true;
    }

    private static bool Overlap(int a, int an, int b, int bn) => (long)a < (long)b + bn && (long)b < (long)a + an;

    private static Node[]? FrameCopyNodes(Node[] stores, Node stack)
    {
        var result = new HashSet<Node> { stack };
        foreach (Node store in stores)
        {
            if (store.In.Length != 2 || store.In[1] is not { Op: Op.Load, In.Length: 1 } load) return null;
            result.Add(store); result.Add(load);
            foreach (Node head in new[] { store.In[0], load.In[0] })
            {
                Node node = head;
                for (int depth = 0; ; depth++)
                {
                    if (depth > 12 || node.Type != VT.I64 || node.Dead || node.Aux != null) return null;
                    result.Add(node);
                    if (ReferenceEquals(node, stack)) break;
                    if (node.Op is not (Op.Add or Op.Sub) || node.In.Length != 2 ||
                        node.In[1] is not { Op: Op.Const, Type: VT.I64, In.Length: 0, Aux: null, Dead: false } constant)
                        return null;
                    result.Add(constant); node = node.In[0];
                }
            }
        }
        return result.ToArray();
    }
}
