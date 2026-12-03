using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;
using FrameCopyState = Rewind.Analysis.Recover.ManagedFrameSingleReferenceCopyBarrierProof.FrameState;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedRetainedReferenceStoreBarrierProof
{
    internal sealed record FrameCallTailWitness(FrameLocalWitness Reference,
        ManagedAggregateReferenceLaneProof.Witness Source, Node Store, Node Projection,
        HAssign Assignment, HLocal Target, HVar Variable, HConv Value, HConv Bits,
        HField Field, HLocal Receiver, SParts Parts, List<Part> PartList, Part Part,
        int Offset, HBlock Current, int Scope, FrameCopyState Frame,
        Func<bool> Bound, Func<bool> MetadataUnchanged, Func<bool> AbiCurrent,
        FrameZeroNative[] Native, KeyValuePair<int, TypeSig>[] Types,
        KeyValuePair<(int Offset, string TypeKey), HVar>[] Variables, TypeSig[] VariableTypes,
        KeyValuePair<int, int>[] RawCells);

    // The ordinary return is already retained as one typed call. The first store
    // has C11's complete GC-lane proof; the second is its exact non-GC short word.
    // Both native stores and both HIR assignments remain at their original places.
    internal static FrameCallTailWitness? RecordFrameCallTail(FrameLocalWitness reference,
        Node store, HAssign assignment, SParts parts, HBlock current, FrameCopyState frame,
        Il2CppModel model, Func<bool> bound)
    {
        if (reference.SourceLane is not { } source || store.In.Length != 2 ||
            assignment.Target is not HLocal target ||
            assignment.Value is not HConv { Kind: HConvKind.U8, Operand: HConv
                { Kind: HConvKind.U2, Operand: HField { Object: HLocal receiver } field } bits } value ||
            parts is not { Size: 8, Parts: [{ Offset: 0, Size: 2 } part] } ||
            !ReferenceEquals(part.Value, field) ||
            !At(store.In[0], reference.Stack, out long offset) || offset < int.MinValue || offset > -8 ||
            frame.Types.Count > 96 || frame.Variables.Count > 96 || frame.RawCells.Count > 96)
            return null;
        TypeSig[] roots = [source.Type, source.Invocation.Method.DeclaringType.Sig,
            .. source.Invocation.Method.Parameters.Select(p => p.Type),
            .. frame.Types.Values, .. frame.Variables.Values.Select(v => v.Type)];
        Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(reference.Layouts, roots);
        Func<bool>? extents = ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, reference.Layouts, roots);
        if (metadata == null || extents == null ||
            FrameZeroNodes(reference.Store, reference.Stack) is not { } firstNodes ||
            FrameZeroNodes(store, reference.Stack) is not { } secondNodes) return null;
        var freshLayouts = new LayoutCalculator(model) { ReuseBaseTailPadding = reference.Layouts.ReuseBaseTailPadding };
        MethodAbi freshAbi = new Aapcs64Abi(model, freshLayouts).For(source.Invocation.Method, [], []);
        bool AbiCurrent() => WholeAggregateCallArgumentProof.SameAbi(source.Abi, freshAbi);
        var proof = new FrameCallTailWitness(reference, source, store, store.In[1], assignment,
            target, target.Variable, value, bits, field, receiver, parts, parts.Parts, part, (int)offset,
            current, current.Scope, frame, bound, () => metadata() && extents(), AbiCurrent,
            firstNodes.Concat(secondNodes).Distinct().Select(n =>
                new FrameZeroNative(n, n.Op, n.Type, n.Imm, n.In.ToArray(), n.Block, n.Addr)).ToArray(),
            frame.Types.ToArray(), frame.Variables.ToArray(), frame.Variables.Values.Select(v => v.Type).ToArray(),
            frame.RawCells.ToArray());
        return ValidFrameCallTail(proof, out _) ? proof : null;
    }

    private static bool ValidFrameCallTail(FrameCallTailWitness p, out Block? block)
    {
        block = null;
        if (!p.Bound() || !p.MetadataUnchanged() || !p.AbiCurrent() ||
            !ValidateFrameLocal(p.Reference, out Block? native) || native == null ||
            !ReferenceEquals(p.Reference.SourceLane, p.Source) ||
            !ReferenceEquals(p.Reference.Function, p.Source.Function) ||
            !ReferenceEquals(p.Source.Hir, p.Current) || p.Current.Scope != p.Scope || native.Scope != p.Scope ||
            p.Current.Statements.Count < 3 ||
            !ReferenceEquals(p.Current.Statements[^2], p.Reference.Assignment) ||
            !ReferenceEquals(p.Current.Statements[^1], p.Assignment) ||
            p.Frame.Types.Count != p.Types.Length || p.Frame.Variables.Count != p.Variables.Length ||
            p.Frame.RawCells.Count != p.RawCells.Length ||
            !p.Types.All(e => p.Frame.Types.TryGetValue(e.Key, out TypeSig? t) && ReferenceEquals(t, e.Value)) ||
            !p.Variables.Select((e, i) => p.Frame.Variables.TryGetValue(e.Key, out HVar? v) &&
                ReferenceEquals(v, e.Value) && ReferenceEquals(v.Type, p.VariableTypes[i])).All(x => x) ||
            !p.RawCells.All(e => p.Frame.RawCells.TryGetValue(e.Key, out int n) && n == e.Value) ||
            !p.Native.All(n => !n.Node.Dead && n.Node.Aux == null && n.Node.Op == n.Op &&
                n.Node.Type == n.Type && n.Node.Imm == n.Immediate && n.Node.Addr == n.Pc &&
                ReferenceEquals(n.Node.Block, n.Block) && n.Node.In.SequenceEqual(n.Inputs))) return false;

        var sigs = p.Reference.Sigs;
        TypeSig i2 = sigs.Primitive(Il2CppTypeEnum.I2), u2 = sigs.Primitive(Il2CppTypeEnum.U2);
        TypeSig i8 = sigs.Primitive(Il2CppTypeEnum.I8), u8 = sigs.Primitive(Il2CppTypeEnum.U8);
        if (p.Source.Type is not TypeDefSig { Definition: { } definition } ||
            p.Reference.Layouts.Of(p.Source.Type) is not { Known: true, Size: 16, Align: 8, DataSize: 10 } layout ||
            layout.Fields.Length != 2 ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Value) ||
            p.Assignment.Address != p.Store.Addr || !ReferenceEquals(p.Target.Variable, p.Variable) ||
            !ReferenceEquals(p.Target.Type, i8) || !ReferenceEquals(p.Variable.Type, i8) || !p.Variable.AddressTaken ||
            p.Value.Kind != HConvKind.U8 || !ReferenceEquals(p.Value.Type, u8) ||
            !ReferenceEquals(p.Value.Operand, p.Bits) || p.Bits.Kind != HConvKind.U2 ||
            !ReferenceEquals(p.Bits.Type, u2) || !ReferenceEquals(p.Bits.Operand, p.Field) ||
            !ReferenceEquals(p.Field.Object, p.Receiver) ||
            !ReferenceEquals(p.Receiver.Variable, p.Source.Receiver.Variable) ||
            !ReferenceEquals(p.Receiver.Type, p.Source.Type) ||
            !ReferenceEquals(p.Field.DeclaringType, p.Source.Type) || !ReferenceEquals(p.Field.Type, i2) ||
            !ReferenceEquals(p.Field.Field.Type, i2) || !ReferenceEquals(p.Field.Field.DeclaringType, definition) ||
            p.Field.Field.IsStatic || p.Field.Field.Offset != 24 ||
            p.Parts.Size != 8 || !ReferenceEquals(p.Parts.Parts, p.PartList) ||
            p.PartList.Count != 1 || p.PartList[0] != p.Part ||
            !ReferenceEquals(p.Part.Value, p.Field) || p.Part.Offset != 0 || p.Part.Size != 2) return false;
        FieldSlot[] slots = layout.Fields.OrderBy(f => f.Offset).ToArray();
        if (slots[0] is not { Offset: 0, Size: 8 } ||
            !ReferenceEquals(slots[0].Field, p.Source.Value.Field) ||
            !ReferenceEquals(slots[0].Type, p.Source.ReferenceType) ||
            slots[1] is not { Offset: 8, Size: 2 } ||
            !ReferenceEquals(slots[1].Field, p.Field.Field) || !ReferenceEquals(slots[1].Type, i2) ||
            p.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } ||
            !ReferenceEquals(p.Store.Block, native) || p.Store.Addr != p.Reference.Store.Addr ||
            p.Store.Addr <= p.Source.Producer.Addr ||
            !ReferenceEquals(p.Store.In[1], p.Projection) ||
            p.Projection is not { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null,
                Imm: CallResult.IntReturn2, In.Length: 1 } ||
            !ReferenceEquals(p.Projection.Block, native) || !ReferenceEquals(p.Projection.In[0], p.Source.Producer) ||
            !At(p.Store.In[0], p.Reference.Stack, out long offset) || offset != p.Offset ||
            p.Reference.Offset > -8 || p.Offset > -8 || (p.Offset & 7) != 0 ||
            Overlap(p.Reference.Offset, 8, p.Offset, 8) ||
            !FrameCallTailOwner(p, p.Reference.Offset, p.Reference.Type, p.Reference.Variable, tail: false) ||
            !FrameCallTailOwner(p, p.Offset, i8, p.Variable, tail: true)) return false;

        int called = native.Nodes.IndexOf(p.Source.Producer), projected = native.Nodes.IndexOf(p.Projection),
            first = native.Nodes.IndexOf(p.Reference.Store), last = native.Nodes.IndexOf(p.Store);
        if (called < 0 || projected <= called || projected >= first || last <= first ||
            !native.Nodes.Skip(called + 1).Take(last - called).Where(n => !n.Dead && n.IsEffect)
                .SequenceEqual([p.Reference.Store, p.Store])) return false;
        // No other native consumer may reinterpret the unrepresented padding in
        // this high return word. The original typed token remains observable.
        foreach (Node node in p.Reference.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
        {
            if (node.Dead) continue;
            if (!ReferenceEquals(node, p.Store) && node.In.Contains(p.Projection)) return false;
            if (!ReferenceEquals(node, p.Projection) && node.Op == Op.Proj && node.Imm == CallResult.IntReturn2 &&
                node.In.Length == 1 && ReferenceEquals(node.In[0], p.Source.Producer)) return false;
        }
        block = native;
        return true;
    }

    private static bool FrameCallTailOwner(FrameCallTailWitness p, int offset, TypeSig type, HVar variable, bool tail)
    {
        if (offset > -8 || (offset & 7) != 0 || !variable.AddressTaken || !ReferenceEquals(variable.Type, type) ||
            !p.Frame.Variables.TryGetValue((offset, type.Key), out HVar? actual) || !ReferenceEquals(actual, variable) ||
            p.Frame.Conflicts.Any(n => n >= offset && n < (long)offset + 8) ||
            p.Frame.ScalarConflicts.Any(n => n >= offset && n < (long)offset + 8)) return false;
        bool typed = p.Frame.Types.TryGetValue(offset, out TypeSig? declared);
        if (typed ? !ReferenceEquals(declared, type) : !tail) return false;
        foreach (var entry in p.Frame.Types)
        {
            if (entry.Key == offset && ReferenceEquals(entry.Value, type)) continue;
            var extent = p.Reference.Layouts.SizeOf(entry.Value);
            if (!extent.Known || Overlap(offset, 8, entry.Key, Math.Max(1, extent.Size))) return false;
        }
        foreach (var entry in p.Frame.Variables)
        {
            if (entry.Key == (offset, type.Key) && ReferenceEquals(entry.Value, variable)) continue;
            if (ReferenceEquals(entry.Value, variable)) return false;
            var extent = p.Reference.Layouts.SizeOf(entry.Value.Type);
            if (!extent.Known || Overlap(offset, 8, entry.Key.Offset, Math.Max(1, extent.Size))) return false;
        }
        foreach (var entry in p.Frame.RawCells)
        {
            if (entry.Value <= 0) return false;
            if (tail && !typed && entry.Key == offset && entry.Value == 8) continue;
            if (Overlap(offset, 8, entry.Key, entry.Value)) return false;
        }
        return true;
    }

    internal static bool CanElide(FrameCallTailWitness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!ReferenceEquals(current, p.Current) || !ValidFrameCallTail(p, out Block? block) || address == null ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) || call.Addr <= p.Store.Addr ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.Reference.Stack, out long marked) || marked != p.Reference.Offset) return false;
        foreach (Node node in p.Reference.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;
        int before = block!.Nodes.IndexOf(p.Store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }
}
