using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed class SSelectedVirtualEntry(Node condition, PVTable whenTrue, PVTable whenFalse, bool loaded) : Sem
    {
        public Node Condition = condition;
        public PVTable WhenTrue = whenTrue, WhenFalse = whenFalse;
        public bool Loaded = loaded;
    }

    private sealed record PSelectedVirtualEntry(SSelectedVirtualEntry Entry) : Place;

    private Sem? SelectedVirtualEntry(Node select)
    {
        if (select.In.Length != 3 || select.Type != VT.I64 ||
            ResolvePlace(select.In[1], _ptr) is not PVTable yes ||
            ResolvePlace(select.In[2], _ptr) is not PVTable no ||
            !ReferenceEquals(yes.Object, no.Object) || yes.MethodInfo != no.MethodInfo) return null;
        return new SSelectedVirtualEntry(select.In[0], yes, no, false);
    }

    private Place? SelectedVirtualOffset(AddressParts address, int size)
    {
        if (size != _ptr || address.BaseSem is not SObjKlass klass || address.Scale is < 1 or > 16 ||
            address.Index is not { Op: Op.Select, Type: VT.I64, In.Length: 3 } select ||
            !select.In[1].IsConst || !select.In[2].IsConst) return null;
        PVTable? Slot(Node value)
        {
            long offset = IrBuilder.SImm(value);
            // Small verified class offsets only; no wrapping address arithmetic.
            if (offset is < 0 or > 65536 || address.Offset is < -65536 or > 65536) return null;
            long relative = address.Offset + offset * address.Scale - _p.Klass.VTable;
            if (relative < 0 || relative % _ptr != 0 || relative / _p.Klass.VTableEntrySize > ushort.MaxValue) return null;
            return new PVTable(klass.Object, (int)(relative / _p.Klass.VTableEntrySize), relative % _p.Klass.VTableEntrySize != 0);
        }
        if (Slot(select.In[1]) is not { } yes || Slot(select.In[2]) is not { } no || yes.MethodInfo != no.MethodInfo) return null;
        return new PSelectedVirtualEntry(new SSelectedVirtualEntry(select.In[0], yes, no, false));
    }

    private bool TryEmitSelectedVirtualCall(Node call, SSelectedVirtualEntry selected, bool tail)
    {
        if (!selected.Loaded || selected.WhenTrue.MethodInfo || selected.WhenFalse.MethodInfo ||
            !ReferenceEquals(IntAt(call, 0), selected.WhenTrue.Object)) return false;
        Node receiver = selected.WhenTrue.Object;
        TypeSig? receiverType = Peek(receiver) is SVal value ? value.Type : null;
        if (_castTypes.TryGetValue(receiver, out List<TypeSig>? casts) && casts.Count == 1) receiverType = casts[0];
        if (receiverType == null) return false;
        MethodDef? yes = FindVirtual(Declared(receiverType), selected.WhenTrue.Slot);
        MethodDef? no = FindVirtual(Declared(receiverType), selected.WhenFalse.Slot);
        static bool Callable(MethodDef? method) => method is { IsStatic: false, ReturnType.IsVoid: true } &&
            !method.IsGenericDefinition && !method.DeclaringType.IsGenericDefinition;
        if (yes == null || no == null || !Callable(yes) || !Callable(no) || !ReferenceEquals(yes.DeclaringType, no.DeclaringType) ||
            !yes.Parameters.Select(p => p.Type.Key).SequenceEqual(no.Parameters.Select(p => p.Type.Key))) return false;
        int scope = _cur.Scope;
        HBlock NewBlock()
        {
            var block = new HBlock { Id = _h.Blocks.Count, Scope = scope };
            _h.Blocks.Add(block);
            return block;
        }
        HBlock whenTrue = NewBlock(), whenFalse = NewBlock();
        HBlock? join = tail ? null : NewBlock();
        Emit(new HBranch(Condition(selected.Condition), whenTrue, whenFalse), call.Addr);
        _cur = whenTrue;
        BuildCall(call, yes, [], [], isVirtual: true, tail, null, skipFirst: false, receiverOverride: receiver);
        if (join != null) Emit(new HJump(join), call.Addr);
        _cur = whenFalse;
        BuildCall(call, no, [], [], isVirtual: true, tail, null, skipFirst: false, receiverOverride: receiver);
        if (join != null) Emit(new HJump(join), call.Addr);
        if (join != null) _cur = join;
        return true;
    }
}
