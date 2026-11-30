using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Whole-function padding checks can precede a later virtual call. Read only
    // already established object facts and the original class/vtable load shape;
    // never evaluate a future node or use a score-selected indirect signature.
    private TypeSig? FragmentManagedObjectType(Node value)
    {
        if (!_sem.TryGetValue(value, out Sem? semantic)) return null;
        TypeSig? type = semantic switch
        {
            SVal typed => typed.Type,
            SNewObject fresh when _freshObjects.Contains(fresh) => fresh.Type,
            _ => null
        };
        return type != null && IsReference(type) && !Open(type) ? type : null;
    }

    private bool FragmentObjectClass(Node value, out Node receiver, out TypeSig type)
    {
        receiver = null!; type = null!;
        if (_ptr != 8 || value.Op != Op.Load || value.Type != VT.I64 || value.In.Length != 1 ||
            FragmentManagedObjectType(value.In[0]) is not { } known) return false;
        receiver = value.In[0]; type = known;
        return true;
    }

    private bool FragmentVirtualEntry(Node value, out Node receiver, out TypeSig type,
        out MethodDef method, out bool methodInfo)
    {
        receiver = null!; type = null!; method = null!; methodInfo = false;
        if (_p.Klass.VTableEntrySize != 2 * _ptr || value.Op != Op.Load || value.Type != VT.I64 ||
            value.In.Length != 1 || value.In[0] is not { Op: Op.Add, In.Length: 2 } address) return false;
        Node klass; long offset;
        if (address.In[1].IsConst) { klass = address.In[0]; offset = address.In[1].Imm; }
        else if (address.In[0].IsConst) { klass = address.In[1]; offset = address.In[0].Imm; }
        else return false;
        if (!FragmentObjectClass(klass, out receiver, out type) || offset < _p.Klass.VTable) return false;
        long relative = offset - _p.Klass.VTable;
        long part = relative % _p.Klass.VTableEntrySize;
        long slot = relative / _p.Klass.VTableEntrySize;
        if (slot > int.MaxValue || part != 0 && part != _ptr ||
            FindVirtual(Declared(type), (int)slot) is not { } found || !found.HasSlot ||
            found.Slot != slot || !found.IsVirtual || found.IsStatic ||
            found.GenericParameters.Length != 0 || found.DeclaringType.GenericParameters.Length != 0) return false;
        method = found; methodInfo = part != 0;
        return true;
    }

    private bool FragmentKnownVirtualDescriptor(Node value) =>
        FragmentObjectClass(value, out _, out _) || FragmentVirtualEntry(value, out _, out _, out _, out _);

    private MethodAbi? FragmentOriginalVirtualAbi(Node call)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || call.Aux is not CallInfo { Indirect: true, Intrinsic: null } info ||
            call.In.Length != info.Slots.Count || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1) return null;
        int target = info.Slots.FindIndex(s => s.Kind == ArgSlotKind.Target);
        if (!FragmentVirtualEntry(call.In[target], out Node receiver, out _, out MethodDef method, out bool methodInfo) ||
            methodInfo || IntAt(call, 0) is not { } actualReceiver || !ReferenceEquals(actualReceiver, receiver)) return null;
        MethodAbi abi = _p.Abi.For(method, [], []);
        if (!abi.Known) return null;
        var expected = ProgramAnalysis.SlotsFrom(abi, _fn.Regs).Slots;
        var hidden = abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        if (expected == null || !expected.All(info.Slots.Contains) || hidden.Length != 1 ||
            hidden[0].Position is < 0 or > 7 || IntAt(call, hidden[0].Position) is not { } descriptor ||
            !FragmentVirtualEntry(descriptor, out Node sameReceiver, out _, out MethodDef sameMethod, out bool isInfo) ||
            !isInfo || !ReferenceEquals(receiver, sameReceiver) || !ReferenceEquals(method, sameMethod)) return null;
        return abi;
    }
}
