using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Abi;

/// <summary>
/// An exact virtual/interface signature found at one live indirect call. Unlike a selected candidate,
/// this proof is recorded only after the receiver's own class/interface entry names the method.
/// It cannot be reused after an input, slot, block, scope or call kind changes.
/// </summary>
public sealed class ProvenCallAbi
{
    private readonly Node _call;
    private readonly Block _block;
    private readonly int _scope;
    private readonly ulong _address;
    private readonly Node[] _inputs;
    private readonly ArgSlot[] _slots;
    private readonly HashSet<int> _taken;
    internal MethodAbi Abi { get; }

    private ProvenCallAbi(Node call, MethodAbi abi)
    {
        _call = call; _block = call.Block!; _scope = _block.Scope; _address = call.Addr;
        _inputs = call.In.ToArray(); _slots = ((CallInfo)call.Aux!).Slots.ToArray();
        _taken = abi.Params.Select(p => p.Position).ToHashSet();
        Abi = new MethodAbi
        {
            Params = abi.Params.ToList(), Known = abi.Known, Return = abi.Return,
            ReturnType = abi.ReturnType, ReturnSize = abi.ReturnSize,
            ReturnCount = abi.ReturnCount, ReturnIsDouble = abi.ReturnIsDouble,
        };
    }

    internal static ProvenCallAbi? Capture(Node call, MethodDef method, MethodAbi abi)
    {
        if (call.Dead || call.Op != Op.Call || call.Block == null || !call.Block.Nodes.Contains(call) ||
            call.Aux is not CallInfo { Indirect: true, Target: 0, Intrinsic: null, NoReturn: false } info ||
            info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 || info.Slots[0].Kind != ArgSlotKind.Target ||
            method.IsStatic || !method.IsVirtual || !method.HasSlot || method.DeclaringType.IsValueType || method.GenericParameters.Length != 0 ||
            method.DeclaringType.GenericParameters.Length != 0 || !abi.Known ||
            !ClosedSignature(abi.ReturnType) || abi.ReturnBuffer != null || abi.This?.Position != 0 ||
            abi.Params.Any(p => p.Pass != PassKind.Integer || p.Count != 1 || p.Position is < 0 or > 7 ||
                p.IsDouble || (p.Type == null ? p.Role != ParamRole.MethodInfo : !ClosedSignature(p.Type))) ||
            abi.Params.Select(p => p.Position).Distinct().Count() != abi.Params.Count ||
            abi.Params.Any(p => !info.Slots.Contains(new ArgSlot(ArgSlotKind.IntReg, p.Position)))) return null;
        return new ProvenCallAbi(call, abi);
    }

    internal static bool ClosedSignature(TypeSig type) => type switch
    {
        PrimitiveSig => true,
        TypeDefSig t => t.Definition.GenericParameters.Length == 0,
        GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length && g.Arguments.All(ClosedSignature),
        SzArraySig a => ClosedSignature(a.ElementType),
        ArraySig a => ClosedSignature(a.ElementType),
        ByRefSig r => ClosedSignature(r.ElementType),
        PointerSig p => ClosedSignature(p.ElementType),
        _ => false,
    };

    public bool AppliesTo(Node call) => ReferenceEquals(call, _call) && !call.Dead && call.Op == Op.Call &&
        ReferenceEquals(call.Block, _block) && _block.Scope == _scope && _block.Nodes.Contains(call) && call.Addr == _address &&
        call.Aux is CallInfo { Indirect: true, Target: 0, Intrinsic: null, NoReturn: false } info &&
        info.Slots.SequenceEqual(_slots) && call.In.SequenceEqual(_inputs);

    // Target is an actual input. All non-ABI captures remain in the IR; this only says the proved callee
    // does not receive them, so a stale stack address in an unused register is not an escape to that call.
    public bool TakesInput(int index) => index >= 0 && index < _slots.Length &&
        (_slots[index].Kind == ArgSlotKind.Target || _slots[index].Kind == ArgSlotKind.IntReg && _taken.Contains(_slots[index].Index));
}
