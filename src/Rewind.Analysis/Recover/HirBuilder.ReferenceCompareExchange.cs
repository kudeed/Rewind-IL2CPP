using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private void PlanReferenceCompareExchangeProducers()
    {
        // Native pointer addition does not dereference its receiver. Replacing it with
        // ldflda may throw, so an earlier producer must not become a later IL argument.
        // Capture real producer nodes at their original positions, never the pure Add or
        // a newly introduced HAddressOf. A shared producer is captured only once.
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>();
        foreach (Node call in _fn.Blocks.SelectMany(b => b.Nodes))
        {
            if (call.Dead || call.Op is not (Op.Call or Op.TailCall) ||
                call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
                _p.Helpers.At(info.Target) is not { ReferenceAtomicCallerProof: true }) continue;
            foreach (Node argument in call.In) pending.Push(argument);
        }
        while (pending.Count != 0)
        {
            Node value = pending.Pop();
            if (value.Dead || !seen.Add(value) || value.Op == Op.Phi) continue;
            // A Phi is already represented by a local; its predecessors retain their own
            // control-flow-specific production. Never hoist either arm into this call.
            if (value.Op == Op.Load || value.Op == Op.Call && value.Type != VT.None ||
                value.Op == Op.Proj && value.In.Length == 1 && value.In[0].Op == Op.Call)
            {
                _materialize.Add(value);
                // Capture the complete producer result. Its call arguments or load address
                // may include runtime metadata that the producer consumes through its own
                // contract; those are not independent managed data operands of the CAS.
                continue;
            }
            // Only a pure address addition needs its receiver producer followed here.
            // Other expressions remain subject to the strict stable-input gate; walking
            // a Select/comparison would wrongly force internal klass checks into data.
            if (value.Op == Op.Add)
                foreach (Node input in value.In) pending.Push(input);
        }
    }

    private static bool StableReferenceAtomicInput(HExpr value) => value is HArg or HLocal or HConst;

    private bool TryEmitReferenceCompareExchange(Node call, HelperInfo helper, bool tail)
    {
        // Discovery keeps CallReturn.Unknown. No physical x1/FP result is silently
        // discarded merely because the helper has one logical managed return value.
        if (helper is not { Kind: HelperKind.InterlockedCompareExchange, IntArgs: 3,
                NoReturn: false, ReturnsValue: true, ReferenceAtomicCallerProof: true } ||
            call.Aux is not CallInfo { Indirect: false, NoReturn: false, Intrinsic: null } info ||
            call.Op is not (Op.Call or Op.TailCall) || call.In.Length != 3 || info.Slots.Count != 3 ||
            call.In.Any(n => n.Type != VT.I64) ||
            info.Slots.Where((s, i) => s.Kind != ArgSlotKind.IntReg || s.Index != i).Any() ||
            !DispatchReturnLanes(call, ReturnKind.Integer) ||
            _uses.TryGetValue(call, out List<Node>? users) && users.Any(n => !n.Dead && n.Op != Op.Proj)) return false;

        HExpr? location = LocationOf(call.In[0], null);
        TypeSig? held = location?.Type;
        // Array interiors require their own covariance/address checks. Raw pointer
        // arithmetic cannot acquire a managed byref type from an annotation alone.
        if (location is not (HField or HLocal or HArg or HDeref) || held == null || !IsReference(held) ||
            held.ContainsGenericParameter ||
            !StructConstructorArguments.Compatible(_method, held, location, _p) ||
            location is HField { Object: { } receiver } && !StableReferenceAtomicInput(receiver) ||
            location is HDeref { Pointer: var pointer } && !StableReferenceAtomicInput(pointer) ||
            ReferenceCompareExchangeMethod() is not { } method ||
            tail && (!_abi.Known || _abi.Return != ReturnKind.Integer || !ReferenceEquals(_abi.ReturnType, held))) return false;
        HExpr? replacement = ReferenceAtomicArgument(call.In[1], held);
        HExpr? comparand = ReferenceAtomicArgument(call.In[2], held);
        if (replacement == null || comparand == null) return false;
        var exchange = new HCall
        {
            Method = method, MethodArguments = [held],
            Arguments = [new HAddressOf(location) { Type = _m.Sigs.ByRef(held) }, replacement, comparand],
            Type = held
        };
        // This is one effectful atomic operation. The managed runtime supplies its GC
        // barrier; no independent native mark-only operation is erased at the caller.
        FinishCall(call, exchange, ReturnKind.Integer, held, tail);
        return true;
    }

    private void RetainReferenceCompareExchange(Node call, bool tail)
    {
        var info = (CallInfo)call.Aux!;
        _h.UnidentifiedNativeCalls.Add(new NativeCallObservation(call.Addr, info.Target, tail, info.NoReturn));
        Problem($"call to unidentified native function 0x{info.Target:X}");
        var effect = new HOpaque($"native_0x{info.Target:X}", call.In.Select(Value).ToArray()) { Type = _long };
        if (tail)
        {
            FinishCall(call, effect, ReturnKind.Integer, _long, true);
            return;
        }
        // One original call effect is retained even when only a secondary lane is read.
        // Find every used projection, not only the immediately following projection run.
        // Otherwise a rejected noncontiguous x0/x1/FP result could fall through as SJunk.
        HVar witness = Temp(_long, VT.I64);
        var held = new HLocal(witness) { Type = _long };
        Emit(new HAssign(held, effect), call.Addr);
        // Some preexisting IR represents x0 as the Call node itself rather than a Proj.
        // Strict recovery rejected those users, but fallback must keep their real read.
        _sem[call] = new SVal(new HLocal(witness) { Type = _long });
        if (!_uses.TryGetValue(call, out List<Node>? users)) return;
        foreach (Node projection in users.Where(n => !n.Dead && n.Op == Op.Proj && IsUsed(n)).Distinct())
        {
            if (projection.Imm == CallResult.IntReturn && projection.Type == VT.I64)
            {
                _sem[projection] = new SVal(new HLocal(witness) { Type = _long });
                continue;
            }
            string why = $"unidentified call at 0x{call.Addr:X}: used physical return lane {projection.Imm} not recovered";
            Problem(why);
            TypeSig type = TypeForBits(projection.Type);
            string name = projection.Imm == CallResult.IntReturn2 ? "unknown_call_return_x1" : "unknown_call_return_" + projection.Imm;
            var missing = Site(new HOpaque(name, new HLocal(witness) { Type = _long },
                new HConst(unchecked((long)call.Addr), _long)) { Type = type }, why);
            HVar lane = Temp(type, projection.Type);
            Emit(new HAssign(new HLocal(lane) { Type = type }, missing), call.Addr);
            _sem[projection] = new SVal(new HLocal(lane) { Type = type });
        }
    }

    private HExpr? ReferenceAtomicArgument(Node node, TypeSig expected)
    {
        if (node.IsConst && node.UImm == 0) return new HConst(null, expected);
        HExpr value = Value(node);
        // Producer capture is planned in the original IR, before translation. If a
        // deferred read/call remains, preserve the native operation instead of reordering it.
        if (!StableReferenceAtomicInput(value)) return null;
        if (StructConstructorArguments.Compatible(_method, expected, value, _p)) return value;
        // A cast may only express the type check already proven to dominate this use,
        // including its null-success edge. It is never invented to repair an ABI mismatch.
        if (CheckedClassHere(node) is not { } checkedAs || !CastHoldsHere(node)) return null;
        var checkedValue = new HTypeExpr(HTypeOp.CastClass, checkedAs, value) { Type = checkedAs };
        return StructConstructorArguments.Compatible(_method, expected, checkedValue, _p) ? checkedValue : null;
    }

    private MethodDef? ReferenceCompareExchangeMethod()
    {
        TypeDef? owner = _m.FindType("System.Threading.Interlocked");
        if (owner == null || owner.GenericParameters.Length != 0 || owner.IsInterface || owner.IsValueType ||
            owner.Assembly.Name is not ("mscorlib" or "System.Private.CoreLib")) return null;
        MethodDef[] matches = owner.Methods.Where(m => m.Name == "CompareExchange" && m.IsStatic &&
            ReferenceEquals(m.DeclaringType, owner) && !m.IsAbstract && !m.IsVirtual && IsAccessible(m) &&
            m.GenericParameters.Length == 1 && m.Parameters.Length == 3 &&
            ReferenceCompareExchangeSignature(m)).ToArray();
        return matches.Length == 1 ? matches[0] : null;
    }

    private static bool ReferenceCompareExchangeSignature(MethodDef method)
    {
        GenericParam parameter = method.GenericParameters[0];
        bool Parameter(TypeSig type) => type is GenericParamSig p && ReferenceEquals(p.Parameter, parameter);
        return parameter.IsMethodParameter && parameter.Position == 0 &&
            parameter.Flags == GenericParam.ReferenceTypeConstraint && parameter.Constraints.Length == 0 &&
            ReferenceEquals(parameter.OwnerMethod, method) && Parameter(method.ReturnType) &&
            method.Parameters[0].Type is ByRefSig byref && Parameter(byref.ElementType) &&
            Parameter(method.Parameters[1].Type) && Parameter(method.Parameters[2].Type);
    }
}
