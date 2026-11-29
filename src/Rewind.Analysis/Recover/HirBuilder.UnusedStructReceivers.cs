using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A closed value-type method can lose its unused native this just like a class method. Reuse
    // only this caller's real receiver of the exact same type: no fabricated value or address is
    // needed, and ordinary value-type call lowering already preserves direct-call semantics.
    private bool RecoverUnusedStructReceiver(Node call, MethodDef method, MethodAbi abi,
        TypeSig[] classArgs, TypeSig[] methodArgs, out HExpr? receiver)
    {
        receiver = null;
        if (classArgs.Length != 0 || methodArgs.Length != 0 || abi.UsesFullGenericSharing ||
            _method.IsStatic || _method.Name == ".ctor" || _method.GenericParameters.Length != 0 ||
            _l.ClassArguments.Length != 0 || _l.MethodArguments.Length != 0 ||
            method.IsStatic || method.IsVirtual || method.Name == ".ctor" || method.Address == 0 ||
            (method.Flags & MethodDef.Abstract) != 0 || method.GenericParameters.Length != 0 ||
            method.DeclaringType.GenericParameters.Length != 0 || !method.DeclaringType.IsValueType ||
            method.DeclaringType.IsInterface || !ReferenceEquals(_method.DeclaringType, method.DeclaringType) ||
            !UnusedReceiverProof.ClosedSignature(method.ReturnType) ||
            method.Parameters.Any(parameter => !UnusedReceiverProof.ClosedSignature(parameter.Type)) ||
            abi.This is not { Pass: PassKind.Integer, Size: 8, Count: 1, Position: var position, Type: TypeDefSig expected } ||
            !ReferenceEquals(expected, method.DeclaringType.Sig) ||
            _abi.This is not { Pass: PassKind.Integer, Type: var own } || !ReferenceEquals(own, expected) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || info.Target != method.Address ||
            info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Any(slot => slot.Kind == ArgSlotKind.CheckedReceiver)) return false;
        CallTarget target = _p.Resolve(info.Target);
        if (target.Helper != null || target.Forwarded || target.Insts.Count != 0 || target.Methods.Count != 1 ||
            !ReferenceEquals(target.Methods[0], method)) return false;

        Node? old = IntAt(call, position);
        // Copies of an actually unused native this can carry metadata and widened scratch words.
        // Do not make that receiver-only graph a managed read; its independently observed uses and
        // all real producer effects keep their existing statements and phi bookkeeping.
        if (old != null && UnusedReceiverPhiCycle(old, call, method, abi) && NativeReceiverUnused(method, abi))
        {
            receiver = new HArg(-1) { Type = expected };
            return true;
        }
        Sem? meaning = old == null ? null : Peek(old);
        HExpr? value = (meaning as SVal)?.Expr;
        // Keep any real address recovery on its original path. A stale scalar, captured object,
        // or local struct field can occupy this register after the optimizer stops maintaining it.
        bool missing = old == null || old.Op == Op.Undef;
        bool effect = value is HCall or HIndirectCall or HNewObject or HNewArray && !IsPure(value);
        if (!missing && !effect && (value == null || !CapturedUnusedValue(value, 16))) return false;
        if (!NativeReceiverUnused(method, abi)) return false;

        // Preserve deferred reads/phi bookkeeping and any pending call or allocation before the
        // actual managed arguments. Keep even local field/conversion evaluation explicitly; do not
        // turn this native proof into a separate permission to delete reads or their modifiers.
        if (!missing) _ = Eval(old!);
        if (!missing && (effect || value is not (HConst or HLocal or HArg)))
            Emit(new HEval(Value(old!)), call.Addr);
        receiver = new HArg(-1) { Type = expected };
        return true;
    }

    private static bool CapturedUnusedValue(HExpr expression, int depth)
    {
        if (depth <= 0) return false;
        return expression switch
        {
            HConst or HLocal or HArg => true,
            HConv { Kind: HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or HConvKind.I4 or
                HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U } conversion =>
                CapturedUnusedValue(conversion.Operand, depth - 1),
            HField { Field.IsStatic: false, Object: { Type.IsValueType: true } owner } =>
                CapturedUnusedValue(owner, depth - 1),
            _ => false,
        };
    }
}
