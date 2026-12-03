using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Native IL2CPP can leave literal zero in x0 when the exact nonvirtual target
    // never observes it. Keep that value and emit "call"; do not manufacture an
    // object from another field, singleton or the caller's unrelated this.
    //
    // The same permission is needed on existing HArg(-1) receiver calls inside
    // an unused-receiver chain. Otherwise a translated child can introduce a
    // callvirt null check absent from the original native path. This does not
    // remove any original guard or change an arbitrary object receiver.
    private bool CanBindExactUnusedReceiver(Node call, MethodDef method, TypeSig[] classArgs,
        TypeSig[] methodArgs, bool isVirtual, List<MethodDef>? alternatives,
        Node? receiverOverride, int shift)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_NATIVE_NULL_RECEIVER") != null ||
            Environment.GetEnvironmentVariable("REWIND_NO_RECEIVER_PROOF") != null ||
            _p.Model.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            call.Op is not (Op.Call or Op.TailCall) || call.Dead ||
            method.IsStatic || method.IsConstructor || method.IsVirtual || method.IsAbstract || isVirtual ||
            method.DeclaringType.IsValueType || method.DeclaringType.IsEnum || method.DeclaringType.IsInterface ||
            method.DeclaringType.IsGenericDefinition || method.IsGenericDefinition ||
            method.DeclaringType.GenericParameters.Length != 0 || method.GenericParameters.Length != 0 ||
            classArgs.Length != 0 || methodArgs.Length != 0 ||
            alternatives is { Count: > 0 } || receiverOverride != null || shift != 0 ||
            method.Address == 0 ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            info.Target != method.Address || info.Slots.Count != call.In.Length ||
            info.Slots.Distinct().Count() != info.Slots.Count ||
            !_p.Model.MethodsByAddress.TryGetValue(method.Address, out var targets) || targets.Count != 1 ||
            !ReferenceEquals(targets[0], method) ||
            !Arm64ReceiverProof.ExactDirectTransfer(_p.Model.Image, call.Addr, method.Address, call.Op == Op.TailCall) ||
            _p.RangeOf(method.Address) is not { } range || range.Start != method.Address)
            return false;
        MethodAbi abi = _p.Abi.For(method, classArgs, methodArgs);
        if (!abi.Known) return false;
        bool indirect = abi is { Return: ReturnKind.Buffer, ReturnBuffer: { Position: 8 } };
        bool floating = abi.Return is ReturnKind.Float or ReturnKind.Double or ReturnKind.FloatAggregate;
        // Native bounds-check exits can throw before overwriting an unused receiver.
        // The added permission requires the exact argumentless, nonreturning helper contract.
        Func<ulong, bool> argless = target => _p.Helpers.KindAt(target) == HelperKind.ThrowNullReference ||
            _p.Helpers.At(target) is { Kind: HelperKind.ThrowIndexOutOfRange, IntArgs: 0,
                FloatArgs: 0, NoReturn: true, ReturnsValue: false };
        if (Arm64ReceiverProof.IsUnused(_p.Context, range.Start, range.End,
                allowFloatingPointReturn: floating, arglessThrow: argless,
                allowVoidReturn: method.ReturnType.IsVoid, allowIndirectStructReturn: indirect))
            return true;
        return Environment.GetEnvironmentVariable("REWIND_NO_TRANSITIVE_RECEIVER") == null &&
            Arm64ReceiverProof.IsUnusedThroughCalls(_p.Context, range.Start, range.End, _p.RangeOf,
                allowFloatingPointReturn: floating, arglessThrow: argless,
                allowVoidReturn: method.ReturnType.IsVoid, allowIndirectStructReturn: indirect);
    }
}
