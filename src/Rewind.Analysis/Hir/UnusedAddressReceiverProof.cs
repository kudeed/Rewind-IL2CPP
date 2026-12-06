using System.Security.Cryptography;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Hir;

/// <summary>
/// Permission to evaluate an original native address receiver, discard that value,
/// and call one exact receiver-independent managed target with null. The original
/// This expression remains an ordinary HIR use, including its reads and exceptions.
/// This is not permission to remove or replace its producer.
/// </summary>
public sealed class UnusedAddressReceiverProof
{
    private readonly ProgramAnalysis _program;
    private readonly MethodDef _target;
    private readonly Func<bool> _current;

    private UnusedAddressReceiverProof(ProgramAnalysis program, MethodDef target, Func<bool> current)
    {
        _program = program; _target = target; _current = current;
    }

    internal static UnusedAddressReceiverProof? Capture(ProgramAnalysis program, Node call, MethodDef method)
    {
        // The builder also applies CanBindExactUnusedReceiver to the selected call.
        // Keep this witness independently closed and tied to the original metadata.
        var model = program.Model;
        var owner = method.DeclaringType;
        if (call is not { Dead: false, Op: Op.Call or Op.TailCall, Addr: > 0 } ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            info.Target != method.Address || info.Slots.Count != call.In.Length ||
            info.Slots.Distinct().Count() != info.Slots.Count ||
            method.IsStatic || method.IsConstructor || method.IsVirtual || method.IsAbstract ||
            method.GenericParameters.Length != 0 || owner.GenericParameters.Length != 0 ||
            owner.IsValueType || owner.IsEnum || owner.IsInterface ||
            !SignatureType(method.ReturnType, true) ||
            method.Parameters.Any(p => !SignatureType(p.Type, false))) return null;

        // No aggregate layout permission is inferred here. The new path needs only
        // closed scalar/reference signatures; all original receiver representations
        // accepted by CanEvaluate remain values to evaluate, never dereference.
        var methodState = MethodState(method);
        var ownerState = TypeState(owner);
        var parameters = method.Parameters.ToArray();
        var parameterStates = parameters.Select(ParameterState).ToArray();
        var signatureTypes = new[] { method.ReturnType }.Concat(parameters.Select(p => p.Type)).ToArray();
        var named = new HashSet<TypeDef>();
        foreach (var type in signatureTypes.Select(t => t.Definition).OfType<TypeDef>().Prepend(owner))
        {
            var chain = new HashSet<TypeDef>();
            for (TypeDef? t = type; t != null; t = t.DeclaringType)
            {
                if (chain.Count >= 64 || !chain.Add(t)) return null;
                named.Add(t);
            }
        }
        var namedTypes = named.ToArray();
        var namedStates = namedTypes.Select(TypeState).ToArray();
        ulong pc = call.Addr, address = method.Address;
        bool tail = call.Op == Op.TailCall;
        if (!Arm64ReceiverProof.ExactDirectTransfer(model.Image, pc, address, tail)) return null;
        uint instruction = model.Image.U32(pc);
        bool capturing = true;
        var code = new Dictionary<ulong, (FunctionRange Range, byte[] Hash)>();
        var throws = new Dictionary<ulong, HelperInfo>();

        bool Current()
        {
            if (Environment.GetEnvironmentVariable("REWIND_NO_NATIVE_NULL_RECEIVER") != null ||
                Environment.GetEnvironmentVariable("REWIND_NO_RECEIVER_PROOF") != null ||
                Environment.GetEnvironmentVariable("REWIND_NO_UNUSED_ADDRESS_RECEIVER") != null ||
                MethodState(method) != methodState || TypeState(owner) != ownerState ||
                method.GenericParameters.Length != 0 || owner.GenericParameters.Length != 0 ||
                !method.Parameters.SequenceEqual(parameters) ||
                !parameters.Select(ParameterState).SequenceEqual(parameterStates) ||
                !namedTypes.Select(TypeState).SequenceEqual(namedStates) ||
                signatureTypes.Any(t => !SignatureType(t, true)) ||
                method.Index < 0 || method.Index >= model.Methods.Length ||
                !ReferenceEquals(model.Methods[method.Index], method) ||
                owner.Index < 0 || owner.Index >= model.Types.Length ||
                !ReferenceEquals(model.Types[owner.Index], owner) ||
                owner.Methods.Count(m => ReferenceEquals(m, method)) != 1 ||
                !model.MethodsByAddress.TryGetValue(address, out var definitions) || definitions.Count != 1 ||
                !ReferenceEquals(definitions[0], method) ||
                model.MethodInsts.Any(i => i.Address == address) ||
                model.InstsByAddress.TryGetValue(address, out var instances) && instances.Count != 0 ||
                program.Helpers.At(address) != null ||
                model.Image.Arch != CpuArch.Arm64 || model.Image.PointerSize != 8 ||
                !Arm64ReceiverProof.ExactDirectTransfer(model.Image, pc, address, tail) ||
                model.Image.U32(pc) != instruction) return false;

            // Do not reuse ProgramAnalysis's cached range table for a freshness
            // check. Re-run the bounded native proof against the current image and
            // exact unique unwind ranges, including every traversed child.
            // The image-only entry excludes context-dependent detached load islands:
            // their out-of-range instructions are not in this certificate's hashes.
            FunctionRange? Range(ulong at)
            {
                var found = model.Image.FunctionTable.Where(r => !r.Chained && r.Start == at).Take(2).ToArray();
                if (found.Length != 1 || found[0].End <= at || found[0].End - at > 1024 * 1024 ||
                    !model.Image.TrySpan(at, checked((int)(found[0].End - at)), out var bytes)) return null;
                byte[] hash = SHA256.HashData(bytes);
                if (code.TryGetValue(at, out var original))
                {
                    if (!original.Range.Equals(found[0]) || !original.Hash.AsSpan().SequenceEqual(hash)) return null;
                }
                else if (capturing) code.Add(at, (found[0], hash));
                else return null;
                return found[0];
            }
            if (Range(address) is not { } range) return false;
            bool Argless(ulong at)
            {
                if (program.Helpers.At(at) is not
                    { Kind: HelperKind.ThrowNullReference or HelperKind.ThrowIndexOutOfRange,
                        IntArgs: 0, FloatArgs: 0, NoReturn: true, ReturnsValue: false } helper) return false;
                if (throws.TryGetValue(at, out var original)) return ReferenceEquals(original, helper);
                if (!capturing) return false;
                throws.Add(at, helper); return true;
            }
            bool floating = method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 };
            return Arm64ReceiverProof.IsUnused(model.Image, range.Start, range.End,
                    allowFloatingPointReturn: floating, arglessThrow: Argless,
                    allowVoidReturn: method.ReturnType.IsVoid) ||
                Environment.GetEnvironmentVariable("REWIND_NO_TRANSITIVE_RECEIVER") == null &&
                Arm64ReceiverProof.IsUnusedThroughCalls(model.Image, range.Start, range.End, Range,
                    allowFloatingPointReturn: floating, arglessThrow: Argless,
                    allowVoidReturn: method.ReturnType.IsVoid);
        }

        if (!Current()) return null;
        capturing = false;
        return new(program, method, Current);
    }

    /// <summary>Revalidate before emitting any part of this call.</summary>
    public bool IsCurrent(HCall call, Il2CppModel model) =>
        ReferenceEquals(_program.Model, model) && ReferenceEquals(call.Method, _target) &&
        ReferenceEquals(call.ReceiverIndependentTarget, _target) &&
        call.This != null && CanEvaluate(call.This) &&
        !call.Virtual && call.Constrained == null && call.Alternatives.Count == 0 &&
        call.MethodArguments.Length == 0 &&
        (call.DeclaringType == null || ReferenceEquals(call.DeclaringType, _target.DeclaringType.Sig)) &&
        ReferenceEquals(call.Type, _target.ReturnType) &&
        call.Arguments.Length == _target.Parameters.Length && _current();

    private static bool SignatureType(TypeSig type, bool allowVoid) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or
            Il2CppTypeEnum.String or Il2CppTypeEnum.Object || allowVoid && p.Element == Il2CppTypeEnum.Void,
        TypeDefSig { Definition: { IsValueType: false, IsEnum: false, IsGenericDefinition: false } } => true,
        _ => false,
    };

    private static (int, TypeDef, string, TypeSig, ushort, ushort, ushort, uint, uint, ulong, ulong, int)
        MethodState(MethodDef m) =>
        (m.Index, m.DeclaringType, m.Name, m.ReturnType, m.Flags, m.ImplFlags, m.Slot,
            m.Token, m.ReturnParameterToken, m.Address, m.AdjustorThunk, m.InvokerIndex);

    private static (int, int, string, TypeSig, ushort, uint) ParameterState(ParamDef p) =>
        (p.Index, p.Position, p.Name, p.Type, p.Attrs, p.Token);

    private static (int, AssemblyModel, string, string, Version, string, ulong, string, uint, uint,
        string, string, uint, uint, TypeDef?, TypeSig, TypeSig?, bool, bool, bool, int) TypeState(TypeDef t) =>
        (t.Index, t.Assembly, t.Assembly.Name, t.Assembly.ImageName, t.Assembly.Version, t.Assembly.Culture,
            t.Assembly.PublicKeyToken, Convert.ToHexString(t.Assembly.PublicKey), t.Assembly.Flags, t.Assembly.HashAlg,
            t.Name, t.Namespace, t.Flags, t.Token, t.DeclaringType, t.Sig, t.BaseType,
            t.IsValueType, t.IsEnum, t.IsByRefLike, t.GenericParameters.Length);

    // Reading an existing address value, or taking a local/argument's address,
    // introduces no managed null check. In particular &object.Field is excluded:
    // native ADD does not throw on null, while CIL ldflda does. Such a source needs
    // a separate exact preceding-access/CFG/lifetime proof, not just this target proof.
    internal static bool CanEvaluate(HExpr expression, int depth = 0)
    {
        if (depth > 32 || expression.Type is not (ByRefSig or PointerSig)) return false;
        return expression switch
        {
            HLocal local => ReferenceEquals(local.Type, local.Variable.Type),
            HArg => true,
            HCall call => ReferenceEquals(call.Type, call.Method.ReturnType),
            HAddressOf { Target: HLocal local } =>
                ReferenceEquals(local.Type, local.Variable.Type) &&
                ReferenceEquals(expression.Type.ElementType, local.Variable.Type),
            HAddressOf { Target: HArg argument } => ReferenceEquals(expression.Type.ElementType, argument.Type),
            // SRef is represented as &*pointer. BodyEmitter.Address(HDeref)
            // evaluates only the pointer, with no load/null check. Keep that
            // exact dual and recursively exclude a hidden field/element address.
            HAddressOf { Target: HDeref dereference } =>
                ReferenceEquals(expression.Type.ElementType, dereference.Type) &&
                ReferenceEquals(dereference.Pointer.Type?.ElementType, dereference.Type) &&
                CanEvaluate(dereference.Pointer, depth + 1),
            _ => false,
        };
    }
}
