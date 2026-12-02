using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool EmitReferenceTypeQuery(Node call, HelperInfo helper, bool tail)
    {
        if (helper is not { Kind: HelperKind.IsReferenceOrContainsReferences, IntArgs: 1, FloatArgs: 0,
                ReturnsValue: true, NoReturn: false, BufferFirst: false, IsDouble: false } ||
            call.Dead || call.Op is not (Op.Call or Op.TailCall) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false, Slots.Count: 1 } info ||
            call.In.Length != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, _fn.Regs.IntRegisterOf(IntArgPosition(0, 0))) ||
            IntAt(call, IntArgPosition(0, 0)) is not { Dead: false } descriptor ||
            descriptor.Type.Bytes() != _ptr || Eval(descriptor) is not SMethod { Inst: { } inst } named ||
            !ReferenceEquals(inst.Method, named.Method) || named.Method.GenericParameters.Length != 1 ||
            inst.ClassArguments.Length != named.Method.DeclaringType.GenericParameters.Length ||
            inst.MethodArguments.Length != 1 || inst.MethodArguments[0] is not { } type ||
            Open(type) || !Nameable(type) || !ReferenceQueryType(type, 0)) return false;
        TypeDef? owner = _m.FindType("System.Runtime.CompilerServices.RuntimeHelpers");
        if (owner == null || _object.Definition is not { } objectType ||
            !ReferenceEquals(owner.Assembly, objectType.Assembly) || owner.GenericParameters.Length != 0 ||
            owner.Methods.Any(m => m.Name == ".cctor")) return false;
        MethodDef[] candidates = owner.Methods.Where(m =>
            m.Name == "IsReferenceOrContainsReferences" && m.IsStatic && !m.IsVirtual &&
            (m.Flags & MethodDef.AccessMask) == 6 && (m.Flags & MethodDef.PInvokeImpl) == 0 &&
            m.GenericParameters.Length == 1 && m.GenericParameters[0].Flags == 0 &&
            m.GenericParameters[0].Constraints.Length == 0 && m.Parameters.Length == 0 &&
            m.ReturnType.Key == _bool.Key).ToArray();
        if (candidates.Length != 1) return false;
        // The helper consumes the actual generic method's sole method argument. It does not
        // query its declaring type, use a raw shared-body placeholder, or run that type's cctor.
        // Calling the canonical CLR operation preserves recursively contained references and
        // reified own T; no native layout or reference-sharing assumption decides the answer.
        FinishCall(call, new HCall { Method = candidates[0], MethodArguments = [type], Arguments = [], Type = _bool },
            ReturnKind.Integer, _bool, tail);
        return true;
    }

    private static bool ReferenceQueryType(TypeSig type, int depth)
    {
        if (depth > 32 || type.IsVoid || type.Definition?.IsByRefLike == true ||
            type is PrimitiveSig { Element: Il2CppTypeEnum.TypedByRef } ||
            CallingConvention.IsFullySharedPlaceholder(type)) return false;
        return type switch
        {
            PrimitiveSig => true,
            TypeDefSig t => t.Definition.GenericParameters.Length == 0,
            GenericParamSig p => (p.Parameter.Flags & 0x20) == 0 && OnlyOwnParameters(type),
            GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length &&
                g.Arguments.All(a => ReferenceQueryType(a, depth + 1)),
            SzArraySig a => ReferenceQueryType(a.ElementType, depth + 1),
            ArraySig a => a.Rank > 0 && ReferenceQueryType(a.ElementType, depth + 1),
            _ => false,
        };
    }
}
