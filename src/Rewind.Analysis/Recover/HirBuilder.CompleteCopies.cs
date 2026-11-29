using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A receiver can nominate declarations; neither its type nor a signature/size match accepts one.
    // Every survivor is checked against the entire registered body before the call target changes.
    private CallTarget? ReceiverBodyCopy(Node call, ulong address)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || !_p.OwnTranslation || _p.Translations != 1 ||
            _p.CheckingCopies || _p.NamedVerifier == null || IntAt(call, 0) is not { } first) return null;
        TypeSig? receiver = Peek(first) switch
        {
            SVal { Type: { } type } when IsReference(type) => type,
            SRef { Type: { IsValueType: true } type } => type,
            SVal { Type: ByRefSig { ElementType: { IsValueType: true } type } } => type,
            _ => null,
        };
        if (receiver?.Definition is not { } declaration || receiver.ContainsGenericParameter ||
            declaration.GenericParameters.Length != 0) return null;

        var candidates = new List<MethodDef>();
        var seen = new HashSet<TypeDef>();
        for (TypeDef? type = declaration; type != null; type = type.BaseType?.Definition)
        {
            if (!seen.Add(type) || seen.Count > 16 || type.GenericParameters.Length != 0) return null;
            foreach (MethodDef method in type.Methods)
            {
                if (method.IsStatic || !CompleteBodyIdentity.Eligible(method)) continue;
                MethodAbi abi = _p.Abi.For(method, [], []);
                if (!abi.Known || abi.This is not { Position: 0 } || !CopyInputsPresent(call, abi)) continue;
                candidates.Add(method);
                // A truncated candidate set could conceal another equally valid declaration.
                if (candidates.Count > 64) return null;
            }
        }
        MethodDef? found = null;
        foreach (MethodDef method in candidates)
        {
            if (!_p.IsCopyOf(address, method, null)) continue;
            if (found != null && !ReferenceEquals(found, method)) return null;
            found = method;
        }
        if (found == null) return null;
        _h.Notes.Add($"call target 0x{address:X} has the complete ordered body of {found.FullName}");
        return new CallTarget { Methods = [found] };
    }

    private bool CopyInputsPresent(Node call, MethodAbi abi)
    {
        foreach (AbiParam parameter in abi.Params)
        {
            if (parameter.Role == ParamRole.MethodInfo) continue;
            if (parameter.Pass is PassKind.Float or PassKind.FloatAggregate)
            {
                int count = parameter.Pass == PassKind.FloatAggregate ? parameter.Count : 1;
                for (int i = 0; i < count; i++)
                {
                    int register = _fn.Regs.FloatRegisterOf(parameter.Position + i);
                    if (register < 0 || Input(call, ArgSlotKind.FloatReg, register * 4) is not { } low ||
                        low.Op == Op.Undef) return false;
                    if (parameter.IsDouble && (Input(call, ArgSlotKind.FloatReg, register * 4 + 1) is not { } high ||
                        high.Op == Op.Undef)) return false;
                }
            }
            else
            {
                int count = parameter.Pass == PassKind.IntegerPair ? parameter.Count : 1;
                for (int i = 0; i < count; i++)
                    if (IntAt(call, parameter.Position + i) is not { } input || input.Op == Op.Undef ||
                        Peek(input) is SJunk) return false;
            }
        }
        return true;
    }
}
