using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Burst's ILPostProcessing emits a Cdecl calli with exactly Invoke's own
    // signature. Preserve its pointer check and its managed branch independently;
    // neither Marshal delegate conversion nor unconditional managed dispatch has
    // the same ABI/behavior as this instruction.
    private bool TryEmitBurstDirectCall(Node call, Sem target, bool tail)
    {
        const string suffix = "$BurstDirectCall";
        if (!_method.IsStatic || _method.Name != "Invoke" || _method.IsGenericDefinition ||
            _method.DeclaringType.IsGenericDefinition || !_method.DeclaringType.Name.EndsWith(suffix, StringComparison.Ordinal) ||
            target is not SVal { Expr: HLocal pointer } || pointer.Variable.Type.Key != _nint.Key) return false;
        string originalOwner = _method.DeclaringType.ReflectionName;
        string delegateName = originalOwner[..^suffix.Length] + "$PostfixBurstDelegate";
        TypeDef? delegateType = _m.Types.FirstOrDefault(t => t.ReflectionName == delegateName);
        MethodDef[] signatures = delegateType?.Methods.Where(m => m.Name == "Invoke" && !m.IsStatic && !m.IsGenericDefinition &&
            m.ImplFlags == 3 && m.ReturnType.Key == _method.ReturnType.Key &&
            m.Parameters.Select(p => p.Type.Key).SequenceEqual(_method.Parameters.Select(p => p.Type.Key))).ToArray() ?? [];
        if (signatures.Length != 1 || delegateType?.BaseType?.Definition?.ReflectionName != "System.MulticastDelegate") return false;
        bool NativeType(TypeSig type) => type.IsVoid || (type is ByRefSig byRef ? IsUnmanagedBlockType(byRef.ElementType) : IsUnmanagedBlockType(type));
        if (!NativeType(_method.ReturnType) || _method.Parameters.Any(p => p.Type.IsVoid || !NativeType(p.Type))) return false;
        int producerCount = 0;
        foreach (HBlock block in _h.Blocks)
            foreach (HStmt statement in block.Statements)
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HCall { NativeIndirectCdecl: false, This: null, Method: { IsStatic: true, ReturnType.IsVoid: true, Name: "GetFunctionPointerDiscard" } producer,
                        Arguments: [HAddressOf { Target: HLocal variable }] } &&
                        ReferenceEquals(producer.DeclaringType, _method.DeclaringType) &&
                        producer.Parameters is [{ Type: ByRefSig parameter }] && parameter.ElementType.Key == _nint.Key &&
                        ReferenceEquals(variable.Variable, pointer.Variable)) producerCount++;
                });
        if (producerCount != 1) return false;
        BuildCall(call, _method, [], [], isVirtual: false, tail, null, skipFirst: false, nativePointer: pointer);
        _h.Notes.Add($"Original Burst Cdecl calli signature and pointer producer retained at 0x{call.Addr:X}");
        return true;
    }
}
