using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Original Span<T> stores ByReference<T>._value as nint, but that field
    // represents a managed element reference. Reading it as a CLI integer loses
    // GC tracking and prevents subsequent native byte-index decomposition.
    // Restore only the complete original two-field chain via its exact public
    // library contract. GetReference does not insert Span[0]'s bounds check and
    // preserves the original data location even for an empty span.
    // https://learn.microsoft.com/dotnet/api/system.runtime.interopservices.memorymarshal.getreference
    // https://github.com/dotnet/corert/blob/master/src/System.Private.CoreLib/shared/System/Runtime/InteropServices/MemoryMarshal.cs
    private HExpr? SpanDataReference(HExpr expression)
    {
        // FieldPlace can stop at the complete one-word _pointer wrapper. Its
        // only original field is precisely the integer view ScalarOf would
        // otherwise select later; normalize that exact layout first.
        if (expression is HField { Type: GenericInstSig wrapped } wrapper &&
            wrapped.Definition.ReflectionName == "System.ByReference`1" &&
            _p.Layouts.Of(wrapped) is { Known: true, Size: 8, Fields.Length: 1 } one &&
            one.Fields[0] is { Offset: 0, Size: 8 } sole)
            expression = new HField { Object = wrapper, Field = sole.Field, DeclaringType = wrapped, Type = sole.Type };
        if (_ptr != 8 || expression is not HField
            {
                Object: HField { Object: { } span, DeclaringType: GenericInstSig spanType } pointer,
                DeclaringType: GenericInstSig referenceType
            } storage || span.Type?.Key != spanType.Key ||
            spanType.Arguments.Length != 1 || referenceType.Arguments.Length != 1 ||
            spanType.Definition.ReflectionName is not ("System.Span`1" or "System.ReadOnlySpan`1") ||
            referenceType.Definition.ReflectionName != "System.ByReference`1" ||
            !ReferenceEquals(_m.FindType(spanType.Definition.ReflectionName), spanType.Definition) ||
            !ReferenceEquals(_m.FindType("System.ByReference`1"), referenceType.Definition) ||
            !ReferenceEquals(spanType.Definition.Assembly, referenceType.Definition.Assembly) ||
            spanType.Arguments[0].Key != referenceType.Arguments[0].Key ||
            pointer.Type?.Key != referenceType.Key || pointer.Field.IsStatic || storage.Field.IsStatic ||
            pointer.Field.Name != "_pointer" || storage.Field.Name != "_value" ||
            storage.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I }) return null;

        var spanLayout = _p.Layouts.Of(spanType);
        var referenceLayout = _p.Layouts.Of(referenceType);
        if (!spanLayout.Known || spanLayout.Size != 16 || spanLayout.Align != 8 || spanLayout.Fields.Length != 2 ||
            !spanLayout.Fields.Any(f => f.Offset == 0 && f.Size == 8 && ReferenceEquals(f.Field, pointer.Field) && f.Type.Key == referenceType.Key) ||
            !spanLayout.Fields.Any(f => f.Offset == 8 && f.Size == 4 && f.Field.Name == "_length" && f.Type is PrimitiveSig { Element: Il2CppTypeEnum.I4 }) ||
            !referenceLayout.Known || referenceLayout.Size != 8 || referenceLayout.Align != 8 || referenceLayout.Fields.Length != 1 ||
            referenceLayout.Fields[0] is not { Offset: 0, Size: 8 } stored ||
            !ReferenceEquals(stored.Field, storage.Field) || stored.Type.Key != storage.Type.Key) return null;

        var marshal = _m.FindType("System.Runtime.InteropServices.MemoryMarshal");
        if (marshal == null || !ReferenceEquals(marshal.Assembly, spanType.Definition.Assembly))
        {
            Problem("original Span data reference requires its exact MemoryMarshal owner");
            return null;
        }
        TypeSig element = spanType.Arguments[0];
        TypeSig result = _m.Sigs.ByRef(element);
        var matches = marshal.Methods.Where(m => m.Name == "GetReference" && m.IsStatic && !m.IsVirtual &&
            (m.Flags & 7) == 6 && m.GenericParameters.Length == 1 && m.Parameters.Length == 1 &&
            _m.Sigs.Substitute(m.Parameters[0].Type, [], [element]).Key == spanType.Key &&
            _m.Sigs.Substitute(m.ReturnType, [], [element]).Key == result.Key).ToArray();
        if (matches.Length != 1)
        {
            Problem("original Span data reference requires one exact public GetReference<T>(Span<T>/ReadOnlySpan<T>) -> ref T signature");
            return null;
        }
        return new HCall { Method = matches[0], MethodArguments = [element], Arguments = [span], Type = result };
    }
}
