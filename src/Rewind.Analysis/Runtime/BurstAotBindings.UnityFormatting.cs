using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private static bool UnityRequestFormatting(ElfImage image, A64Instruction[] aot, int maximumStringBytes)
    {
        A64Instruction[]? format = Body(image, aot[108].Target, UnityFormatSignature);
        A64Instruction[]? hash = Body(image, aot[122].Target, UnitySpookyLong);
        A64Instruction[]? hashFormat = Body(image, aot[128].Target, UnityFormatHash);
        if (format == null || hash == null || hashFormat == null ||
            Body(image, hashFormat[9].Target, UnityHexBytes) is not { } hex ||
            Body(image, format[15].Target, UnityFormatType) is not { } type ||
            format[99].Target != format[15].Target ||
            !UnityApiThunk(image, format[11].Target, "il2cpp_method_get_class", 1) ||
            !UnityApiThunk(image, format[12].Target, "il2cpp_class_get_type", 1) ||
            !UnityApiThunk(image, format[17].Target, "il2cpp_method_get_name", 1) ||
            !UnityApiThunk(image, format[81].Target, "il2cpp_method_get_param", 2) ||
            format[121].Target != format[81].Target ||
            ReadOnlyPointer(image, type[4], type[7]) is not { } typeApi ||
            !UnityBoundApi(image, typeApi, "il2cpp_type_get_assembly_qualified_name") ||
            ReadOnlyPointer(image, type[22], type[24]) is not { } freeApi ||
            !UnityBoundApi(image, freeApi, "il2cpp_free") ||
            !Literal(image, format[29], format[30], "::") ||
            !Literal(image, format[34], format[35], "(") ||
            !Literal(image, format[89], format[90], "|") ||
            !Literal(image, format[125], format[126], ")") ||
            !Literal(image, hex[1], hex[2], "0123456789abcdef")) return false;
        // The exact AOT request body supplies zero seed words and the precise UTF-8 byte count.
        // The short-path branch of SpookyHash is unreachable for NativeRequestSignature's bound.
        if (!Imported(image, hash[110].Target, "memcpy") || !Imported(image, hash[117].Target, "memset") ||
            !Imported(image, format[33].Target, "strlen") ||
            !Imported(image, format[64].Target, "memcpy") ||
            !Imported(image, type[17].Target, "strlen") ||
            !Imported(image, hashFormat[16].Target, "strlen") ||
            !Imported(image, format[141].Target, "__stack_chk_fail") ||
            !Imported(image, type[50].Target, "__stack_chk_fail") ||
            !Imported(image, hashFormat[29].Target, "__stack_chk_fail")) return false;
        // Bind every actual temporary-string destruction in the original request to the same
        // manager release entry used by the formatted type intermediates. A format/resize proof
        // cannot silently approve a different free callback in the outer request.
        if (new[] {46,77,86,104,146,156}.Any(i => aot[i].Target != format[78].Target) ||
            aot[169].Target != format[141].Target) return false;
        return UnitySignatureStrings(image, format, type, hashFormat, maximumStringBytes);
    }

    private static bool UnitySignatureStrings(ElfImage image, A64Instruction[] format,
        A64Instruction[] type, A64Instruction[] hashFormat, int maximumStringBytes)
    {
        A64Instruction[]? resize = Body(image, format[53].Target, UnityStringResize);
        A64Instruction[]? append = Body(image, format[96].Target, UnityStringAppend);
        A64Instruction[]? assign = Body(image, type[21].Target, UnityStringAssign);
        if (resize == null || append == null || assign == null ||
            hashFormat[20].Target != type[21].Target ||
            format[109].Target != format[96].Target || format[129].Target != format[96].Target ||
            resize[13].Target != append[51].Target || append[57].Target != append[51].Target ||
            assign[39].Target != append[51].Target ||
            Body(image, assign[39].Target, UnityStringGrow) is not { } grow ||
            !Imported(image, append[24].Target, "memcpy") ||
            !Imported(image, assign[43].Target, "memcpy") ||
            !Imported(image, assign[60].Target, "memmove") ||
            !Imported(image, grow[55].Target, "memcpy") || grow[71].Target != grow[55].Target)
            return false;
        if (format[78].Target != format[118].Target || type[50].Target != format[141].Target ||
            hashFormat[29].Target != format[141].Target) return false;
        // All three identities come from this request's original bodies. The object-source,
        // full scalar-writer closure and private TLS lifetime are independently required; a
        // matching allocator vtable or a finite registry count alone does not admit the route.
        return UnityRequestAllocatorDomain(image, grow[51].Target, grow[23].Target,
            format[78].Target, maximumStringBytes, UnityRequestStringAlignment);
    }

    private static bool Literal(ElfImage image, A64Instruction page, A64Instruction add, string text) =>
        PageOffset(page, add) is { } address && ReadOnlyCString(image, address, text.Length + 1) == text;
}
