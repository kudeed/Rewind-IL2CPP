using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// A signature alone does not certify an arbitrary indirect branch. This exact
// generated wrapper preserves three explicit arguments, resolves the original
// fully qualified icall name into its private lazy cache, and tail-calls that
// same function. Calls, throws, memory effects and the original IR stay intact.
internal static class KnownInternalMemoryIcallProof
{
    private const string Owner = "Unity.Collections.LowLevel.Unsafe.UnsafeUtility";
    private const string Literal = Owner + "::MemCpy(System.Void*,System.Void*,System.Int64)";

    // The six variable instructions are independently checked below: cache and
    // name ADRP, cache LDR/STR, name ADD, and the registered resolver BL.
    private static readonly uint?[] Form =
    [
        0xf81d0ffe, 0xa90157f6, 0xa9024ff4, null, 0xaa0203f3,
        0xaa0103f4, null, 0xaa0003f5, 0xb50000c3, null,
        null, null, 0xaa0003e3, null, 0xaa1503e0,
        0xaa1403e1, 0xaa1303e2, 0xa9424ff4, 0xa94157f6,
        0xf84307fe, 0xd61f0060,
    ];

    internal static bool TryProve(ProgramAnalysis program, ulong start, ulong end, byte register,
        IEnumerable<MethodDef> methods) =>
        TryMatch(program.Model.Image, start, end, register, methods, program.Helpers.At);

    internal static bool TryMatch(NativeImage image, ulong start, ulong end, byte register,
        IEnumerable<MethodDef> methods, Func<ulong, HelperInfo?> helperAt)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 || register is < 3 or > 7 ||
            start > ulong.MaxValue - (ulong)Form.Length * 4 || end != start + (ulong)Form.Length * 4 ||
            (start & 3) != 0 || image.SectionAt(start) is not { IsExecutable: true } code ||
            end > code.End || !image.IsMapped(start, Form.Length * 4)) return false;
        MethodDef[] originals = methods.Take(2).ToArray();
        if (originals.Length != 1) return false;
        MethodDef method = originals[0];
        if (method.Address != start || !method.IsStatic || method.IsAbstract || method.IsVirtual ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition ||
            method.DeclaringType.Assembly.Name != "UnityEngine.CoreModule" ||
            method.DeclaringType.ReflectionName != Owner || method.Name != "MemCpy" ||
            (method.ImplFlags & (ushort)MethodImplAttributes.InternalCall) == 0 ||
            !method.ReturnType.IsVoid || method.Parameters.Length != 3 ||
            method.Parameters[0].Type is not PointerSig { ElementType.IsVoid: true } ||
            method.Parameters[1].Type is not PointerSig { ElementType.IsVoid: true } ||
            method.Parameters[2].Type is not PrimitiveSig { Element: Il2CppTypeEnum.I8 } ||
            method.Parameters.Where((parameter, i) => parameter.Position != i).Any()) return false;
        // The bounded word proof does not inspect any out-of-range handler.
        // Cleanup, catch-all and exception-specification pads also need proof.
        if (image is ElfImage elf && elf.ExceptionTableOf(start) is { HasLandingPads: true }) return false;
        var words = new uint[Form.Length];
        for (int i = 0; i < words.Length; i++)
        {
            words[i] = image.U32(start + (ulong)i * 4);
            if (Form[i] is uint expected && words[i] != expected) return false;
        }
        if ((words[3] & 0x9f00001f) != 0x90000016 ||
            (words[6] & 0xffc003ff) != 0xf94002c3 ||
            (words[9] & 0x9f00001f) != 0x90000000 ||
            (words[10] & 0xffc003ff) != 0x91000000 ||
            (words[11] & 0xfc000000) != 0x94000000 ||
            (words[13] & 0xffc003ff) != 0xf90002c0) return false;
        A64Instruction Decode(int i) => A64Decoder.Decode(words[i], start + (ulong)i * 4);
        var cachePage = Decode(3); var load = Decode(6); var guard = Decode(8);
        var namePage = Decode(9); var nameOffset = Decode(10); var lookup = Decode(11); var store = Decode(13);
        if (cachePage.Op != A64Op.Adrp || namePage.Op != A64Op.Adrp ||
            load.Op != A64Op.Ldr || store.Op != A64Op.Str || load.Imm != store.Imm || load.Imm < 0 ||
            guard.Op != A64Op.Cbnz || guard.Target != start + 56 ||
            nameOffset.Op != A64Op.AddImm || nameOffset.Imm is < 0 or > 4095 ||
            lookup.Op != A64Op.Bl || helperAt(lookup.Target) is not
                { Kind: HelperKind.ResolveICall, IntArgs: 1, NoReturn: false, ReturnsValue: true }) return false;
        ulong cacheOffset = (ulong)load.Imm, textOffset = (ulong)nameOffset.Imm;
        if (cachePage.Target > ulong.MaxValue - cacheOffset || namePage.Target > ulong.MaxValue - textOffset) return false;
        ulong cache = cachePage.Target + cacheOffset, text = namePage.Target + textOffset;
        if ((cache & 7) != 0 || cache > ulong.MaxValue - 8 ||
            image.SectionAt(cache) is not { IsWritable: true, IsExecutable: false } data || cache + 8 > data.End ||
            !image.TryPtr(cache, out ulong initial) || initial != 0 ||
            image.SectionAt(text) is not { IsWritable: false, IsExecutable: false } strings ||
            text > ulong.MaxValue - (ulong)Literal.Length - 1 || text + (ulong)Literal.Length + 1 > strings.End ||
            image.TryCString(text, Literal.Length + 1) != Literal) return false;
        // The original x3 is overwritten by the cache load before any read.
        // x4..x7 have no instruction operands; resolver takes x0 only and the
        // exact non-generic void memory service takes x0/x1/x2 only.
        return true;
    }
}
