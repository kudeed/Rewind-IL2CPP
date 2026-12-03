using System.Buffers.Binary;
using System.Security.Cryptography;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A complete cleanup body whose root argument contains four words. This is a
/// memory-footprint witness only. It grants no argument trimming, return-lane,
/// purity, removal, or exception permission.
/// </summary>
internal sealed class Arm64CleanupContextExtent
{
    private readonly Func<bool>[] _current;
    internal TypeDef ValueOwner { get; }
    internal ulong Address { get; }
    internal const int RootSize = 32;
    private Arm64CleanupContextExtent(ulong address, TypeDef owner, Func<bool>[] current)
        => (Address, ValueOwner, _current) = (address, owner, current);
    internal bool Bound() => _current.All(check => check());

    // Exact register/control-flow profile, including every instruction beyond
    // RET. Zero entries are the five direct calls, bound independently below.
    // x19 alone retains the root across calls. Words +8/+16/+24 are pointers to
    // distinct caller cells; their own escape obligations are NOT discharged.
    private static readonly uint[] Shape =
    [
        0xA9BF4FFE, 0xF9400408, 0xAA0003F3, 0xB9400108, 0x36F80388,
        0xF9400A68, 0xF9400108, 0xF9401508, 0xB4000388, 0xF9400E69,
        0xF9400120, 0xB4000320, 0xB9401908, 0xB940B009, 0x6B09011F,
        0x54000221, 0x12800008, 0x12800001, 0x39032C1F, 0x3903241F,
        0xB900AC08, 0, 0xF9400E68, 0xF9400100, 0xB4000180,
        0xBD40A800, 0x5E21D800, 0, 0xF9400E68, 0xF9400100,
        0xB40000C0, 0, 0xF9400260, 0xB5000080, 0xA8C14FFE,
        0xD65F03C0, 0, 0
    ];

    internal static Arm64CleanupContextExtent? Capture(ProgramAnalysis program, ulong start)
    {
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            program.Abi is not Aapcs64Abi || !image.TrySpan(start, Shape.Length * 4, out var code) ||
            program.RangeOf(start) is not { } range || range.Start != start || range.Chained ||
            range.End - range.Start != (ulong)Shape.Length * 4) return null;
        var targets = new List<ulong>();
        for (int i = 0; i < Shape.Length; i++)
        {
            uint word = BinaryPrimitives.ReadUInt32LittleEndian(code[(i * 4)..]);
            if (Shape[i] != 0) { if (word != Shape[i]) return null; }
            else
            {
                if ((word & 0xFC000000) != 0x94000000 || start > long.MaxValue - 152UL) return null;
                long delta = (long)((int)(word << 6) >> 6) * 4;
                long target = (long)start + i * 4 + delta;
                if (target <= 0 || target >= (long)start && target < (long)range.End) return null;
                targets.Add((ulong)target);
            }
        }
        if (targets.Count != 5 || targets.Distinct().Count() != 5 ||
            CodeEpoch(program, start, range) is not { } body ||
            UnwindEpoch(image, range) is not { } unwind) return null;
        var checks = new List<Func<bool>> { body, unwind };
        TypeDef? owner = null;
        Il2CppTypeEnum?[] arguments = [Il2CppTypeEnum.I4, Il2CppTypeEnum.R4, null];
        for (int i = 0; i < 3; i++)
        {
            if (ManagedCallee(program, targets[i], arguments[i], out TypeDef? found) is not { } contract ||
                owner != null && !ReferenceEquals(owner, found)) return null;
            owner = found; checks.Add(contract);
        }
        if (owner == null || ThrowCallee(program, targets[3], HelperKind.ThrowNullReference) is not { } nullThrow ||
            ThrowCallee(program, targets[4], HelperKind.Throw) is not { } pendingThrow) return null;
        checks.Add(nullThrow); checks.Add(pendingThrow);
        return new Arm64CleanupContextExtent(start, owner, checks.ToArray());
    }

    private static Func<bool>? ManagedCallee(ProgramAnalysis program, ulong at,
        Il2CppTypeEnum? argument, out TypeDef? owner)
    {
        owner = null;
        Il2CppModel model = program.Model;
        if (!model.MethodsByAddress.TryGetValue(at, out var candidates) || candidates.Count != 1 ||
            model.InstsByAddress.TryGetValue(at, out var instances) && instances.Count != 0) return null;
        MethodDef method = candidates[0]; TypeDef type = method.DeclaringType;
        TypeSig? arg = argument is { } element ? model.Sigs.Primitive(element) : null;
        if (method.Index < 0 || method.Index >= model.Methods.Length || !ReferenceEquals(model.Methods[method.Index], method) ||
            !type.Methods.Contains(method) || method.Address != at || method.IsStatic || method.IsAbstract ||
            method.IsGenericDefinition || type.IsGenericDefinition || type.IsValueType || type.IsInterface ||
            (method.Flags & MethodDef.PInvokeImpl) != 0 || (method.ImplFlags & 0x1003) != 0 ||
            !ReferenceEquals(method.ReturnType, model.Sigs.Primitive(Il2CppTypeEnum.Void)) ||
            method.Parameters.Length != (arg == null ? 0 : 1) ||
            arg != null && (method.Parameters[0].Position != 0 || !ReferenceEquals(method.Parameters[0].Type, arg)) ||
            BooleanInvokerSignatureEpoch.Capture(model, [type.Sig, method.ReturnType, .. method.Parameters.Select(p => p.Type)]) is not { } signatures)
            return null;
        MethodAbi cached = program.Abi.For(method, [], []);
        MethodAbi fresh = new Aapcs64Abi(model, new LayoutCalculator(model)).For(method, [], []);
        if (!SameAbi(cached, fresh) || !fresh.Known || fresh.UsesFullySharedRuntime || fresh.UsesFullySharedReturnBuffer ||
            fresh.Return != ReturnKind.Void || fresh.Params.Count != (arg == null ? 2 : 3) ||
            fresh.Params[0] is not { Role: ParamRole.This, Position: 0, Pass: PassKind.Integer, Size: 8, Count: 1 } ||
            !ReferenceEquals(fresh.Params[0].Type, type.Sig) ||
            fresh.Params[^1].Role != ParamRole.MethodInfo || fresh.Params.Any(p => p.Pass == PassKind.Indirect || p.Count != 1)) return null;
        int index = method.Index; ushort flags = method.Flags, impl = method.ImplFlags;
        ParamDef[] parameters = method.Parameters; ParamDef[] values = [.. parameters];
        var parameterValues = parameters.Select(p => (p.Type, p.Position, p.Index, p.Attrs)).ToArray();
        GenericParam[] generic = method.GenericParameters; MethodDef[] methods = type.Methods;
        owner = type;
        return () => signatures.Unchanged() && method.Index == index && index < model.Methods.Length &&
            ReferenceEquals(model.Methods[index], method) && method.Address == at && ReferenceEquals(method.DeclaringType, type) &&
            method.Flags == flags && method.ImplFlags == impl && ReferenceEquals(method.Parameters, parameters) &&
            ReferenceEquals(method.GenericParameters, generic) && generic.Length == 0 &&
            ReferenceEquals(type.Methods, methods) && methods.Contains(method) && parameters.SequenceEqual(values) &&
            Enumerable.Range(0, values.Length).All(i => (values[i].Type, values[i].Position, values[i].Index, values[i].Attrs) == parameterValues[i]) &&
            model.MethodsByAddress.TryGetValue(at, out var now) && ReferenceEquals(now, candidates) && now.Count == 1 &&
            ReferenceEquals(now[0], method) && (!model.InstsByAddress.TryGetValue(at, out var inst) || inst.Count == 0) &&
            SameAbi(program.Abi.For(method, [], []), fresh) &&
            SameAbi(new Aapcs64Abi(model, new LayoutCalculator(model)).For(method, [], []), fresh);
    }

    internal static bool SameAbi(MethodAbi a, MethodAbi b) => a.Known == b.Known && a.Return == b.Return &&
        ReferenceEquals(a.ReturnType, b.ReturnType) && a.ReturnSize == b.ReturnSize && a.ReturnCount == b.ReturnCount &&
        a.ReturnIsDouble == b.ReturnIsDouble && a.UsesFullySharedRuntime == b.UsesFullySharedRuntime &&
        a.UsesFullySharedReturnBuffer == b.UsesFullySharedReturnBuffer && a.Params.SequenceEqual(b.Params);

    private static Func<bool>? ThrowCallee(ProgramAnalysis program, ulong at, HelperKind kind)
    {
        HelperInfo? helper = program.Helpers.At(at);
        if (helper == null || helper.Kind != kind || !helper.NoReturn || helper.ReturnsValue || helper.FloatArgs != 0 ||
            helper.IsDouble || helper.BufferFirst || (kind == HelperKind.ThrowNullReference ? helper.IntArgs != 0 : helper.IntArgs is not (1 or 2)) ||
            program.Model.MethodsByAddress.TryGetValue(at, out var managed) && managed.Count != 0 ||
            program.Model.InstsByAddress.TryGetValue(at, out var insts) && insts.Count != 0 ||
            program.RangeOf(at) is not { } range || CodeEpoch(program, at, range) is not { } code) return null;
        return () => ReferenceEquals(program.Helpers.At(at), helper) && code() &&
            (!program.Model.MethodsByAddress.TryGetValue(at, out var now) || now.Count == 0) &&
            (!program.Model.InstsByAddress.TryGetValue(at, out var current) || current.Count == 0);
    }

    private static Func<bool>? CodeEpoch(ProgramAnalysis program, ulong start, FunctionRange range)
    {
        NativeImage image = program.Model.Image;
        if (range.Start != start || range.Chained || range.End <= start || range.End - start > 16384 ||
            image.FunctionTable.Count(r => r.Start == start) != 1 || !image.FunctionTable.Contains(range) ||
            image.FunctionTable.Any(r => start < r.Start && r.Start < range.End) || !program.Context.IsFunctionStart(start) ||
            !CodeRange(image, start, range.End - start) || !image.TrySpan(start, (int)(range.End - start), out var bytes)) return null;
        byte[] saved = bytes.ToArray(); ImageSection[] sections = image.Sections.ToArray();
        return () => ReferenceEquals(program.Model.Image, image) && program.RangeOf(start) == range &&
            image.FunctionTable.Count(r => r.Start == start) == 1 && image.FunctionTable.Contains(range) &&
            !image.FunctionTable.Any(r => start < r.Start && r.Start < range.End) && program.Context.IsFunctionStart(start) &&
            image.Sections.SequenceEqual(sections) && CodeRange(image, start, (ulong)saved.Length) &&
            image.TrySpan(start, saved.Length, out var current) && current.SequenceEqual(saved);
    }

    private static bool CodeRange(NativeImage image, ulong at, ulong size) => ReadRange(image, at, size, executable: true);
    private static bool ReadRange(NativeImage image, ulong at, ulong size, bool executable = false)
    {
        if (size == 0 || at > ulong.MaxValue - size) return false;
        bool covered = false;
        foreach (ImageSection s in image.Sections)
        {
            if (s.Size == 0) continue;
            if (s.Va > ulong.MaxValue - s.Size) return false;
            if (s.Va >= at + size || s.End <= at) continue;
            if ((s.Flags & SectionFlags.Read) == 0 || (s.Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0 ||
                s.IsExecutable != executable) return false;
            covered |= s.Va <= at && s.End >= at + size;
        }
        return covered;
    }

    // Exact raw start->FDE binding independently checks the cached unwind map.
    // Capture once per candidate, never once per callee or instruction.
    private static Func<bool>? UnwindEpoch(NativeImage image, FunctionRange range)
    {
        if (image is not ElfImage elf) return () => true;
        ImageSection[] headers = image.Sections.Where(s => s.Name == ".eh_frame_hdr").Take(2).ToArray();
        if (headers.Length != 1 || headers[0].Va > long.MaxValue - 8_000_012UL ||
            !image.TrySpan(headers[0].Va, 12, out var prefix) || prefix[0] != 1 || prefix[1] != 0x1B || prefix[2] != 3 || prefix[3] != 0x3B)
            return null;
        uint count = BinaryPrimitives.ReadUInt32LittleEndian(prefix[8..]);
        if (count is 0 or > 1_000_000) return null;
        int size = checked(12 + (int)count * 8); ulong address = headers[0].Va;
        if ((ulong)size > headers[0].Size || !ReadRange(image, address, (ulong)size) || !image.TrySpan(address, size, out var index)) return null;
        long previous = -1; ulong fde = 0;
        for (int i = 0; i < count; i++)
        {
            long start = (long)address + BinaryPrimitives.ReadInt32LittleEndian(index[(12 + i * 8)..]);
            if (start <= previous || start <= 0) return null;
            previous = start;
            if ((ulong)start == range.Start)
            {
                long pointer = (long)address + BinaryPrimitives.ReadInt32LittleEndian(index[(16 + i * 8)..]);
                if (pointer <= 0) return null;
                fde = (ulong)pointer;
            }
        }
        if (fde == 0 || !elf.TryGetLsdaFreeUnwindRange(range.Start, out var verified) || verified.Start != range.Start ||
            verified.End != range.End || verified.Chained || verified.UnwindInfo != fde ||
            range.UnwindInfo != 0 && range.UnwindInfo != fde || !image.TrySpan(fde, 17, out var fdeHead)) return null;
        uint n = BinaryPrimitives.ReadUInt32LittleEndian(fdeHead), distance = BinaryPrimitives.ReadUInt32LittleEndian(fdeHead[4..]);
        if (n is < 13 or > 65532 || distance == 0 || distance > fde + 4 || fdeHead[16] != 0) return null;
        ulong cie = fde + 4 - distance;
        if (!image.TrySpan(cie, 4, out var cieHead)) return null;
        uint cn = BinaryPrimitives.ReadUInt32LittleEndian(cieHead);
        if (cn is < 13 or > 4092 || !ReadRange(image, fde, n + 4UL) || !ReadRange(image, cie, cn + 4UL) ||
            !image.TrySpan(fde, (int)n + 4, out var fdeBytes) || !image.TrySpan(cie, (int)cn + 4, out var cieBytes)) return null;
        byte[] h = SHA256.HashData(index), fb = fdeBytes.ToArray(), cb = cieBytes.ToArray();
        ImageSection[] sections = image.Sections.ToArray();
        return () => image.Sections.SequenceEqual(sections) && ReadRange(image, address, (ulong)size) &&
            image.TrySpan(address, size, out var now) && SHA256.HashData(now).AsSpan().SequenceEqual(h) &&
            elf.TryGetLsdaFreeUnwindRange(range.Start, out var current) && current == verified &&
            ReadRange(image, fde, (ulong)fb.Length) && ReadRange(image, cie, (ulong)cb.Length) &&
            image.TrySpan(fde, fb.Length, out var fn) && fn.SequenceEqual(fb) &&
            image.TrySpan(cie, cb.Length, out var ci) && ci.SequenceEqual(cb);
    }
}
