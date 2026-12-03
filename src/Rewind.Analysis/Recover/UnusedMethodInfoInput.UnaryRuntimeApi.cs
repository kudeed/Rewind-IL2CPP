using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    private const string ClassInitApiName = "il2cpp_runtime_class_init";

    // Cheap reject-only check. It grants no continuation until the complete raw
    // export, exact ranges, implementation and freshness contract below is captured.
    private static bool PotentialUnaryRuntimeCall(ProgramAnalysis program, ulong at)
    {
        NativeImage image = program.Model.Image;
        if (image is not ElfImage || image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            !image.Exports.TryGetValue(ClassInitApiName, out ulong api) || api == 0 ||
            (api & 3) != 0 || (at & 3) != 0 || !image.IsMapped(api, 4) || !image.IsMapped(at, 4) ||
            program.RangeOf(api) is not { } apiRange || apiRange.Start != api || apiRange.End != api + 4 ||
            program.RangeOf(at) is not { } targetRange || targetRange.Start != at || targetRange.End != at + 4)
            return false;
        A64Instruction exported = A64Decoder.Decode(image.U32(api), api);
        A64Instruction candidate = A64Decoder.Decode(image.U32(at), at);
        return Arm64CompleteHelperBodies.TailBranch(exported) && exported.Target != api &&
            Arm64CompleteHelperBodies.TailBranch(candidate) && candidate.Target == exported.Target && candidate.Target != at;
    }

    // The same semantic API anchor already used by Arm64ClassConstructorShape:
    // synchronization, recursion and cached constructor exceptions remain effects
    // of the original call. This contract proves only that an extra incoming GP
    // argument is not an API input. It never claims a physical clobber or no EH.
    private sealed class NativeClassInitApi
    {
        private sealed record Body(FunctionRange Range, A64Instruction[] Code, Func<bool> Bytes, Func<bool> Unwind);
        private readonly ProgramAnalysis _program;
        private readonly ElfImage _image;
        private readonly NativeUnwindHeader _header;
        private readonly NativeRuntimeExport _export;
        private readonly Dictionary<ulong, Body> _bodies = [];
        private readonly HashSet<ulong> _accepted = [];
        private ulong _implementation;
        private bool _sealed;

        private NativeClassInitApi(ProgramAnalysis program, ElfImage image,
            NativeUnwindHeader header, NativeRuntimeExport export)
        { _program = program; _image = image; _header = header; _export = export; }

        internal static NativeClassInitApi? Capture(ProgramAnalysis program, NativeUnwindHeader header)
        {
            if (program.Model.Image is not ElfImage image || NativeRuntimeExport.Capture(image, ClassInitApiName) is not { } export)
                return null;
            var proof = new NativeClassInitApi(program, image, header, export);
            if (Arm64ClassConstructorShape.FromExports(image.Exports, proof.CodeAt) is not { } contract ||
                !proof._bodies.TryGetValue(export.Entry, out Body? entry) || entry.Range.End != entry.Range.Start + 4 ||
                !proof._bodies.ContainsKey(contract.Entry)) return null;
            proof._implementation = contract.Entry;
            return proof;
        }

        internal bool CaptureCall(ulong at)
        {
            if (_sealed || _accepted.Count >= 8 && !_accepted.Contains(at) ||
                CodeAt(at) is not [var branch] || !Arm64CompleteHelperBodies.TailBranch(branch) ||
                branch.Target != _implementation || branch.Target == at) return false;
            _accepted.Add(at);
            return true;
        }

        internal bool Allows(ulong at) => _sealed && _accepted.Contains(at);

        internal Func<bool> Seal()
        {
            _sealed = true;
            var bodies = _bodies.ToArray(); ulong[] accepted = [.. _accepted];
            // The owning native proof checks the shared header hash once before
            // this epoch and re-proves with the frozen set of accepted call sites.
            return () => ReferenceEquals(_program.Model.Image, _image) && _sealed &&
                _export.Unchanged() && _accepted.SetEquals(accepted) && _bodies.Count == bodies.Length &&
                bodies.All(row => _bodies.TryGetValue(row.Key, out Body? current) && ReferenceEquals(current, row.Value) &&
                    current.Bytes() && current.Unwind());
        }

        private A64Instruction[] CodeAt(ulong at)
        {
            if (_bodies.TryGetValue(at, out Body? previous)) return previous.Code;
            if (_sealed || _bodies.Count >= 10 || _program.Context.IsManaged(at) ||
                CaptureCode(_program, at) is not { } bytes || _program.RangeOf(at) is not { } range ||
                range.End - range.Start is < 4 or > 65536 || ((range.Start | range.End) & 3) != 0 ||
                _program.Context.NextFunctionStart(at) is var next && next != 0 && next < range.End ||
                !RuntimeCodeReadOnly(_image, range) ||
                CaptureApiUnwind(_image, range, _header) is not { } unwind) return [];
            var code = new A64Instruction[checked((int)(range.End - range.Start) / 4)];
            for (int i = 0; i < code.Length; i++)
            {
                ulong pc = at + (ulong)i * 4; code[i] = A64Decoder.Decode(_image.U32(pc), pc);
                if (code[i].IsInvalid || code[i].Op is A64Op.Unknown or A64Op.Vector) return [];
            }
            ulong nextStart = _program.Context.NextFunctionStart(at);
            Func<bool> currentCode = () => bytes() && !_program.Context.IsManaged(at) &&
                _program.Context.NextFunctionStart(at) == nextStart && RuntimeCodeReadOnly(_image, range);
            _bodies.Add(at, new(range, code, currentCode, unwind));
            return code;
        }
    }

    private static bool RuntimeCodeReadOnly(ElfImage image, FunctionRange range)
    {
        if (range.End <= range.Start) return false;
        bool covered = false;
        foreach (ImageSection section in image.Sections)
        {
            if (section.Size == 0) continue;
            if (section.Va > ulong.MaxValue - section.Size) return false;
            if (section.Va >= range.End || section.End <= range.Start) continue;
            if ((section.Flags & SectionFlags.Read) == 0 ||
                (section.Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0) return false;
            covered |= section.IsExecutable && section.Va <= range.Start && section.End >= range.End;
        }
        return covered;
    }

    // Bind the complete function extent and all raw metadata read for a trusted
    // runtime API implementation. Unlike an ordinary private callee, an API may
    // have a C++ LSDA: we neither discard its exceptions nor infer an unprotected
    // caller interval. Ordinary call-chain CaptureNonLsdaFunctionUnwind is unchanged.
    private static Func<bool>? CaptureApiUnwind(ElfImage image, FunctionRange range, NativeUnwindHeader header)
    {
        if (range.Chained || !header.TryFde(image, range.Start, out ulong fde) ||
            fde > (ulong)long.MaxValue - 8 || !image.TrySpan(fde, 17, out var prefix)) return null;
        uint length = BinaryPrimitives.ReadUInt32LittleEndian(prefix);
        uint displacement = BinaryPrimitives.ReadUInt32LittleEndian(prefix[4..]);
        if (length is < 13 or > 65532 || displacement == 0 || displacement > fde + 4 ||
            !NativeMetadataReadOnly(image, fde, length + 4UL) ||
            !image.TrySpan(fde, checked((int)length + 4), out var rawFde)) return null;
        long start;
        try { start = checked((long)fde + 8 + BinaryPrimitives.ReadInt32LittleEndian(prefix[8..])); }
        catch (OverflowException) { return null; }
        if (start < 0 || (ulong)start != range.Start ||
            BinaryPrimitives.ReadUInt32LittleEndian(prefix[12..]) != range.End - range.Start) return null;
        ulong cie = fde + 4 - displacement;
        if (cie >= fde || !image.TrySpan(cie, 4, out var ciePrefix)) return null;
        uint cieLength = BinaryPrimitives.ReadUInt32LittleEndian(ciePrefix);
        if (cieLength is not (20u or 28u) || fde - cie < cieLength + 4UL ||
            !NativeMetadataReadOnly(image, cie, cieLength + 4UL) ||
            !image.TrySpan(cie, checked((int)cieLength + 4), out var rawCie)) return null;
        byte[] ordinary = [0x14, 0, 0, 0, 0, 0, 0, 0, 1, 0x7A, 0x52, 0, 1, 0x7C, 30, 1,
            0x1B, 0x0C, 31, 0, 0, 0, 0, 0];
        ulong lsda = 0, personality = 0; byte[] table = []; ulong personalityValue = 0;
        if (cieLength == 20)
        {
            if (!rawCie.SequenceEqual(ordinary) || prefix[16] != 0) return null;
        }
        else
        {
            if (rawFde.Length < 25 || BinaryPrimitives.ReadUInt32LittleEndian(rawCie[4..]) != 0 ||
                !rawCie.Slice(8, 11).SequenceEqual(new byte[] { 1, 0x7A, 0x50, 0x4C, 0x52, 0, 1, 0x7C, 30, 11, 0x9C }) ||
                rawCie[27] != 0x1C || rawCie[28] != 0x1B || rawCie[29] != 0x0C || rawCie[30] != 31 || rawCie[31] != 0 ||
                prefix[16] != 8) return null;
            try
            {
                long p = checked((long)cie + 19 + BinaryPrimitives.ReadInt64LittleEndian(rawCie[19..]));
                long l = checked((long)fde + 17 + BinaryPrimitives.ReadInt64LittleEndian(rawFde[17..]));
                if (p <= 0 || l <= 0) return null;
                personality = (ulong)p; lsda = (ulong)l;
            }
            catch (OverflowException) { return null; }
            if (!image.IsMapped(personality, 8) ||
                !image.SlotSymbols.TryGetValue(personality, out string? symbol) || symbol != "__gxx_personality_v0" ||
                !(ApiLsdaBytes(image, lsda, out table) ||
                  CleanupOnlyApiLsdaBytes(image, lsda, range, out table))) return null;
            personalityValue = image.U64(personality);
        }
        byte[] fdeBytes = rawFde.ToArray(), cieBytes = rawCie.ToArray();
        return () => header.Maps(image, range.Start, fde) &&
            NativeMetadataReadOnly(image, fde, (ulong)fdeBytes.Length) && NativeMetadataReadOnly(image, cie, (ulong)cieBytes.Length) &&
            image.TrySpan(fde, fdeBytes.Length, out var currentFde) && currentFde.SequenceEqual(fdeBytes) &&
            image.TrySpan(cie, cieBytes.Length, out var currentCie) && currentCie.SequenceEqual(cieBytes) &&
            (lsda == 0 || image.IsMapped(personality, 8) && image.U64(personality) == personalityValue &&
                image.SlotSymbols.TryGetValue(personality, out string? currentSymbol) && currentSymbol == "__gxx_personality_v0" &&
                NativeMetadataReadOnly(image, lsda, (ulong)table.Length) && image.TrySpan(lsda, table.Length, out var currentTable) &&
                currentTable.SequenceEqual(table));
    }

    private static bool ApiLsdaBytes(ElfImage image, ulong address, out byte[] bytes)
    {
        bytes = [];
        if (!image.TrySpan(address, 8, out var prefix) || prefix[0] != 0xFF || prefix[1] != 0x9C) return false;
        int cursor = 2; uint offset = 0;
        for (int shift = 0; shift <= 28; shift += 7)
        {
            byte part = prefix[cursor++];
            if (shift == 28 && (part & 0xF0) != 0) return false;
            offset |= (uint)(part & 0x7F) << shift;
            if ((part & 0x80) != 0) continue;
            if (shift != 0 && part == 0 || offset < 9 || offset > (uint)(65536 - cursor) || prefix[cursor] != 1) return false;
            int length = checked(cursor + (int)offset);
            if (!NativeMetadataReadOnly(image, address, (ulong)length) || !image.TrySpan(address, length, out var table)) return false;
            bytes = table.ToArray(); return true;
        }
        return false;
    }
}
