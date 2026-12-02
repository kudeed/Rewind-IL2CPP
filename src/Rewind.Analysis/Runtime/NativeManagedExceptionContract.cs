using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// The exception boundary of the generated managed-to-engine bridge. The caller must independently
/// identify the protected managed/engine operations; this is not a contract for arbitrary C++ code
/// that could manufacture an Il2CppExceptionWrapper. Under the registered IL2CPP exception protocol,
/// its payload is non-null. The original catch, rethrow and cleanup instructions remain untouched.
/// </summary>
internal static class NativeManagedExceptionContract
{
    private static readonly ConditionalWeakTable<ProgramAnalysis, Dictionary<ulong, bool>> Caches = new();

    internal static bool OnlyRethrow(ProgramAnalysis program, ulong wrapperAddress)
    {
        Dictionary<ulong, bool> results = Caches.GetValue(program, _ => []);
        lock (results)
        {
            if (results.TryGetValue(wrapperAddress, out bool known)) return known;
            results[wrapperAddress] = false;
            try { return results[wrapperAddress] = Prove(program, wrapperAddress); }
            catch (Exception error) when (error is not OutOfMemoryException and not StackOverflowException)
            {
                results.Remove(wrapperAddress);
                throw new InvalidOperationException($"Managed exception bridge proof failed at 0x{wrapperAddress:X}.", error);
            }
        }
    }

    private static bool Prove(ProgramAnalysis program, ulong address)
    {
        if ((address & 3) != 0 || program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            !ExactRange(image, address, 376) ||
            image.ExceptionTableOf(address) is not { } table ||
            !ExceptionShape(image, table, address, out ulong wrapperType)) return false;
        var tail = new A64Instruction[CatchTail.Length];
        for (int i = 0; i < tail.Length; i++)
        {
            ulong pc = address + 300 + (uint)i * 4;
            uint word = image.U32(pc);
            uint mask = i is 6 or 8 or 13 or 15 or 17 or 18 ? 0xFC000000u : uint.MaxValue;
            if ((word & mask) != (CatchTail[i] & mask)) return false;
            tail[i] = A64Decoder.Decode(word, pc);
        }
        if (!Import(image, tail[6], "__cxa_begin_catch") ||
            !Import(image, tail[8], "__cxa_end_catch") ||
            tail[13].Op != A64Op.Bl || tail[17].Op != A64Op.Bl ||
            tail[13].Target != tail[17].Target ||
            !Rethrow(image, tail[13].Target, wrapperType) ||
            tail[15].Op != A64Op.Bl || !NativeUnwindResume.Proves(image, tail[15].Target) ||
            tail[18].Op != A64Op.Bl ||
            BurstAotBindings.Body(image, tail[18].Target, Terminate) is not { } stop ||
            !Import(image, stop[1], "__cxa_begin_catch") ||
            !Import(image, stop[2], "_ZSt9terminatev") ||
            !RaiseProtocol(image, wrapperType)) return false;
        // Every typed landing pad selects precisely the runtime wrapper. begin_catch returns that
        // object, its first word is the exception, and end_catch preserves x19 by the native ABI.
        // Both non-null arms rethrow it; foreign exceptions resume unwinding; cleanup terminates if
        // rethrow itself throws. The apparent zero return needs a null managed exception payload,
        // which cannot be created by the identified raise protocol. No catch is erased here.
        return true;
    }

    private static bool RaiseProtocol(ElfImage image, ulong type)
    {
        if (!image.Exports.TryGetValue("il2cpp_raise_exception", out ulong entry) ||
            BurstAotBindings.Body(image, entry, RaiseExport) is not { } export ||
            BurstAotBindings.Body(image, export[2].Target, RaiseBody) is not { } raise ||
            !Import(image, raise[4], "__cxa_allocate_exception") ||
            !Import(image, raise[9], "__cxa_throw") ||
            !Address(raise[5], raise[6], out ulong raisedType) || raisedType != type ||
            !EntryRequiresObject(image, raise[2].Target)) return false;
        // The complete raise body saves the ORIGINAL x0 in x19, prepares that exact exception,
        // allocates an eight-byte wrapper, stores x19, and throws the authenticated runtime RTTI.
        // Preparation dereferences that exact object before any branch/call. With valid managed
        // object semantics, null cannot return from preparation and become a catchable null payload.
        return true;
    }

    private static bool EntryRequiresObject(ElfImage image, ulong address)
    {
        if ((address & 3) != 0) return false;
        FunctionRange[] ranges = image.FunctionTable.Where(range => range.Start == address &&
            !range.Chained && range.End > address).ToArray();
        if (ranges.Length != 1 || ranges[0].End - address < (ulong)NonNullPrefix.Length * 4 ||
            image.SectionAt(address) is not { IsExecutable: true } section ||
            ranges[0].End > section.End || !image.TrySpan(address, NonNullPrefix.Length * 4, out _)) return false;
        for (int i = 0; i < NonNullPrefix.Length; i++)
            if (image.U32(address + (uint)i * 4) != NonNullPrefix[i]) return false;
        // This prefix proves only a dominating object dereference, not a summary of the remainder
        // of preparation. No property of its subsequent calls or memory effects is inferred.
        return true;
    }

    private static bool Rethrow(ElfImage image, ulong address, ulong type)
    {
        A64Instruction[]? forwarder = BurstAotBindings.Body(image, address, RethrowForwarder);
        return forwarder != null &&
            BurstAotBindings.Body(image, forwarder[1].Target, RethrowBody) is { } body &&
            Import(image, body[3], "__cxa_allocate_exception") &&
            Import(image, body[8], "__cxa_throw") &&
            Address(body[4], body[5], out ulong rethrownType) && rethrownType == type;
    }

    private static bool Import(ElfImage image, A64Instruction call, string name) =>
        call.Op == A64Op.Bl && image.ImportStubs.TryGetValue(call.Target, out string? actual) && actual == name;

    private static bool Address(A64Instruction page, A64Instruction add, out ulong address)
    {
        address = 0;
        if (page.Op != A64Op.Adrp || page.Rd != 1 || add.Op != A64Op.AddImm ||
            !add.Is64 || add.SetFlags || add.Rd != 1 || add.Rn != 1 || add.Imm < 0 ||
            page.Target > ulong.MaxValue - (ulong)add.Imm) return false;
        address = page.Target + (ulong)add.Imm;
        return true;
    }

    private static bool ExactRange(ElfImage image, ulong address, int bytes)
    {
        FunctionRange[] ranges = image.FunctionTable.Where(range => range.Start == address).ToArray();
        return ranges.Length == 1 && !ranges[0].Chained && ranges[0].End > address &&
            ranges[0].End - address == (ulong)bytes && image.TrySpan(address, bytes, out _) &&
            image.SectionAt(address) is { IsExecutable: true } section && ranges[0].End <= section.End;
    }

    private static bool Constant(ElfImage image, ulong address, int bytes) => bytes > 0 &&
        address <= ulong.MaxValue - (ulong)bytes && image.TrySpan(address, bytes, out _) &&
        (image.IsReadOnlyAfterLoad(address) && image.IsReadOnlyAfterLoad(address + (ulong)bytes - 1) ||
         image.SectionAt(address) is { IsWritable: false } section && address + (ulong)bytes <= section.End);

    private static bool ExceptionShape(ElfImage image, ItaniumExceptionTable table, ulong start, out ulong type)
    {
        type = 0;
        (int From, int To, int Pad, int Action, long Filter, bool All)[] wanted =
        [(0,96,0,0,0,false), (96,128,308,3,1,false), (148,160,304,3,1,false),
         (164,176,300,3,1,false), (188,232,312,3,1,false), (252,284,316,3,1,false),
         (284,332,0,0,0,false), (332,336,356,0,0,false), (336,364,0,0,0,false),
         (364,372,372,5,2,true)];
        if (table.CallSites.Count != wanted.Length) return false;
        for (int i = 0; i < wanted.Length; i++)
        {
            var w = wanted[i];
            Rewind.Binary.CallSite site = table.CallSites[i];
            if (site.Start != start + (uint)w.From || site.End != start + (uint)w.To ||
                site.LandingPad != (w.Pad == 0 ? 0 : start + (uint)w.Pad) || site.Action != w.Action ||
                site.Filter != w.Filter || site.CatchAll != w.All) return false;
        }
        ulong p = table.Lsda;
        if (!Constant(image, p, 3) || image.U8(p++) != 0xFF || image.U8(p++) != 0x9C ||
            !Leb(image, ref p, out ulong delta) || delta > 128 || p > ulong.MaxValue - delta) return false;
        ulong types = p + delta;
        if (!Constant(image, table.Lsda, checked((int)(types - table.Lsda))) ||
            !image.IsMapped(p) || image.U8(p++) != 1 || !Leb(image, ref p, out ulong bytes) ||
            bytes > 128 || p > ulong.MaxValue - bytes ||
            !image.TrySpan(p + bytes, 6, out var actions) ||
            !actions.SequenceEqual(new byte[] { 0, 0, 1, 0x7D, 2, 0 }) ||
            types < 16 || p + bytes + 6 > types - 16 || image.U64(types - 16) != 0) return false;
        for (ulong padding = p + bytes + 6; padding < types - 16; padding++)
            if (image.U8(padding) != 0) return false;
        ulong at = types - 8;
        long relative = image.I64(at);
        if (relative == 0 || at > long.MaxValue ||
            relative > 0 && at > (ulong)(long.MaxValue - relative) ||
            relative < 0 && relative < -(long)at) return false;
        ulong slot = (ulong)((long)at + relative);
        return Constant(image, slot, 8) && image.TryPtr(slot, out type) && Constant(image, type, 16) &&
            image.TryPtr(type + 8, out ulong name) && Constant(image, name, 25) &&
            image.TryCString(name, 64) == "22Il2CppExceptionWrapper";
    }

    private static bool Leb(ElfImage image, ref ulong address, out ulong value)
    {
        value = 0;
        for (int shift = 0; shift < 35; shift += 7)
        {
            if (!image.IsMapped(address)) return false;
            byte part = image.U8(address++);
            value |= (ulong)(part & 127) << shift;
            if (part < 128) return true;
        }
        return false;
    }

    private static readonly uint[] CatchTail =
    [
        0x14000004u,0x14000003u,0x14000002u,0x14000001u,0x7100043Fu,0x54000141u,
        0x94173B08u,0xF9400013u,0x94173B0Au,0xB5000073u,0x2A1F03E0u,0x17FFFFF1u,
        0xAA1303E0u,0x97029F9Eu,0xB5000053u,0x9706E936u,0xAA1303E0u,0x97029F9Au,0x96F07E30u,
    ];
    private static readonly uint[] NonNullPrefix =
    [
        0xD101C3FFu,0xA9017BFDu,0xA9026FFCu,0xA90367FAu,0xA9045FF8u,
        0xA90557F6u,0xA9064FF4u,0xAA0003F4u,0xF8438E88u,
    ];
    private static readonly BurstAotBindings.Pattern RaiseExport =
        new([0xF81F0FFEu,0xAA1F03E1u,0x9400E21Au], [2], [], []);
    private static readonly BurstAotBindings.Pattern RaiseBody =
        new([0xA9BF4FFEu,0xAA0003F3u,0x97FFFF71u,0x52800100u,0x9513A376u,
            0xF0022761u,0x912BA021u,0xAA1F03E2u,0xF9000013u,0x9513A375u], [2,4,9], [5], [6]);
    private static readonly BurstAotBindings.Pattern RethrowForwarder =
        new([0xF81F0FFEu,0x9400F7FEu], [1], [], []);
    private static readonly BurstAotBindings.Pattern RethrowBody =
        new([0xA9BF4FFEu,0xAA0003F3u,0x52800100u,0x9513A36Du,0xF0022761u,
            0x912BA021u,0xAA1F03E2u,0xF9000013u,0x9513A36Cu], [3,8], [4], [5]);
    private static readonly BurstAotBindings.Pattern Terminate =
        new([0xF81F0FFEu,0x9526BCCBu,0x9526BCD2u], [1,2], [], []);
}
