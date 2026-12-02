using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private sealed class UnitySymbols
    {
        internal readonly Dictionary<string, ulong> ApiSlots = new(StringComparer.Ordinal);
        internal readonly Dictionary<string, ulong> InternalCalls = new(StringComparer.Ordinal);
    }

    private static readonly ConditionalWeakTable<ElfImage, UnitySymbols> UnitySymbolCaches = new();

    internal static bool UnityBoundApi(ElfImage image, ulong slot, string expectedName) =>
        UnitySymbolCaches.GetValue(image, ReadUnitySymbols).ApiSlots.TryGetValue(expectedName, out ulong actual) &&
        actual == slot;

    private static bool UnityApiThunk(ElfImage image, ulong address, string expectedName, int argumentCount)
    {
        if ((address & 3) != 0 || image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            image.SectionAt(address) is not { IsExecutable: true } section ||
            section.End - address < 16 || argumentCount is < 1 or > 3 || !image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) ||
            range.Chained || range.Start != address || range.End - address != 16 ||
            !image.TrySpan(address, 16, out _)) return false;
        A64Instruction page = A64Decoder.Decode(image.U32(address), address);
        A64Instruction add = A64Decoder.Decode(image.U32(address + 4), address + 4);
        A64Instruction load = A64Decoder.Decode(image.U32(address + 8), address + 8);
        return page.Op == A64Op.Adrp && page.Rd == 8 && add.Op == A64Op.AddImm &&
            add.Is64 && !add.SetFlags && add.Rn == 8 && add.Rd == 8 && add.Imm >= 0 &&
            load.Op == A64Op.Ldr && load.Is64 && !load.Vector && load.Mode == A64Mode.Offset &&
            load.Rn == 8 && load.Rd == argumentCount && load.Imm == 0 &&
            image.U32(address + 12) == (0xD61F0000u | ((uint)argumentCount << 5)) &&
            UnityBoundApi(image, checked(page.Target + (ulong)add.Imm), expectedName);
    }

    private static UnitySymbols ReadUnitySymbols(ElfImage image)
    {
        var result = new UnitySymbols();
        var candidates = new Dictionary<string, HashSet<(ulong Slot, ulong Loader)>>(StringComparer.Ordinal);
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return result;
        // The loader publishes the actual dlsym result into each API slot. An API's name merely
        // occurring in rodata, or a nearby slot in the table, is not an identity proof.
        foreach (ImageSection section in image.Sections.Where(s => s.IsExecutable))
        {
            if (section.Size < 28 || !image.TrySpan(section.Va, checked((int)section.Size), out _)) continue;
            for (ulong at = (section.Va + 3) & ~3UL; at <= section.End - 28; at += 4)
            {
                if (image.U32(at) != 0xF9446260u || image.U32(at + 12) != 0x2A1F03E2u ||
                    (image.U32(at + 4) & 0x9F00001Fu) != 0x90000001u ||
                    (image.U32(at + 8) & 0xFFC003FFu) != 0x91000021u ||
                    (image.U32(at + 16) & 0xFC000000u) != 0x94000000u ||
                    (image.U32(at + 20) & 0x9F00001Fu) != 0x90000008u ||
                    (image.U32(at + 24) & 0xFFC003FFu) != 0xF9000100u) continue;
                A64Instruction namePage = A64Decoder.Decode(image.U32(at + 4), at + 4);
                A64Instruction nameAdd = A64Decoder.Decode(image.U32(at + 8), at + 8);
                A64Instruction call = A64Decoder.Decode(image.U32(at + 16), at + 16);
                A64Instruction slotPage = A64Decoder.Decode(image.U32(at + 20), at + 20);
                A64Instruction slotStore = A64Decoder.Decode(image.U32(at + 24), at + 24);
                if (nameAdd.Imm < 0 || slotStore.Imm < 0) continue;
                ulong nameAddress = checked(namePage.Target + (ulong)nameAdd.Imm);
                string? name = ReadOnlyCString(image, nameAddress, 128);
                if (name == null || !name.StartsWith("il2cpp_", StringComparison.Ordinal)) continue;
                ulong slot = checked(slotPage.Target + (ulong)slotStore.Imm);
                if (!image.IsMapped(slot, 8) || image.SectionAt(slot) is not { IsWritable: true, IsExecutable: false } slotSection ||
                    slotSection.End - slot < 8) continue;
                if (!candidates.TryGetValue(name, out var matches)) candidates[name] = matches = [];
                matches.Add((slot, call.Target));
            }
        }
        var loaders = new Dictionary<ulong, bool>();
        foreach (var (name, matches) in candidates)
        {
            if (matches.Count != 1) continue;
            var candidate = matches.Single();
            if (!loaders.TryGetValue(candidate.Loader, out bool valid))
                loaders[candidate.Loader] = valid = UnityLoadsSymbol(image, candidate.Loader);
            if (valid && !candidates.Any(pair => pair.Key != name && pair.Value.Any(v => v.Slot == candidate.Slot)))
                result.ApiSlots[name] = candidate.Slot;
        }
        return result;
    }

    private static bool UnityLoadsSymbol(ElfImage image, ulong address)
    {
        A64Instruction[]? loader = Body(image, address, UnitySymbolLoader);
        if (loader == null || Body(image, loader[15].Target, UnitySymbolHandle) == null ||
            Body(image, loader[41].Target, UnitySymbolLookup) is not { } lookup) return false;
        // In this exact body the loader passes flag=1 and an initially clear error record; the
        // first helper returns the same library handle, the second calls dlsym(handle,name).
        return Imported(image, lookup[30].Target, "dlerror") &&
            Imported(image, lookup[33].Target, "dlsym") &&
            lookup[35].Target == lookup[30].Target;
    }

    private static ulong? UnityInternalCall(ElfImage image, string name)
    {
        UnitySymbols symbols = UnitySymbolCaches.GetValue(image, ReadUnitySymbols);
        lock (symbols.InternalCalls)
        {
            if (symbols.InternalCalls.TryGetValue(name, out ulong cached)) return cached == 0 ? null : cached;
            var found = new HashSet<ulong>();
            foreach (ImageSection section in image.Sections.Where(s => s.IsExecutable))
            {
                if (section.Size < 20 || !image.TrySpan(section.Va, checked((int)section.Size), out _)) continue;
                for (ulong at = (section.Va + 3) & ~3UL; at <= section.End - 20; at += 4)
                {
                    if ((image.U32(at) & 0x9F00001Fu) != 0x90000000u ||
                        (image.U32(at + 4) & 0xFFC003FFu) != 0x91000000u ||
                        image.U32(at + 8) != 0xD503201Fu ||
                        (image.U32(at + 12) & 0x9F00001Fu) != 0x10000001u ||
                        (image.U32(at + 16) & 0xFC000000u) != 0x14000000u) continue;
                    A64Instruction page = A64Decoder.Decode(image.U32(at), at);
                    A64Instruction add = A64Decoder.Decode(image.U32(at + 4), at + 4);
                    A64Instruction entry = A64Decoder.Decode(image.U32(at + 12), at + 12);
                    A64Instruction tail = A64Decoder.Decode(image.U32(at + 16), at + 16);
                    if (PageOffset(page, add) is not { } text || ReadOnlyCString(image, text, 256) != name ||
                        !image.IsCodeAddress(entry.Target) || Body(image, tail.Target, UnityRegisterIcall) is not { } register ||
                        ReadOnlyPointer(image, register[20], register[23]) is not { } slot ||
                        !UnityBoundApi(image, slot, "il2cpp_add_internal_call")) continue;
                    found.Add(entry.Target);
                }
            }
            if (found.Count != 1)
            {
                symbols.InternalCalls[name] = 0;
                return null;
            }
            ulong result = found.Single();
            symbols.InternalCalls[name] = result;
            return result;
        }
    }

    private static bool Imported(ElfImage image, ulong address, string symbol) =>
        image.ImportStubs.TryGetValue(address, out string? actual) && actual == symbol;

    private static string? ReadOnlyCString(ElfImage image, ulong address, int limit)
    {
        if (limit <= 0 || image.SectionAt(address) is not { IsExecutable: false } section ||
            section.IsWritable && !image.IsReadOnlyAfterLoad(address)) return null;
        int maximum = checked((int)Math.Min((ulong)limit, section.End - address));
        string? value = image.TryCString(address, maximum);
        return value == null || value.Any(c => c is < ' ' or > '~') ||
            section.IsWritable && !image.IsReadOnlyAfterLoad(address + (ulong)value.Length) ? null : value;
    }

    private static ulong? PageOffset(A64Instruction page, A64Instruction use)
    {
        if (page.Op != A64Op.Adrp || use.Rn != page.Rd || use.Imm < 0) return null;
        if (use.Op == A64Op.AddImm && use.Is64 && !use.SetFlags ||
            use.Op is A64Op.Ldr or A64Op.Str && !use.Vector && use.Mode == A64Mode.Offset)
            return checked(page.Target + (ulong)use.Imm);
        return null;
    }

    private static ulong? ReadOnlyPointer(ElfImage image, A64Instruction page, A64Instruction load)
    {
        if (load.Op != A64Op.Ldr || !load.Is64 || PageOffset(page, load) is not { } slot ||
            !image.TrySpan(slot, 8, out _) || !image.IsReadOnlyAfterLoad(slot) ||
            !image.IsReadOnlyAfterLoad(slot + 7)) return null;
        return image.U64(slot);
    }
}
