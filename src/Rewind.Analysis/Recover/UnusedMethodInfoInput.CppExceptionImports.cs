using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    private static class NativeCppExceptionImports
    {
        // Itanium C++ EH ABI 2.4.2: void *__cxa_allocate_exception(size_t).
        // Bind the original ELF API identities, not a name from a mutable cache.
        // Defined GLOBAL FUNC symbols called through their own PLT are deliberate:
        // this is how the original Android image calls both C++ runtime APIs.
        internal static Func<bool>? Capture(ProgramAnalysis program, NativeUnwindHeader header,
            ulong allocate, ulong throwing) => CaptureApis(program, header,
                [new(allocate, "__cxa_allocate_exception", false), new(throwing, "__cxa_throw", false)]);

        internal static Func<bool>? CaptureTermination(ProgramAnalysis program, NativeUnwindHeader header,
            ulong beginCatch, ulong terminate) => CaptureApis(program, header,
                [new(beginCatch, "__cxa_begin_catch", false), new(terminate, "_ZSt9terminatev", false)]);

        internal static Func<bool>? CaptureThreadSelf(ProgramAnalysis program, NativeUnwindHeader header,
            ulong pthreadSelf) => CaptureApis(program, header, [new(pthreadSelf, "pthread_self", true)]);

        private sealed record Api(ulong Address, string Name, bool External);

        // Every allowed ABI contract is listed above. External pthread_self(void)
        // is bound to the original undefined GLOBAL FUNC/JUMP_SLOT symbol, while
        // the four defined C++ APIs also retain their complete native body/unwind.
        private static Func<bool>? CaptureApis(ProgramAnalysis program, NativeUnwindHeader header, Api[] apis)
        {
            if (program.Model.Image is not ElfImage image) return null;
            ImageSection? One(string name) => image.Sections.Where(s => s.Name == name).Take(2).ToArray()
                is [var section] ? section : null;
            var symbols = One(".dynsym"); var strings = One(".dynstr");
            var relocs = One(".rela.plt"); var dynamic = One(".dynamic"); var plt = One(".plt");
            if (symbols == null || strings == null || relocs == null || dynamic == null || plt == null ||
                symbols.Size is < 48 or > 1_572_864 || symbols.Size % 24 != 0 ||
                strings.Size is 0 or > 2_097_152 || relocs.Size is < 24 or > 2_097_144 || relocs.Size % 24 != 0 ||
                dynamic.Size is < 16 or > 65536 || dynamic.Size % 16 != 0 ||
                !NativeMetadataReadOnly(image, symbols.Va, symbols.Size) ||
                !NativeMetadataReadOnly(image, strings.Va, strings.Size) ||
                !NativeMetadataReadOnly(image, relocs.Va, relocs.Size) ||
                !ReadableDynamic(image, dynamic) || !RuntimeCodeReadOnly(image, new(plt.Va, plt.End, 0)) ||
                !image.TrySpan(symbols.Va, (int)symbols.Size, out var table) ||
                !image.TrySpan(strings.Va, (int)strings.Size, out var names) ||
                !image.TrySpan(relocs.Va, (int)relocs.Size, out var relocations) ||
                !image.TrySpan(dynamic.Va, (int)dynamic.Size, out var dynamicBytes)) return null;
            var tags = new Dictionary<ulong, ulong>(); bool terminated = false;
            for (int at = 0; at < dynamicBytes.Length; at += 16)
            {
                ulong tag = BinaryPrimitives.ReadUInt64LittleEndian(dynamicBytes[at..]);
                if (tag == 0) { terminated = true; break; }
                if (tag is 2 or 5 or 6 or 7 or 8 or 9 or 10 or 11 or 20 or 23 &&
                    !tags.TryAdd(tag, BinaryPrimitives.ReadUInt64LittleEndian(dynamicBytes[(at + 8)..]))) return null;
            }
            if (!terminated || !tags.TryGetValue(6, out ulong sym) || sym != symbols.Va ||
                !tags.TryGetValue(5, out ulong str) || str != strings.Va ||
                !tags.TryGetValue(10, out ulong strsz) || strsz != strings.Size ||
                !tags.TryGetValue(11, out ulong syment) || syment != 24 ||
                !tags.TryGetValue(23, out ulong jmprel) || jmprel != relocs.Va ||
                !tags.TryGetValue(2, out ulong pltsz) || pltsz != relocs.Size ||
                !tags.TryGetValue(20, out ulong pltrel) || pltrel != 7) return null;
            // Ordinary relocation metadata may not redirect either bound PLT slot.
            // Its raw epoch is retained too; no stale cached SlotSymbols may hide a
            // later change to a relocation table.
            byte[] otherHash = []; ImageSection? other = null;
            if (tags.ContainsKey(7) || tags.ContainsKey(8) || tags.ContainsKey(9))
            {
                other = One(".rela.dyn");
                if (other == null || !tags.TryGetValue(7, out ulong rela) || rela != other.Va ||
                    !tags.TryGetValue(8, out ulong relasz) || relasz != other.Size ||
                    !tags.TryGetValue(9, out ulong relaent) || relaent != 24 ||
                    other.Size is 0 or > 33_554_424 || other.Size % 24 != 0 ||
                    !NativeMetadataReadOnly(image, other.Va, other.Size) ||
                    !image.TrySpan(other.Va, (int)other.Size, out var otherBytes)) return null;
                otherHash = SHA256.HashData(otherBytes);
            }
            var checks = new List<Func<bool>>();
            var slots = new HashSet<ulong>();
            bool Bind(Api api)
            {
                ulong at = api.Address; string name = api.Name;
                if (at < plt.Va + 32 || at > plt.End - 16 || (at - plt.Va) % 16 != 0 ||
                    !image.TrySpan(at, 16, out var stub) ||
                    !image.ImportStubs.TryGetValue(at, out string? imported) || imported != name) return false;
                uint adrp = BinaryPrimitives.ReadUInt32LittleEndian(stub);
                uint ldr = BinaryPrimitives.ReadUInt32LittleEndian(stub[4..]);
                uint add = BinaryPrimitives.ReadUInt32LittleEndian(stub[8..]);
                if ((adrp & 0x9F00001F) != 0x90000010 || (ldr & 0xFFC003FF) != 0xF9400211 ||
                    (add & 0xFFC003FF) != 0x91000210 ||
                    BinaryPrimitives.ReadUInt32LittleEndian(stub[12..]) != 0xD61F0220) return false;
                long imm = (long)(((adrp >> 5) & 0x7FFFF) << 2 | (adrp >> 29) & 3);
                if ((imm & (1 << 20)) != 0) imm -= 1 << 21;
                long page;
                try { page = checked((long)(at & ~0xFFFUL) + (imm << 12)); }
                catch (OverflowException) { return false; }
                ulong offset = ((ldr >> 10) & 0xFFFUL) * 8;
                if (page <= 0 || offset != ((add >> 10) & 0xFFFUL) ||
                    (ulong)page > ulong.MaxValue - offset) return false;
                ulong slot = (ulong)page + offset;
                if (!slots.Add(slot) || !image.IsMapped(slot, 8) ||
                    !image.SlotSymbols.TryGetValue(slot, out string? slotName) || slotName != name ||
                    (api.External
                        ? !image.ImportSlots.TryGetValue(slot, out string? initialImport) || initialImport != name
                        : image.ImportSlots.ContainsKey(slot))) return false;
                // Do not capture ReadOnlySpan in this local function: bounded
                // original tables are read here and hashed once outside it.
                if (!image.TrySpan(relocs.Va, (int)relocs.Size, out var rs) ||
                    !image.TrySpan(symbols.Va, (int)symbols.Size, out var ss) ||
                    !image.TrySpan(strings.Va, (int)strings.Size, out var ns)) return false;
                ulong symbolIndex = 0; int count = 0;
                for (int n = 0; n < rs.Length; n += 24)
                {
                    if (BinaryPrimitives.ReadUInt64LittleEndian(rs[n..]) != slot) continue;
                    ulong info = BinaryPrimitives.ReadUInt64LittleEndian(rs[(n + 8)..]);
                    if (++count != 1 || (uint)info != 1026 ||
                        BinaryPrimitives.ReadInt64LittleEndian(rs[(n + 16)..]) != 0) return false;
                    symbolIndex = info >> 32;
                }
                if (count != 1 || symbolIndex == 0 || symbolIndex >= (ulong)(ss.Length / 24)) return false;
                byte[] needle = Encoding.ASCII.GetBytes(name + "\0"); int matches = 0;
                ulong entry = 0, size = 0;
                for (int n = 0; n < ss.Length; n += 24)
                {
                    var row = ss.Slice(n, 24); uint nameAt = BinaryPrimitives.ReadUInt32LittleEndian(row);
                    if (nameAt >= (uint)ns.Length) return false;
                    if (needle.Length > ns.Length - (int)nameAt || !ns.Slice((int)nameAt, needle.Length).SequenceEqual(needle)) continue;
                    ushort section = BinaryPrimitives.ReadUInt16LittleEndian(row[6..]);
                    if (++matches != 1 || (ulong)(n / 24) != symbolIndex || row[4] != 0x12 || row[5] != 0 ||
                        (api.External ? section != 0 : section is 0 or >= 0xFF00)) return false;
                    entry = BinaryPrimitives.ReadUInt64LittleEndian(row[8..]);
                    size = BinaryPrimitives.ReadUInt64LittleEndian(row[16..]);
                }
                if (api.External)
                {
                    if (matches != 1 || entry != 0 || size != 0 || image.Exports.ContainsKey(name)) return false;
                    ulong slotValue = image.U64(slot); byte[] externalStub = stub.ToArray();
                    checks.Add(() => image.ImportStubs.TryGetValue(at, out string? current) && current == name &&
                        image.SlotSymbols.TryGetValue(slot, out string? symbolName) && symbolName == name &&
                        image.ImportSlots.TryGetValue(slot, out string? externalName) && externalName == name &&
                        !image.Exports.ContainsKey(name) && image.U64(slot) == slotValue &&
                        image.TrySpan(at, 16, out var now) && now.SequenceEqual(externalStub));
                    return true;
                }
                if (matches != 1 || size is 0 or > 65536 ||
                    !image.Exports.TryGetValue(name, out ulong exported) || exported != entry ||
                    image.U64(slot) != entry || program.Context.IsManaged(entry) ||
                    program.RangeOf(entry) is not { } range || range.Start != entry || range.End - entry != size ||
                    CaptureCode(program, entry) is not { } body || !RuntimeCodeReadOnly(image, range) ||
                    CaptureApiUnwind(image, range, header) is not { } unwind) return false;
                byte[] stubBytes = stub.ToArray();
                checks.Add(() => image.ImportStubs.TryGetValue(at, out string? current) && current == name &&
                    image.SlotSymbols.TryGetValue(slot, out string? symbolName) && symbolName == name &&
                    !image.ImportSlots.ContainsKey(slot) && image.Exports.TryGetValue(name, out ulong value) && value == entry &&
                    image.U64(slot) == entry && !program.Context.IsManaged(entry) && body() && unwind() &&
                    RuntimeCodeReadOnly(image, range) && image.TrySpan(at, 16, out var now) && now.SequenceEqual(stubBytes));
                return true;
            }
            if (apis.Length is < 1 or > 2 || apis.Any(api => !Bind(api))) return null;
            if (other != null)
            {
                if (!image.TrySpan(other.Va, (int)other.Size, out var otherBytes)) return null;
                for (int n = 0; n < otherBytes.Length; n += 24)
                    if (slots.Contains(BinaryPrimitives.ReadUInt64LittleEndian(otherBytes[n..]))) return null;
            }
            byte[] symbolHash = SHA256.HashData(table), stringHash = SHA256.HashData(names),
                relocHash = SHA256.HashData(relocations), dynamicSnapshot = dynamicBytes.ToArray();
            ImageSection[] sections = image.Sections.ToArray();
            bool Raw(ImageSection section, byte[] hash) =>
                NativeMetadataReadOnly(image, section.Va, section.Size) &&
                image.TrySpan(section.Va, (int)section.Size, out var bytes) &&
                SHA256.HashData(bytes).AsSpan().SequenceEqual(hash);
            return () => ReferenceEquals(program.Model.Image, image) && image.Sections.Count == sections.Length &&
                image.Sections.Zip(sections).All(p => ReferenceEquals(p.First, p.Second)) &&
                Raw(symbols, symbolHash) && Raw(strings, stringHash) && Raw(relocs, relocHash) &&
                (other == null || Raw(other, otherHash)) && ReadableDynamic(image, dynamic) &&
                image.TrySpan(dynamic.Va, dynamicSnapshot.Length, out var current) && current.SequenceEqual(dynamicSnapshot) &&
                RuntimeCodeReadOnly(image, new(plt.Va, plt.End, 0)) && checks.All(check => check());
        }

        private static bool ReadableDynamic(NativeImage image, ImageSection dynamic)
        {
            if (dynamic.Va > ulong.MaxValue - dynamic.Size) return false;
            bool covered = false;
            foreach (ImageSection section in image.Sections)
            {
                if (section.Size == 0 || section.Va >= dynamic.End || section.End <= dynamic.Va) continue;
                if ((section.Flags & SectionFlags.Read) == 0 ||
                    (section.Flags & (SectionFlags.Execute | SectionFlags.ZeroFill)) != 0) return false;
                covered |= section.Va <= dynamic.Va && section.End >= dynamic.End;
            }
            return covered;
        }
    }
}
