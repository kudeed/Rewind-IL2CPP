using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

public sealed partial class DefaultsTable
{
    private readonly record struct DefaultFact(ulong Address, TypeDef? Type = null, bool CorlibImage = false);

    // A class lookup result can be parked in a preserved register across another call, or stored
    // together with a second result. Neither changes which class the pointer denotes.
    private static void LocateArm64FromName(Il2CppModel model, DefaultsTable table)
    {
        NativeImage image = model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 || image is not ElfImage elf || !image.Exports.TryGetValue("il2cpp_class_from_name", out ulong api))
            return;
        HashSet<ulong> lookups = ClassLookupTargets(image, api);
        TypeDef[] objects = model.Types.Where(t => t.Namespace == "System" && t.Name == "Object" && !t.IsNested).ToArray();
        if (lookups.Count == 0 || objects.Length != 1 ||
            !image.Exports.TryGetValue("il2cpp_get_corlib", out ulong getCorlib)) return;
        HashSet<ulong> corlibGetters = ClassLookupTargets(image, getCorlib);
        HashSet<ulong> corlibSlots = FindCorlibSlots(image, corlibGetters);
        var types = model.Types.Where(t => !t.IsNested && ReferenceEquals(t.Assembly, objects[0].Assembly))
            .GroupBy(t => (t.Namespace, t.Name))
            .ToDictionary(g => g.Key, g => g.Count() == 1 ? g.First() : null);
        var candidates = new HashSet<ulong>();
        foreach (FunctionRange range in image.FunctionTable)
        {
            if (range.Chained || range.End <= range.Start || range.End - range.Start > 131072 ||
                (range.Start & 3) != 0 || !image.TrySpan(range.Start, (int)(range.End - range.Start), out ReadOnlySpan<byte> bytes))
                continue;
            for (int offset = 0; offset + 4 <= bytes.Length; offset += 4)
            {
                uint word = BitConverter.ToUInt32(bytes[offset..]);
                if ((word & 0xFC000000u) != 0x94000000u) continue;
                long displacement = (long)((int)(word << 6) >> 4);
                ulong target = unchecked((ulong)((long)range.Start + offset + displacement));
                if (lookups.Contains(target)) { candidates.Add(range.Start); break; }
            }
        }
        if (candidates.Count == 0) return;
        var context = new ModelCodeContext(model);
        var discovered = new Dictionary<ulong, TypeDef>(table.Slots);
        var conflicts = new HashSet<ulong>();
        foreach (ulong start in candidates)
        {
            // Landing-pad entries have unknown incoming registers. They participate in joins, so
            // normal-path facts cannot accidentally survive an exceptional predecessor.
            var exceptions = elf.ExceptionTableOf(start);
            if (exceptions == null && !elf.TryGetLsdaFreeUnwindRange(start, out _)) continue;
            ulong[] pads = exceptions?.CallSites.Where(c => c.LandingPad != 0).Select(c => c.LandingPad).Distinct().ToArray() ?? [];
            A64Cfg cfg = A64Cfg.Build(context, start, pads);
            if (cfg.Problems.Count != 0 || cfg.Blocks.Any(b => b.Start < cfg.Start || b.EndAddress > cfg.Limit) || cfg.Blocks.Count is < 1 or > 512 ||
                cfg.Blocks.Sum(b => b.Instructions.Count) > 32768 ||
                cfg.Blocks.Any(b => b.Instructions.Any(i => i.Op is A64Op.Invalid or A64Op.Unknown))) continue;
            var blocks = cfg.Blocks.ToDictionary(b => b.Start);
            if (!blocks.ContainsKey(start) || pads.Any(p => !blocks.ContainsKey(p)) ||
                cfg.Blocks.Any(b => b.Successors.Any(s => !blocks.ContainsKey(s)))) continue;
            var roots = pads.Append(start).ToHashSet();
            var incoming = new Dictionary<ulong, DefaultFact?[]>();
            var pending = new Queue<ulong>();
            var queued = new HashSet<ulong>();
            foreach (ulong root in roots) { incoming[root] = new DefaultFact?[31]; pending.Enqueue(root); queued.Add(root); }
            int remaining = cfg.Blocks.Count * 64;
            while (pending.Count != 0 && remaining-- > 0)
            {
                ulong here = pending.Dequeue(); queued.Remove(here);
                DefaultFact?[] state = incoming[here].ToArray();
                foreach (A64Instruction instruction in blocks[here].Instructions)
                    TransferDefaultFacts(image, instruction, state, lookups, corlibGetters, corlibSlots, types, null);
                foreach (ulong next in blocks[here].Successors)
                {
                    bool changed = false;
                    if (!incoming.TryGetValue(next, out DefaultFact?[]? previous))
                    {
                        incoming[next] = state.ToArray();
                        changed = true;
                    }
                    else
                    {
                        for (int r = 0; r < previous.Length; r++)
                            if (previous[r] != state[r] && previous[r] != null)
                            { previous[r] = null; changed = true; }
                    }
                    if (changed && queued.Add(next)) pending.Enqueue(next);
                }
            }
            if (pending.Count != 0) continue;
            // Publish only facts from the settled dataflow, never a transient optimistic path.
            foreach (var (at, input) in incoming)
            {
                DefaultFact?[] state = input.ToArray();
                foreach (A64Instruction instruction in blocks[at].Instructions)
                    TransferDefaultFacts(image, instruction, state, lookups, corlibGetters, corlibSlots, types, (slot, type) =>
                    {
                        if (discovered.TryGetValue(slot, out TypeDef? prior) && !ReferenceEquals(prior, type))
                            conflicts.Add(slot);
                        else discovered[slot] = type;
                    });
            }
        }
        if (conflicts.Count != 0)
            throw new InvalidDataException("Conflicting runtime default type identities at " +
                string.Join(", ", conflicts.Order().Select(slot => $"0x{slot:X}")));
        foreach (var (slot, type) in discovered) table.Slots[slot] = type;
    }

    private static void TransferDefaultFacts(NativeImage image, A64Instruction ins, DefaultFact?[] state,
        HashSet<ulong> lookups, HashSet<ulong> corlibGetters, HashSet<ulong> corlibSlots,
        Dictionary<(string Namespace, string Name), TypeDef?> types,
        Action<ulong, TypeDef>? store)
    {
        DefaultFact? At(byte r) => r < state.Length ? state[r] : null;
        ulong? Address(byte r) => At(r) is { Type: null, CorlibImage: false } value ? value.Address : null;
        void Stored(byte r, long displacement)
        {
            if (store == null || At(r) is not { Type: { } type } || Address(ins.Rn) is not ulong basis ||
                !DefaultAddress(basis, displacement, out ulong slot) || (slot & 7) != 0 ||
                image.SectionAt(slot) is not { IsWritable: true, IsExecutable: false } section ||
                section.End - slot < 8 || !image.IsMapped(slot, 8)) return;
            store(slot, type);
        }
        DefaultFact? loaded = null, second = null;
        bool defines = false, pair = false;
        switch (ins.Op)
        {
            case A64Op.Adr or A64Op.Adrp:
                loaded = new DefaultFact(ins.Target); defines = true; break;
            case A64Op.Orr when ins.Is64 && !ins.SetFlags && ins.Rn == A64Instruction.Zr &&
                ins.Shift == A64Shift.Lsl && ins.Amount == 0:
                loaded = At(ins.Rm); defines = true; break;
            case A64Op.AddImm when ins.Is64 && !ins.SetFlags:
                if (Address(ins.Rn) is ulong basis && DefaultAddress(basis, ins.Imm, out ulong address))
                    loaded = new DefaultFact(address);
                else if (ins.Imm == 0) loaded = At(ins.Rn);
                defines = true; break;
            case A64Op.Csel when ins.Is64:
                loaded = At(ins.Rn) == At(ins.Rm) ? At(ins.Rn) : null; defines = true; break;
            case A64Op.MovZ when ins.Is64:
                loaded = new DefaultFact((ulong)ins.Imm << ins.Amount); defines = true; break;
            case A64Op.Ldr or A64Op.Ldp when !ins.Vector && !ins.Signed && ins.Size == 8 && ins.Mode == A64Mode.Offset:
                if (Address(ins.Rn) is ulong from && DefaultAddress(from, ins.Imm, out ulong at))
                {
                    loaded = corlibSlots.Contains(at) ? new DefaultFact(0, CorlibImage: true) : ReadDefaultPointer(image, at);
                    if (ins.Op == A64Op.Ldp && at <= ulong.MaxValue - 8)
                        second = corlibSlots.Contains(at + 8) ? new DefaultFact(0, CorlibImage: true) : ReadDefaultPointer(image, at + 8);
                }
                defines = true; pair = ins.Op == A64Op.Ldp; break;
            case A64Op.LdrLit when !ins.Vector && !ins.Signed && ins.Size == 8:
                loaded = ReadDefaultPointer(image, ins.Target); defines = true; break;
            case A64Op.Str when !ins.Vector && ins.Size == 8 && ins.Mode == A64Mode.Offset:
                Stored(ins.Rd, ins.Imm); break;
            case A64Op.Stp when !ins.Vector && ins.Size == 8 && ins.Mode == A64Mode.Offset:
                Stored(ins.Rd, ins.Imm); Stored(ins.Ra, ins.Imm + 8); break;
            case A64Op.Bl or A64Op.Blr:
            {
                TypeDef? result = null;
                if (ins.Op == A64Op.Bl && lookups.Contains(ins.Target) && At(0) is { CorlibImage: true } &&
                    Address(1) is ulong namespaceAt &&
                    Address(2) is ulong nameAt && ReadDefaultIdentifier(image, namespaceAt, allowEmpty: true) is { } ns &&
                    ReadDefaultIdentifier(image, nameAt, allowEmpty: false) is { } name)
                    result = types.GetValueOrDefault((ns, name));
                // AAPCS64: all volatile GP values and LR die; x19..x29 keep their proved facts.
                for (int r = 0; r <= 18; r++) state[r] = null;
                state[30] = null;
                if (result != null) state[0] = new DefaultFact(0, result);
                else if (ins.Op == A64Op.Bl && corlibGetters.Contains(ins.Target)) state[0] = new DefaultFact(0, CorlibImage: true);
                return;
            }
        }
        for (byte r = 0; r < state.Length; r++)
            if (A64Cfg.Writes(ins, r)) state[r] = null;
        if (defines && ins.Rd < state.Length) state[ins.Rd] = loaded;
        if (pair && ins.Ra < state.Length) state[ins.Ra] = second;
    }

    private static DefaultFact? ReadDefaultPointer(NativeImage image, ulong address) =>
        image.IsMapped(address, 8) && image.IsReadOnlyAfterLoad(address)
            ? new DefaultFact(image.U64(address)) : null;

    private static bool DefaultAddress(ulong basis, long displacement, out ulong address)
    {
        address = 0;
        if (displacement >= 0)
        {
            if (basis > ulong.MaxValue - (ulong)displacement) return false;
            address = basis + (ulong)displacement;
        }
        else
        {
            if (displacement == long.MinValue || basis < (ulong)-displacement) return false;
            address = basis - (ulong)-displacement;
        }
        return true;
    }

    private static string? ReadDefaultIdentifier(NativeImage image, ulong at, bool allowEmpty)
    {
        if (image.SectionAt(at) is not { IsWritable: false, IsExecutable: false } section) return null;
        string? text = image.TryCString(at, (int)Math.Min(96UL, section.End - at));
        if (text == null || text.Length > 80 || !allowEmpty && text.Length == 0 ||
            text.Any(c => !(char.IsAsciiLetterOrDigit(c) || c is '.' or '_' or '`'))) return null;
        return text;
    }

    // The exported corlib getter proves the image identity. A matching namespace/name alone
    // would be insufficient: Class::FromName on another image may return null or another class.
    private static HashSet<ulong> FindCorlibSlots(NativeImage image, HashSet<ulong> getters)
    {
        var slots = new HashSet<ulong>();
        foreach (ulong start in getters)
        {
            var state = new DefaultFact?[18];
            for (int count = 0; count < 8; count++)
            {
                ulong at = start + (ulong)count * 4;
                if (!image.TrySpan(at, 4, out _)) break;
                A64Instruction ins = A64Decoder.Decode(image.U32(at), at);
                if (ins.Op == A64Op.Ret)
                {
                    if (ins.Rn == 30 && state[0] is { CorlibImage: true } held) slots.Add(held.Address);
                    break;
                }
                if (ins.Rd >= state.Length) break;
                DefaultFact? value = null;
                if (ins.Op is A64Op.Adr or A64Op.Adrp) value = new DefaultFact(ins.Target);
                else if (ins.Op == A64Op.Orr && ins.Is64 && !ins.SetFlags && ins.Rn == A64Instruction.Zr &&
                    ins.Shift == A64Shift.Lsl && ins.Amount == 0 && ins.Rm < state.Length)
                    value = state[ins.Rm];
                else if (ins.Op == A64Op.AddImm && ins.Is64 && !ins.SetFlags && ins.Rn < state.Length &&
                    state[ins.Rn] is { CorlibImage: false } basis && DefaultAddress(basis.Address, ins.Imm, out ulong address))
                    value = new DefaultFact(address);
                else if (ins.Op == A64Op.Ldr && !ins.Vector && !ins.Signed && ins.Size == 8 && ins.Mode == A64Mode.Offset &&
                    ins.Rn < state.Length && state[ins.Rn] is { CorlibImage: false } from &&
                    DefaultAddress(from.Address, ins.Imm, out ulong slot) && image.IsMapped(slot, 8))
                {
                    if (image.IsReadOnlyAfterLoad(slot)) value = new DefaultFact(image.U64(slot));
                    else if ((slot & 7) == 0 && image.SectionAt(slot) is { IsWritable: true, IsExecutable: false } section &&
                        section.End - slot >= 8) value = new DefaultFact(slot, CorlibImage: true);
                }
                else break;
                if (value == null) break;
                state[ins.Rd] = value;
            }
        }
        return slots;
    }

    private static HashSet<ulong> ClassLookupTargets(NativeImage image, ulong exported)
    {
        var targets = new HashSet<ulong>();
        ulong at = exported;
        for (int hop = 0; hop < 4; hop++)
        {
            if ((at & 3) != 0 || image.SectionAt(at) is not { IsExecutable: true } ||
                !image.TrySpan(at, 4, out ReadOnlySpan<byte> first) || !targets.Add(at)) break;
            uint word = BitConverter.ToUInt32(first);
            if ((word & 0xFC000000u) == 0x14000000u)
            {
                at = unchecked((ulong)((long)at + ((int)(word << 6) >> 4)));
                continue;
            }
            // An exported C API can retain a frame, but it must forward all three inputs and
            // return X0 unchanged. No argument setup, extra call, barrier or other effect is admitted.
            if (image.TrySpan(at, 16, out ReadOnlySpan<byte> simple) && word == 0xF81F0FFEu &&
                (BitConverter.ToUInt32(simple[4..]) & 0xFC000000u) == 0x94000000u &&
                BitConverter.ToUInt32(simple[8..]) == 0xF84107FEu && BitConverter.ToUInt32(simple[12..]) == 0xD65F03C0u)
            {
                uint branch = BitConverter.ToUInt32(simple[4..]);
                at = unchecked((ulong)((long)at + 4 + ((int)(branch << 6) >> 4)));
                continue;
            }
            break;
        }
        return targets;
    }
}
