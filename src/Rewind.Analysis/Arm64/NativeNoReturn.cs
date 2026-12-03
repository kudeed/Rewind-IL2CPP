using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

/// <summary>
/// A local control-flow fact, not a managed helper or argument signature. Every normal path in an
/// exact, LSDA-free native body must reach a known terminal call. Ordinary calls may still throw:
/// callers must preserve their original exceptional edges and effects.
/// </summary>
internal static class NativeNoReturn
{
    internal static bool Proves(ILiftContext context, NativeImage image, ulong target)
    {
        static bool Terminal(string name) => name is
            "abort" or "__cxa_throw" or "__cxa_rethrow" or "_ZSt9terminatev" or "_Unwind_Resume";
        bool Known(ulong address) => context.IsNoReturn(address) ||
            image is ElfImage elf && elf.ImportStubs.TryGetValue(address, out string? imported) && Terminal(imported) ||
            image.Exports.Any(export => export.Value == address && Terminal(export.Key));

        if (Known(target)) return true;
        if (image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } native ||
            !native.TryGetLsdaFreeUnwindRange(target, out FunctionRange range) ||
            range.Chained || range.Start != target || range.End <= target || range.End - target > 256 ||
            (target & 3) != 0 || (range.End & 3) != 0 ||
            !native.TrySpan(target, (int)(range.End - target), out _) ||
            native.SectionAt(target) is not { IsExecutable: true } section || range.End > section.End)
            return false;

        var code = new Dictionary<ulong, A64Instruction>();
        for (ulong at = target; at < range.End; at += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(native.U32(at), at);
            // No unsupported control transfer, debugger-resumable trap, or system-state change
            // supplies a terminal fact. The decoded arithmetic, memory and hint operations fall through.
            if (instruction.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Vector or A64Op.Sys or
                A64Op.Svc or A64Op.Msr or A64Op.Brk or A64Op.Udf or A64Op.Hlt)
                return false;
            code.Add(at, instruction);
        }
        var done = new Dictionary<ulong, bool>();
        var active = new HashSet<ulong>();
        bool Walk(ulong at)
        {
            if (done.TryGetValue(at, out bool known)) return known;
            // An unproved loop, an indirect return, or an escape from the complete FDE is no proof.
            if (!code.TryGetValue(at, out A64Instruction instruction) || !active.Add(at)) return false;
            bool terminal;
            try
            {
                terminal = instruction.Op switch
                {
                    A64Op.Ret or A64Op.Br => false,
                    A64Op.B => code.ContainsKey(instruction.Target)
                        ? Walk(instruction.Target) : Known(instruction.Target),
                    A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz =>
                        Walk(instruction.Target) && Walk(instruction.NextAddress),
                    A64Op.Bl => Known(instruction.Target) || Walk(instruction.NextAddress),
                    // An unknown direct or indirect call is permitted to return. Its following path
                    // must itself terminate; neither the call's name nor the end of an FDE implies it.
                    _ => Walk(instruction.NextAddress),
                };
            }
            finally { active.Remove(at); }
            return done[at] = terminal;
        }
        return Walk(target);
    }
}
