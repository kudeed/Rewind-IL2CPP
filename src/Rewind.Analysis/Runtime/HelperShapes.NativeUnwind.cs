using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

public static partial class HelperShapes
{
    private static int AddArm64NativeUnwind(Il2CppModel model, ModelCodeContext context, RuntimeHelpers helpers)
    {
        if (model.Image is not ElfImage elf) return 0;
        var imports = elf.ImportStubs.ToDictionary(p => p.Key, p => p.Value);
        var aborts = imports.Where(p => p.Value == "abort").Select(p => p.Key).ToHashSet();
        if (aborts.Count == 0) return 0;
        int added = 0;
        foreach (FunctionRange range in elf.FunctionTable)
        {
            if (range.Chained || range.End <= range.Start || range.End - range.Start is < 32 or > 512 ||
                context.IsManaged(range.Start) || helpers.At(range.Start) != null || !elf.IsMapped(range.End - 4, 4)) continue;
            A64Instruction last = A64Decoder.Decode(elf.U32(range.End - 4), range.End - 4);
            if (last.Op != A64Op.Bl || !aborts.Contains(last.Target)) continue;
            var constants = new ulong?[31];
            int stage = 0;
            bool invalid = false;
            for (ulong at = range.Start; at < range.End; at += 4)
            {
                A64Instruction i = A64Decoder.Decode(elf.U32(at), at);
                ulong? value = i.Op switch
                {
                    A64Op.Adr or A64Op.Adrp => i.Target,
                    A64Op.AddImm when i.Is64 && i.Rn < 31 && constants[i.Rn] is { } basis => unchecked(basis + (ulong)i.Imm),
                    _ => null,
                };
                // A call consumes its arguments before AAPCS64 clobbers them. Inspect
                // the diagnostic call below while x1/x2/x3 still describe its inputs;
                // the existing post-call loop then kills all caller-saved constants.
                for (byte register = 0; register < 31; register++)
                    if (i.Op != A64Op.Bl && A64Cfg.Writes(i, register)) constants[register] = null;
                if (i.Rd < 31 && value != null) constants[i.Rd] = value;
                if (stage > 0 && i.Op is A64Op.B or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz or A64Op.Br or A64Op.Ret)
                { invalid = true; break; }
                if (i.Op != A64Op.Bl) continue;
                string? name = imports.GetValueOrDefault(i.Target);
                if (stage == 0 && name == "fprintf" &&
                    constants[1] is { } format && elf.TryCString(format, 64) == "libunwind: %s - %s\n" &&
                    constants[2] is { } function && elf.TryCString(function, 64) == "_Unwind_Resume" &&
                    constants[3] is { } message && elf.TryCString(message, 64) == "_Unwind_Resume() can't return") stage = 1;
                else if (stage == 1 && name == "fflush") stage = 2;
                else if (stage == 2 && name == "abort" && at == range.End - 4) stage = 3;
                else if (stage != 0) { invalid = true; break; }
                for (int register = 0; register <= 18; register++) constants[register] = null;
            }
            if (invalid || stage != 3) continue;
            helpers.Add(range.Start, new HelperInfo(HelperKind.NativeUnwindResume, 1, true, false,
                "LLVM _Unwind_Resume (exact diagnostic arguments and nonreturning fprintf/fflush/abort tail)"));
            added++;
        }
        return added;
    }
}
