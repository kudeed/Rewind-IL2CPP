using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>Proves tiny compiler-generated C++ catch/terminate wrappers from complete FDEs and exact ELF imports.</summary>
public static class Arm64TerminateWrapperShape
{
    public static int Add(Il2CppModel model, ModelCodeContext context)
    {
        NativeImage image = model.Image;
        if (image is not ElfImage elf || image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return 0;
        ulong beginCatch = elf.ImportStubs.Where(p => p.Value == "__cxa_begin_catch").Select(p => p.Key).SingleOrDefault();
        ulong terminate = elf.ImportStubs.Where(p => p.Value == "_ZSt9terminatev").Select(p => p.Key).SingleOrDefault();
        if (beginCatch == 0 || terminate == 0) return 0;
        var bodies = new Arm64CompleteHelperBodies(image, context.IsManaged, context.FunctionStarts);
        int added = 0;
        foreach (ulong start in bodies.Sizes.Keys)
        {
            if (context.IsManaged(start) || context.NoReturn.Contains(start)) continue;
            A64Instruction[] body = bodies.Body(start);
            if (body.Length != 3 || bodies.Sizes[start] != 12 ||
                body[0].Address != start || body[0].Op != A64Op.Str || !body[0].Is64 ||
                body[0].Rd != 30 || body[0].Rn != A64Instruction.Sp || body[0].Size != 8 ||
                body[0].Mode != A64Mode.PreIndex || body[0].Imm != -16 ||
                body[1].Address != start + 4 || body[1].Op != A64Op.Bl || body[1].Target != beginCatch ||
                body[2].Address != start + 8 || body[2].Op != A64Op.Bl || body[2].Target != terminate)
                continue;
            context.NoReturn.Add(start);
            added++;
        }
        return added;
    }
}
