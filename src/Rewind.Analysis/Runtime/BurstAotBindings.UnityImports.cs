using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private static bool UnitySlot(A64Instruction page, A64Instruction load, int bytes, out ulong address)
    {
        address = 0;
        if (page.Op != A64Op.Adrp || load.Op != A64Op.Ldr || load.Vector || load.Signed ||
            load.Mode != A64Mode.Offset || load.Size != bytes || load.Rn != page.Rd || load.Imm < 0)
            return false;
        address = checked(page.Target + (ulong)load.Imm);
        return true;
    }

    private static bool UnityImportedFunction(ElfImage image, ulong address, string name)
    {
        if ((address & 3) != 0 || !image.IsCodeAddress(address)) return false;
        for (int depth = 0; depth < 3; depth++)
        {
            if (image.ImportStubs.TryGetValue(address, out string? imported)) return imported == name;
            if (Body(image, address, InstanceImportThunk) is not { } thunk) return false;
            address = thunk[0].Target;
        }
        return false;
    }
    private static readonly Pattern InstanceImportThunk = new([0x14000000u], [0], [], []);


}
