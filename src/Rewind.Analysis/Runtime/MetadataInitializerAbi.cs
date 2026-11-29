using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// A physical ABI only. Knowing that the initializer returns X0 does not make an arbitrary address
/// a metadata slot, remove the call, ignore a null resolution, or imply that it cannot throw.
/// </summary>
internal sealed class MetadataInitializerAbi(ProgramAnalysis program)
{
    private HashSet<ulong>? _cores;
    private int _helperCount = -1;
    private readonly Dictionary<ulong, bool> _returns = [];
    private readonly HashSet<ulong> _active = [];

    internal CallShape? ShapeAt(ulong address)
    {
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.Format != ImageFormat.Elf || image.PointerSize != 8 ||
            program.Context.IsManaged(address) || (address & 3) != 0 ||
            image.SectionAt(address) is not { IsExecutable: true } section ||
            section.End - address < 4 || !image.TrySpan(address, 4, out _)) return null;
        if (_cores == null || _helperCount != program.Helpers.ByAddress.Count)
        {
            _cores = Arm64MetadataInitializerReturn.InputCores(program);
            _helperCount = program.Helpers.ByAddress.Count;
            _returns.Clear();
        }
        ulong entry = address;
        if (!_cores.Contains(entry))
        {
            A64Instruction branch = A64Decoder.Decode(image.U32(address), address);
            if (branch.Op != A64Op.B || branch.Target == address || !_cores.Contains(branch.Target)) return null;
            entry = branch.Target;
        }
        if (!_returns.TryGetValue(entry, out bool proved))
        {
            // Proving the raw core asks for its own direct callees' shapes. A recursive proof is
            // unknown, never evidence, and must not seed a positive ABI cache entry.
            if (!_active.Add(entry)) return null;
            try { _returns[entry] = proved = Arm64MetadataInitializerReturn.Proves(program, entry); }
            finally { _active.Remove(entry); }
        }
        return proved ? new CallShape
        {
            Count = 1, IsFloat = new bool[4], IsDouble = new bool[4],
            Returns = CallReturn.Integer, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)],
            IntResults = 1, FloatResults = 1,
        } : null;
    }
}
