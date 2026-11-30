using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // The original Span<T> -> ReadOnlySpan<T> value conversion carries its
    // pointer/length pair unchanged (length is its low signed-32 word). The
    // exact native body never dereferences or forwards the data pointer: its
    // only nested call receives the metadata class, while x20 preserves data.
    // A bounded original span disjoint from this private cell cannot write it.
    private bool OriginalSpanTransferOutside(Node call, int input, int at, long cellStart, long cellEnd)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || call.Aux is not CallInfo {
                Indirect: false, Intrinsic: null } info || input >= info.Slots.Count ||
            info.Slots[input] is not { Kind: ArgSlotKind.IntReg, Index: 0 } ||
            !ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 ||
            !chosen.Method.IsStatic || chosen.Method.Name != "op_Implicit" ||
            chosen.Method.Parameters.Length != 1 || !chosen.Abi.Known ||
            chosen.Abi.Return != ReturnKind.StructInRegisterPair || chosen.Abi.ReturnSize != 16 ||
            chosen.Abi.Params.Count != 2 ||
            !chosen.Abi.Params.Any(p => p.Role == ParamRole.MethodInfo &&
                p.Position == 2 && p.Pass == PassKind.Integer && p.Count == 1) ||
            chosen.Abi.Params.Count(p => p.Role == ParamRole.Argument) != 1 ||
            chosen.Abi.Params.Single(p => p.Role == ParamRole.Argument) is not {
                Position: 0, Pass: PassKind.IntegerPair, Count: 2, Size: 16,
                Type: GenericInstSig source } ||
            chosen.Abi.ReturnType is not GenericInstSig result ||
            !ReferenceEquals(source.Definition, _m.FindType("System.Span`1")) ||
            !ReferenceEquals(result.Definition, _m.FindType("System.ReadOnlySpan`1")) ||
            source.Arguments.Length != 1 || result.Arguments.Length != 1 ||
            source.Arguments[0].Key != result.Arguments[0].Key ||
            !IsNativeSpanPointerWord(source) || !IsNativeSpanPointerWord(result) ||
            IntAt(call, 1) is not { IsConst: true } length ||
            length.Imm is <= 0 or > int.MaxValue ||
            _p.Layouts.SizeOf(source.Arguments[0]) is not { Known: true, Size: > 0 } element)
            return false;

        long bytes = (long)element.Size * length.Imm;
        if (bytes > int.MaxValue || at < cellEnd && cellStart < (long)at + bytes ||
            _p.RangeOf(info.Target) is not { } range || range.Start != info.Target ||
            range.End - range.Start != 60 || !_m.Image.IsMapped(range.Start, 60)) return false;
        uint[] words = [
            0xf81e0ffeu, 0xa9014ff4u, 0xf9401048u, 0xaa0103f3u, 0xaa0003f4u,
            0x9104d509u, 0x79400129u, 0x37000069u, 0xaa0803e0u, 0,
            0x92407e61u, 0xaa1403e0u, 0xa9414ff4u, 0xf84207feu, 0xd65f03c0u
        ];
        for (int i = 0; i < words.Length; i++)
            if (i != 9 && _m.Image.U32(range.Start + (ulong)i * 4) != words[i]) return false;
        A64Instruction initialize = A64Decoder.Decode(_m.Image.U32(range.Start + 36), range.Start + 36);
        return initialize.Op == A64Op.Bl &&
            _p.Helpers.KindAt(initialize.Target) == HelperKind.ClassInitSlow;
    }
}
