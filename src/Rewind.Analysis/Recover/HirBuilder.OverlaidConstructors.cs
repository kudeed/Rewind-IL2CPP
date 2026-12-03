using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record ScalarConstructorStore(int Offset, int Width, int Argument);

    // This is a complete native effect projection, not a lifetime or pointer-range exemption.
    // The original frame variable remains the storage, including every untouched trailing byte.
    private bool ScalarConstructorStores(Node native, MethodDef method, MethodAbi abi,
        out ScalarConstructorStore[] stores)
    {
        stores = [];
        if (_m.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            native.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            info.Target != method.Address || info.Slots.Count != native.In.Length ||
            info.Slots.Distinct().Count() != info.Slots.Count ||
            method.Name != ".ctor" || method.IsStatic || method.IsVirtual || !method.ReturnType.IsVoid ||
            method.GenericParameters.Length != 0 || method.DeclaringType.GenericParameters.Length != 0 ||
            !IsStructType(method.DeclaringType.Sig) ||
            !RuntimeIndependentStorage(method.DeclaringType.Sig, unmanaged: true) ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.Return != ReturnKind.Void ||
            abi.This is not { Position: 0, Pass: PassKind.Integer, Size: 8, Count: 1 } ||
            _p.Layouts.Of(method.DeclaringType.Sig) is not { Known: true, Size: > 0 and <= 128 } layout ||
            !image.TryGetLsdaFreeUnwindRange(info.Target, out FunctionRange range) ||
            range.Chained || range.Start != info.Target || range.End <= range.Start ||
            range.End - range.Start > 256 || (range.Start & 3) != 0 || (range.End & 3) != 0 ||
            _p.RangeOf(info.Target) is not { Chained: false } registered ||
            registered.Start != range.Start || registered.End != range.End ||
            !image.TrySpan(range.Start, (int)(range.End - range.Start), out _) ||
            image.SectionAt(range.Start) is not { IsExecutable: true } section || range.End > section.End) return false;
        CallTarget target = _p.Resolve(info.Target);
        if (!target.IsManaged || target.Helper != null || target.Forwarded ||
            !target.Methods.Any(m => ReferenceEquals(m, method) && m.Address == info.Target)) return false;
        var arguments = new Dictionary<byte, (int Index, int Width)>();
        foreach (AbiParam parameter in abi.Params)
        {
            if (parameter.Role != ParamRole.Argument) continue;
            if (parameter.ArgumentIndex < 0 || parameter.ArgumentIndex >= method.Parameters.Length ||
                parameter.Pass != PassKind.Integer || parameter.Count != 1 ||
                parameter.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } ||
                parameter.Size is not (4 or 8)) return false;
            int index = _fn.Regs.IntRegisterOf(parameter.Position);
            if (index < 1 || index >= _fn.Regs.IntArgs.Length ||
                !arguments.TryAdd((byte)_fn.Regs.IntArgs[index], (parameter.ArgumentIndex, parameter.Size))) return false;
        }
        if (arguments.Count != method.Parameters.Length || arguments.Count is < 1 or > 7) return false;
        var writes = new List<ScalarConstructorStore>();
        var covered = new bool[layout.Size];
        for (ulong at = range.Start; at < range.End; at += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(image.U32(at), at);
            if (instruction.Op == A64Op.Ret)
            {
                if (instruction.Word != 0xD65F03C0 || instruction.NextAddress != range.End ||
                    writes.Count == 0 || !covered.All(b => b)) return false;
                stores = writes.ToArray();
                return true;
            }
            if (instruction.Op == A64Op.Nop &&
                (instruction.Word == 0xD503201F || (instruction.Word & 0xFFFFFF3F) == 0xD503241F)) continue;
            if (instruction.Op is not (A64Op.Str or A64Op.Stp) || instruction.Vector || instruction.Signed ||
                instruction.Rn != 0 || instruction.Mode != A64Mode.Offset || instruction.Size is not (4 or 8) ||
                instruction.Imm < 0 || instruction.Imm > layout.Size) return false;
            int count = instruction.Op == A64Op.Stp ? 2 : 1, width = instruction.Size;
            for (int part = 0; part < count; part++)
            {
                int offset = (int)instruction.Imm + part * width;
                byte source = part == 0 ? instruction.Rd : instruction.Ra;
                if (offset < 0 || offset + width > layout.Size) return false;
                int argument = -1;
                if (source != A64Instruction.Zr)
                {
                    if (!arguments.TryGetValue(source, out var value) || value.Width != width) return false;
                    argument = value.Index;
                }
                for (int k = offset; k < offset + width; k++)
                {
                    if (covered[k]) return false;
                    covered[k] = true;
                }
                writes.Add(new(offset, width, argument));
            }
        }
        return false;
    }

    private void ProjectOverlaidScalarConstructors()
    {
        var calls = _fn.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.Op == Op.Call)
            .GroupBy(n => n.Addr).ToDictionary(g => g.Key, g => g.ToArray());
        foreach (HBlock block in _h.Blocks)
            for (int index = 0; index < block.Statements.Count; index++)
            {
                if (block.Statements[index] is not HEval { Expression: HCall call } statement ||
                    call.This is not HLocal local || call.Virtual || call.Constrained != null ||
                    call.Method.Name != ".ctor" || call.Arguments.Length != call.Method.Parameters.Length ||
                    !IsStructType(local.Variable.Type) || local.Variable.Type.Key == call.Method.DeclaringType.Sig.Key ||
                    !RuntimeIndependentStorage(local.Variable.Type, unmanaged: true) ||
                    !calls.TryGetValue(statement.Address, out Node[]? originals) || originals.Length != 1) continue;
                Node native = originals[0];
                if (!ChosenCalls.TryGetValue(native, out var chosen) || chosen.Shift != 0 ||
                    !ReferenceEquals(chosen.Method, call.Method) ||
                    !ScalarConstructorStores(native, call.Method, chosen.Abi, out ScalarConstructorStore[] stores) ||
                    IntAt(native, 0) is not { } receiver || !IsFrameAddress(receiver, out int at)) continue;
                var frame = _frameVars.Where(pair => ReferenceEquals(pair.Value, local.Variable)).ToArray();
                if (frame.Length != 1 || frame[0].Key.Item1 != at ||
                    _p.Layouts.SizeOf(local.Variable.Type) is not { Known: true, Size: > 0 } size ||
                    stores.Any(store => store.Offset + store.Width > size.Size) ||
                    call.Arguments.Where((argument, i) => argument.Type?.Key != call.Method.Parameters[i].Type.Key).Any()) continue;
                var replacement = new List<HStmt>();
                var captured = new HVar[call.Arguments.Length];
                // Keep every original argument evaluation, in order, before the first write. Even
                // an unused parameter can contain a previously deferred read or managed call.
                for (int i = 0; i < captured.Length; i++)
                {
                    TypeSig type = call.Method.Parameters[i].Type;
                    captured[i] = _h.NewLocal(type, "ctorInput");
                    replacement.Add(new HAssign(new HLocal(captured[i]) { Type = type }, HirCopy.Of(call.Arguments[i]))
                    { Address = statement.Address });
                }
                foreach (ScalarConstructorStore store in stores)
                {
                    TypeSig type = store.Argument < 0 ? store.Width == 4 ? _int : _long : captured[store.Argument].Type;
                    HExpr value = store.Argument < 0 ? new HConst(store.Width == 4 ? (object)0 : 0L, type)
                        : new HLocal(captured[store.Argument]) { Type = type };
                    HExpr basis = new HAddressOf(new HLocal(local.Variable) { Type = local.Variable.Type })
                    { Type = _m.Sigs.ByRef(local.Variable.Type) };
                    HExpr address = new HBinary(HBinaryOp.Add, basis, new HConst((long)store.Offset, _nint))
                    { Type = _m.Sigs.ByRef(type) };
                    replacement.Add(new HAssign(new HDeref(address) { Type = type, Unaligned = true }, value)
                    { Address = statement.Address });
                }
                block.Statements.RemoveAt(index);
                block.Statements.InsertRange(index, replacement);
                index += replacement.Count - 1;
            }
    }
}
