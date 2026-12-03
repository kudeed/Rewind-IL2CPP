using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    private sealed record CopyValueConstruction(ulong Site, ulong Target, MethodDef Method, HCall Call, HVar Local,
        HExpr[] Arguments, HExpr[] Inputs);
    private readonly Dictionary<MethodDef, bool> _copyValueConstructors = [];

    // Capture before struct construction joins default+ctor into one expression. The original
    // instruction address alone is insufficient afterwards: that fold keeps the default's address.
    // Object identities retain provenance without adding an annotation that other rewrites can copy.
    private List<CopyValueConstruction> CaptureCopyValueConstructions(HirBuilder builder, HMethod body,
        Function function, CompleteNativeCall[] originals)
    {
        var captured = new List<CopyValueConstruction>();
        var calls = function.Blocks.SelectMany(b => b.Nodes)
            .Where(n => !n.Dead && n.Op == Op.Call).GroupBy(n => n.Addr).ToDictionary(g => g.Key, g => g.ToArray());
        foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is not HEval { Expression: HCall call } ||
                call.Virtual || call.Constrained != null || call.ReceiverUnused || call.DirectNativeCopy ||
                call.DeclaringType != null || call.MethodArguments.Length != 0 || call.Alternatives.Count != 0 ||
                !calls.TryGetValue(statement.Address, out Node[]? at) || at.Length != 1 ||
                at[0].Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } native ||
                native.Target != call.Method.Address ||
                !builder.ChosenCalls.TryGetValue(at[0], out var selected) ||
                !ReferenceEquals(selected.Method, call.Method) || selected.Shift != 0 ||
                !selected.Abi.Known || selected.Abi.UsesFullySharedRuntime ||
                !builder.ChosenCallGenericArguments.TryGetValue(at[0], out var binding) ||
                binding.Classes.Length != 0 || binding.Methods.Length != 0 ||
                originals.Count(c => c.Site == statement.Address && c.Target == native.Target &&
                    !c.Indirect && !c.NoReturn && c.Intrinsic == null && !c.ClassInitialization) != 1 ||
                !CopyValueConstructor(call.Method)) continue;
            HExpr? receiver = call.This is HAddressOf address ? address.Target : call.This;
            if (receiver is not HLocal local || local.Type?.Key != call.Method.DeclaringType.Sig.Key ||
                local.Variable.Type.Key != call.Method.DeclaringType.Sig.Key ||
                call.Arguments.Length != call.Method.Parameters.Length ||
                call.Arguments.Where((a, i) => a.Type?.Key != call.Method.Parameters[i].Type.Key).Any())
                continue;
            captured.Add(new(statement.Address, native.Target, call.Method, call, local.Variable, call.Arguments, [.. call.Arguments]));
        }
        return captured;
    }

    private static HashSet<(ulong Site, ulong Target)> RetainedCopyValueConstructions(
        HMethod body, List<CopyValueConstruction> captured)
    {
        var proven = new HashSet<(ulong, ulong)>();
        foreach (CopyValueConstruction original in captured)
        {
            int retained = 0;
            foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
            {
                HExpr[]? arguments = null;
                if (statement is HEval { Expression: HCall call } && ReferenceEquals(call, original.Call))
                {
                    HExpr? receiver = call.This is HAddressOf address ? address.Target : call.This;
                    if (receiver is HLocal local && ReferenceEquals(local.Variable, original.Local) &&
                        ReferenceEquals(call.Method, original.Method) && local.Type?.Key == original.Method.DeclaringType.Sig.Key &&
                        !call.Virtual && call.Constrained == null && !call.ReceiverUnused && !call.DirectNativeCopy &&
                        call.DeclaringType == null && call.MethodArguments.Length == 0 && call.Alternatives.Count == 0)
                        arguments = call.Arguments;
                }
                else if (statement is HAssign { Target: HLocal local, Value: HNewObject creation } &&
                    ReferenceEquals(local.Variable, original.Local) && ReferenceEquals(creation.Constructor, original.Method) &&
                    creation.DeclaringType == null && creation.Type?.Key == original.Local.Type.Key &&
                    local.Type?.Key == original.Local.Type.Key)
                    arguments = creation.Arguments;
                if (arguments != null && ReferenceEquals(arguments, original.Arguments) && arguments.Length == original.Inputs.Length &&
                    arguments.Where((a, i) => !ReferenceEquals(a, original.Inputs[i])).Any() == false)
                    retained++;
            }
            if (retained == 1) proven.Add((original.Site, original.Target));
        }
        return proven;
    }

    private bool CopyValueConstructor(MethodDef method)
    {
        if (_copyValueConstructors.TryGetValue(method, out bool known)) return known;
        bool accepted;
        try { accepted = CompleteValueConstructorStores(method); }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException) { accepted = false; }
        return _copyValueConstructors[method] = accepted;
    }

    // A deliberately small complete-body proof: scalar arguments are written once, in field order,
    // to all bytes of this value, then LR is returned. No reads, calls, initialization, exceptional
    // paths, reference fields, padding, register rewriting or hidden MethodInfo dependency can enter.
    private bool CompleteValueConstructorStores(MethodDef method)
    {
        if (!CompleteBodyIdentity.Eligible(method) || !method.IsConstructor || method.Name != ".ctor" ||
            method.IsStatic || method.IsVirtual || !method.ReturnType.IsVoid ||
            method.DeclaringType is not { IsValueType: true, IsEnum: false, IsByRefLike: false } owner ||
            owner.HasStaticConstructor || method.Parameters.Length is < 1 or > 4 ||
            _program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            !_program.Model.MethodsByAddress.TryGetValue(method.Address, out List<MethodDef>? registered) ||
            registered.Count != 1 || !ReferenceEquals(registered[0], method) ||
            _program.Layouts.Of(owner.Sig) is not { Known: true, Size: > 0 and <= 32 } layout ||
            layout.Fields.Length != method.Parameters.Length ||
            _program.RangeOf(method.Address) is not { Chained: false } range || range.Start != method.Address ||
            !image.TryGetLsdaFreeUnwindRange(method.Address, out FunctionRange native) || native.Chained ||
            native.Start != range.Start || native.End != range.End || range.End <= range.Start ||
            range.End - range.Start is < 8 or > 20 || (range.Start & 3) != 0 || (range.End & 3) != 0 ||
            !image.TrySpan(range.Start, (int)(range.End - range.Start), out _) ||
            image.SectionAt(range.Start) is not { IsExecutable: true } section || range.End > section.End)
            return false;
        MethodAbi abi = _program.Abi.For(method, [], []);
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.Return != ReturnKind.Void ||
            abi.This is not { Position: 0, Pass: PassKind.Integer, Size: 8, Count: 1 } ||
            abi.This.Type?.Key != owner.Sig.Key || abi.Params.Count != method.Parameters.Length + 2) return false;
        FieldSlot[] fields = [.. layout.Fields.OrderBy(f => f.Offset)];
        int end = 0;
        var registers = new int[fields.Length];
        for (int i = 0; i < fields.Length; i++)
        {
            FieldSlot field = fields[i];
            if (!ReferenceEquals(field.Field.DeclaringType, owner) || field.Field.IsStatic ||
                field.Offset != end || field.Size is not (1 or 2 or 4 or 8) ||
                field.Type.Key != method.Parameters[i].Type.Key ||
                field.Type is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                    Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                    Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                    Il2CppTypeEnum.I or Il2CppTypeEnum.U })
                return false;
            AbiParam[] inputs = [.. abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == i)];
            if (inputs.Length != 1 || inputs[0] is not { Pass: PassKind.Integer, Count: 1, IsDouble: false } input ||
                input.Position != i + 1 || input.Size != field.Size || input.Type?.Key != field.Type.Key) return false;
            registers[i] = input.Position;
            end += field.Size;
        }
        if (end != layout.Size || abi.Params.Count(p => p.Role == ParamRole.MethodInfo &&
            p.Position == fields.Length + 1 && p.Pass == PassKind.Integer && p.Size == 8 && p.Count == 1) != 1)
            return false;

        int written = 0;
        for (ulong at = range.Start; at < range.End; at += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(image.U32(at), at);
            if (instruction.Word == 0xD65F03C0)
                return at + 4 == range.End && written == fields.Length;
            bool pair = instruction.Op == A64Op.Stp;
            // Exclude non-temporal, unprivileged, atomic, writeback and SIMD forms even when a
            // decoder shares a memory opcode with them.
            bool ordinary = pair ? (instruction.Word & 0x3FC00000) == 0x29000000 :
                instruction.Op == A64Op.Str && ((instruction.Word & 0x3FC00000) == 0x39000000 ||
                    (instruction.Word & 0x3FE00C00) == 0x38000000);
            int count = pair ? 2 : 1;
            if (!ordinary || instruction.Vector || instruction.Mode != A64Mode.Offset || instruction.Rn != 0 ||
                written + count > fields.Length || instruction.Imm != fields[written].Offset)
                return false;
            for (int part = 0; part < count; part++)
            {
                FieldSlot field = fields[written];
                int register = part == 0 ? instruction.Rd : instruction.Ra;
                if (field.Size != instruction.Size || register != registers[written] ||
                    field.Offset != instruction.Imm + part * instruction.Size)
                    return false;
                written++;
            }
        }
        return false;
    }
}
