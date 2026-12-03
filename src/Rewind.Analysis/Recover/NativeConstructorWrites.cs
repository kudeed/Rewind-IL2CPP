using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A bounded, complete native constructor which never reads its receiver and overwrites all its bytes.
/// This is a memory-dependence summary only: the call, its stores, barriers and exception edges remain.
/// </summary>
internal sealed class NativeConstructorWrites(ProgramAnalysis program)
{
    private enum Kind { Other, Receiver, Stack, ReturnAddress, Untrusted }
    private readonly record struct Origin(Kind Kind, int Offset = 0);
    private readonly record struct Cell(Origin Origin, int Byte);
    private readonly Dictionary<(ulong Address, int Size), bool> _answers = [];

    internal bool Accepts(Node call, int input, MethodDef method, MethodAbi abi)
    {
        if (call.Op != Op.Call || call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Slots.Count != call.In.Length || (uint)input >= (uint)info.Slots.Count ||
            info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots[input] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.In[input].Type != VT.I64 ||
            method.IsStatic || method.IsVirtual || method.Name != ".ctor" || !method.ReturnType.IsVoid ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.Return != ReturnKind.Void ||
            abi.This is not { Position: 0, Pass: PassKind.Integer, Size: 8, Count: 1, Type: { } type } ||
            !ReferenceEquals(type.Definition, method.DeclaringType) || !type.IsValueType ||
            !UnusedReceiverProof.ClosedSignature(type) ||
            program.Layouts.Of(type) is not { Known: true, Size: > 0 and <= 128 } layout)
            return false;

        // A HIR choice can name an adapter or a body copy. Only an actual registered entry
        // establishes that x0 in these exact bytes is this constructor's receiver.
        CallTarget target = program.Resolve(info.Target);
        if (!target.IsManaged || target.Helper != null || target.Forwarded ||
            !target.Methods.Any(m => ReferenceEquals(m, method) && m.Address == info.Target) &&
            !target.Insts.Any(i => ReferenceEquals(i.Method, method) && i.Address == info.Target))
            return false;
        var key = (info.Target, layout.Size);
        if (_answers.TryGetValue(key, out bool known)) return known;
        bool accepted;
        try { accepted = CompleteStores(info.Target, layout.Size); }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException) { accepted = false; }
        return _answers[key] = accepted;
    }

    private bool CompleteStores(ulong address, int size)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            program.RangeOf(address) is not { Chained: false } range || range.Start != address ||
            !image.TryGetLsdaFreeUnwindRange(address, out FunctionRange native) || native.Chained ||
            native.Start != range.Start || native.End != range.End ||
            range.End <= address || range.End - address > 512 || (address & 3) != 0 || (range.End & 3) != 0 ||
            !image.TrySpan(address, (int)(range.End - address), out _) ||
            image.SectionAt(address) is not { IsExecutable: true } section || range.End > section.End)
            return false;

        var registers = new Origin[33];
        for (int r = 9; r < 30; r++) registers[r] = new(Kind.Untrusted);
        registers[0] = new(Kind.Receiver);
        registers[30] = new(Kind.ReturnAddress);
        registers[A64Instruction.Sp] = new(Kind.Stack);
        var stack = new Dictionary<int, Cell>();
        bool[] fpValues = Enumerable.Repeat(true, 32).ToArray();
        var written = new bool[size];
        Origin Read(byte register) => register == A64Instruction.Zr ? default : registers[register];
        bool Set(byte register, Origin value, bool wide)
        {
            if (register > A64Instruction.Sp || !wide && value.Kind != Kind.Other) return false;
            if (register == A64Instruction.Zr) return true;
            if (register == A64Instruction.Sp && (value.Kind != Kind.Stack || value.Offset is < -1024 or > 0)) return false;
            registers[register] = value;
            return true;
        }
        bool Restored() => registers[A64Instruction.Sp] == new Origin(Kind.Stack) &&
                           registers[30] == new Origin(Kind.ReturnAddress);
        bool Complete() => written.All(value => value);

        bool WriteBarrier(ulong target)
        {
            // This exact helper already has a trusted CLR bookkeeping contract. It consumes a
            // field address, after that field was written; no arbitrary helper inherits that fact.
            if (program.Helpers.At(target) is not
                { Kind: HelperKind.WriteBarrier, IntArgs: 2, FloatArgs: 0, ReturnsValue: false, NoReturn: false } ||
                registers[0] is not { Kind: Kind.Receiver, Offset: var at } || at < 0 || at > size - 8 ||
                registers[1].Kind != Kind.Other)
                return false;
            for (int k = at; k < at + 8; k++) if (!written[k]) return false;
            return true;
        }

        bool Memory(A64Instruction instruction)
        {
            bool load = instruction.Op is A64Op.Ldr or A64Op.Ldp;
            bool pair = instruction.Op is A64Op.Ldp or A64Op.Stp;
            int width = instruction.Size, count = pair ? 2 : 1;
            if (instruction.Mode == A64Mode.RegOffset || width is not (1 or 2 or 4 or 8 or 16) ||
                !instruction.Vector && width == 16 || pair && width is not (4 or 8 or 16) ||
                instruction.Rn > A64Instruction.Sp)
                return false;
            bool update = instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex;
            if (update && !instruction.Vector &&
                (instruction.Rn == instruction.Rd || pair && instruction.Rn == instruction.Ra))
                return false;
            Origin basis = Read(instruction.Rn);
            if (basis.Kind is not (Kind.Receiver or Kind.Stack)) return false;
            long changed = (long)basis.Offset + instruction.Imm;
            long access = instruction.Mode == A64Mode.PostIndex ? basis.Offset : changed;
            if (changed is < int.MinValue or > int.MaxValue || access is < int.MinValue or > int.MaxValue)
                return false;
            if (update && !Set(instruction.Rn, basis with { Offset = (int)changed }, true)) return false;
            long end = access + width * count;
            if (basis.Kind == Kind.Receiver)
            {
                // No read of even already initialized receiver bytes: this narrow summary needs
                // only stores. A copied/returned/stored address is rejected at its real use.
                if (load || access < 0 || end > size) return false;
                for (int part = 0; part < count; part++)
                {
                    byte source = part == 0 ? instruction.Rd : instruction.Ra;
                    if (instruction.Vector ? !fpValues[source] : Read(source).Kind != Kind.Other) return false;
                }
                for (int k = (int)access; k < end; k++) written[k] = true;
                return true;
            }

            // The callee's private save area is disjoint from its caller's receiver storage.
            // Unknown incoming callee-saved values can be saved/restored there, never published.
            // Every load must read bytes this body saved. LR must be restored from its exact
            // full-width save, never inferred from a merely ABI-permitted register clobber.
            int active = registers[A64Instruction.Sp].Offset;
            if (instruction.Rn == A64Instruction.Sp && instruction.Mode == A64Mode.PostIndex)
                active = basis.Offset;
            if (access < active || access < -1024 || end > 0) return false;
            for (int part = 0; part < count; part++)
            {
                int at = (int)access + part * width;
                byte register = part == 0 ? instruction.Rd : instruction.Ra;
                if (!load)
                {
                    if (instruction.Vector && !fpValues[register]) return false;
                    Origin value = instruction.Vector ? default : Read(register);
                    if (value.Kind is Kind.Receiver or Kind.Stack ||
                        value.Kind == Kind.ReturnAddress && (instruction.Vector || width != 8))
                        return false;
                    for (int k = 0; k < width; k++) stack[at + k] = new(value, k);
                }
                else
                {
                    if (!stack.TryGetValue(at, out Cell first)) return false;
                    for (int k = 0; k < width; k++)
                    {
                        if (!stack.TryGetValue(at + k, out Cell cell)) return false;
                        if (first.Origin.Kind != Kind.Other || cell.Origin.Kind != Kind.Other)
                            if (instruction.Vector || instruction.Signed || width != 8 ||
                                cell.Origin != first.Origin || cell.Byte != k) return false;
                    }
                    if (instruction.Vector) fpValues[register] = true;
                    else if (!Set(register, first.Origin, instruction.Is64)) return false;
                }
            }
            return true;
        }

        // Check the original contiguous FDE. No unknown instruction, side exit, loop, cleanup,
        // callees other than the exact write barrier, or inaccessible suffix can borrow the proof.
        for (ulong at = address; at < range.End; at += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(image.U32(at), at);
            bool last = instruction.NextAddress == range.End;
            switch (instruction.Op)
            {
                case A64Op.Nop:
                    if (instruction.Word != 0xD503201F && (instruction.Word & 0xFFFFFF3F) != 0xD503241F) return false;
                    break;
                case A64Op.Ret:
                    return last && instruction.Word == 0xD65F03C0 && instruction.Rn == 30 && Restored() && Complete();
                case A64Op.B:
                    return last && Restored() && Complete() && WriteBarrier(instruction.Target);
                case A64Op.Bl:
                    if (last || !WriteBarrier(instruction.Target)) return false;
                    // A permitted clobber is not a demonstrated overwrite. Its result could
                    // still contain a receiver address; only a later real definition restores trust.
                    for (int r = 0; r <= 18; r++) registers[r] = new(Kind.Untrusted);
                    registers[30] = new(Kind.Untrusted);
                    Array.Fill(fpValues, false);
                    break;
                case A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp:
                    if (!Memory(instruction)) return false;
                    break;
                case A64Op.Orr when instruction.Rn == A64Instruction.Zr &&
                    instruction.Shift == A64Shift.Lsl && instruction.Amount == 0:
                    if (!Set(instruction.Rd, Read(instruction.Rm), instruction.Is64)) return false;
                    break;
                case A64Op.AddImm or A64Op.SubImm:
                {
                    if (instruction.SetFlags) return false;
                    Origin source = Read(instruction.Rn);
                    long delta = instruction.Op == A64Op.AddImm ? instruction.Imm : -instruction.Imm;
                    if (source.Kind == Kind.Untrusted || source.Kind == Kind.ReturnAddress && delta != 0) return false;
                    long offset = source.Kind == Kind.Other ? 0 : source.Offset + delta;
                    if (offset is < int.MinValue or > int.MaxValue ||
                        source.Kind == Kind.Receiver && (offset < 0 || offset > size) ||
                        !Set(instruction.Rd, source with { Offset = (int)offset }, instruction.Is64))
                        return false;
                    break;
                }
                case A64Op.MovZ or A64Op.MovN:
                    if (!Set(instruction.Rd, default, instruction.Is64)) return false;
                    break;
                case A64Op.MovK:
                    if (Read(instruction.Rd).Kind != Kind.Other) return false;
                    break;
                default:
                    return false;
            }
        }
        return false;
    }
}

public sealed partial class MethodPipeline
{
    private NativeConstructorWrites? _constructorWrites;

    private bool ConstructorWritesReceiver(Node call, int input, MethodDef method, MethodAbi abi, HirBuilder built)
        => built.ChosenCalls.TryGetValue(call, out var chosen) && chosen.Shift == 0 &&
           (_constructorWrites ??= new NativeConstructorWrites(_program)).Accepts(call, input, method, abi);
}
