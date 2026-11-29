using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// A relation between a readonly integer and one reflected instance field, not a general static
// constructor evaluator. Its consumer keeps the actual integer load and the original class-init.
internal sealed class NativeReadonlyFieldOffsets(ProgramAnalysis program)
{
    internal sealed record FieldOffset(TypeSig Owner, FieldDef Field);
    private enum Kind { Unknown, Number, Address, Stack, ReturnAddress, Klass, TypeHandle, TypeObject,
        ReflectionClass, MethodCode, MethodInfo, FieldObject, Offset, Statics, String, Flag }
    private readonly record struct Value(Kind Kind, long Number = 0, TypeSig? Type = null,
        FieldDef? Field = null, MethodDef? Method = null, string? Text = null);
    private sealed class State
    {
        internal Value[] Regs = new Value[33];
        internal Dictionary<int, Value> Stack = [];
        internal HashSet<ulong> Flags = [];
        internal FieldOffset? Assigned;
        internal State Copy() => new() { Regs = (Value[])Regs.Clone(), Stack = new(Stack),
            Flags = new(Flags), Assigned = Assigned };
        internal Value Read(byte r) => r == A64Instruction.Zr ? new(Kind.Number) : Regs[r];
    }
    private readonly Dictionary<FieldDef, FieldOffset?> _answers = [];

    internal FieldOffset? For(FieldDef field)
    {
        if (_answers.TryGetValue(field, out FieldOffset? prior)) return prior;
        FieldOffset? result = null;
        try { result = Analyze(field); }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException) { }
        _answers[field] = result;
        return result;
    }

    private FieldOffset? Analyze(FieldDef field)
    {
        Il2CppModel model = program.Model;
        if (field.Attrs != (FieldDef.Static | FieldDef.InitOnly | 1) || field.IsThreadStatic ||
            field.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I4 } ||
            field.DeclaringType.GenericParameters.Length != 0 ||
            model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image) return null;
        MethodDef[] initializers = field.DeclaringType.Methods.Where(m => m.Name == ".cctor").ToArray();
        if (initializers.Length != 1 || initializers[0] is not { IsStatic: true, Address: not 0 } initializer ||
            !initializer.ReturnType.IsVoid || initializer.Parameters.Length != 0 ||
            !image.TryGetLsdaFreeUnwindRange(initializer.Address, out FunctionRange range) ||
            range.Chained || range.Start != initializer.Address || range.End <= range.Start ||
            range.End - range.Start > 1024 || (range.Start & 3) != 0 || (range.End & 3) != 0 ||
            image.SectionAt(range.Start) is not { IsExecutable: true } code || range.End > code.End ||
            !image.TrySpan(range.Start, (int)(range.End - range.Start), out _)) return null;
        TypeDef? objectType = model.FindType("System.Object"), typeType = model.FindType("System.Type"),
            handleType = model.FindType("System.RuntimeTypeHandle"), fieldType = model.FindType("System.Reflection.FieldInfo"),
            flagsType = model.FindType("System.Reflection.BindingFlags"), utility = model.FindType("Unity.Collections.LowLevel.Unsafe.UnsafeUtility");
        if (objectType == null || typeType == null || handleType == null || fieldType == null || flagsType == null || utility == null ||
            typeType.Assembly != objectType.Assembly || handleType.Assembly != objectType.Assembly ||
            fieldType.Assembly != objectType.Assembly || flagsType.Assembly != objectType.Assembly ||
            utility.Assembly.Name != "UnityEngine.CoreModule") return null;
        MethodDef[] fromHandle = typeType.Methods.Where(m => m.Name == "GetTypeFromHandle" && m.IsStatic &&
            !m.IsVirtual && m.GenericParameters.Length == 0 && m.Parameters.Length == 1 &&
            m.Parameters[0].Type.Key == handleType.Sig.Key && m.ReturnType.Key == typeType.Sig.Key).ToArray();
        MethodDef[] getField = typeType.Methods.Where(m => m.Name == "GetField" && !m.IsStatic && m.IsVirtual &&
            m.Slot != ushort.MaxValue && m.GenericParameters.Length == 0 && m.Parameters.Length == 2 &&
            m.Parameters[0].Type is PrimitiveSig { Element: Il2CppTypeEnum.String } &&
            m.Parameters[1].Type.Key == flagsType.Sig.Key && m.ReturnType.Key == fieldType.Sig.Key).ToArray();
        MethodDef[] fieldOffset = utility.Methods.Where(m => m.Name == "GetFieldOffset" && m.IsStatic && !m.IsVirtual &&
            m.GenericParameters.Length == 0 && m.Parameters.Length == 1 &&
            m.Parameters[0].Type.Key == fieldType.Sig.Key &&
            m.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.I4 }).ToArray();
        if (fromHandle.Length != 1 || getField.Length != 1 || fieldOffset.Length != 1) return null;
        bool Registered(ulong target, MethodDef method)
        {
            CallTarget resolved = program.Resolve(target);
            return method.Address == target && resolved.Helper == null && !resolved.Forwarded &&
                resolved.Methods.Count != 0 && resolved.Methods.All(m => ReferenceEquals(m, method)) &&
                resolved.Insts.Count == 0;
        }
        Value Usage(MetadataUsage usage) => usage.Kind switch
        {
            UsageKind.TypeInfo when usage.Type != null => new(Kind.Klass, Type: usage.Type),
            UsageKind.Il2CppType when usage.Type != null => new(Kind.TypeHandle, Type: usage.Type),
            UsageKind.StringLiteral when usage.String != null => new(Kind.String, Text: usage.String),
            _ => default,
        };
        Value Global(State state, ulong address, int size)
        {
            if (!image.IsMapped(address, size)) return default;
            if (size == 8)
            {
                if (model.ResolveUsageSlot(address) is { } usage) return Usage(usage);
                if (program.Defaults.Slots.TryGetValue(address, out TypeDef? type)) return new(Kind.Klass, Type: type.Sig);
                if (image.SectionAt(address) is { IsExecutable: false } section && section.End - address >= 8 &&
                    (!section.IsWritable || image.IsReadOnlyAfterLoad(address) && image.IsReadOnlyAfterLoad(address + 7)))
                    return new(Kind.Address, unchecked((long)image.Ptr(address)));
            }
            if (size == 1 && image.SectionAt(address) is { IsExecutable: false, IsWritable: true })
            {
                state.Flags.Add(address);
                return new(Kind.Flag, unchecked((long)address));
            }
            return default;
        }
        Value Member(Value basis, long offset, int size)
        {
            if (basis.Kind == Kind.Klass && basis.Type != null)
            {
                if (size == 8 && offset == program.Klass.StaticFields) return new(Kind.Statics, Type: basis.Type);
                if (size == 4 && offset == program.Klass.CctorFinished) return new(Kind.Flag);
            }
            if (basis.Kind == Kind.TypeObject && size == 8 && offset == 0)
                return new(Kind.ReflectionClass, Type: basis.Type);
            if (basis.Kind == Kind.ReflectionClass && size == 8 && program.Klass.VTableEntrySize == 16)
            {
                long at = program.Klass.VTable + (long)getField[0].Slot * 16;
                if (offset == at) return new(Kind.MethodCode, Type: basis.Type, Method: getField[0]);
                if (offset == at + 8) return new(Kind.MethodInfo, Type: basis.Type, Method: getField[0]);
            }
            return default;
        }
        bool Set(State state, byte r, Value value, bool wide)
        {
            if (r > A64Instruction.Sp) return false;
            if (!wide && value.Kind is not (Kind.Unknown or Kind.Number or Kind.Flag or Kind.Offset)) return false;
            if (r == A64Instruction.Zr) return true;
            if (r == A64Instruction.Sp && (value.Kind != Kind.Stack || value.Number is < -1024 or > 0)) return false;
            if (!wide && value.Kind == Kind.Number) value = value with { Number = (uint)value.Number };
            state.Regs[r] = value;
            return true;
        }
        bool Memory(State state, A64Instruction i)
        {
            bool load = i.Op is A64Op.Ldr or A64Op.Ldp, pair = i.Op is A64Op.Ldp or A64Op.Stp;
            if (i.Vector || i.Mode == A64Mode.RegOffset || i.Size is not (1 or 4 or 8) || pair && i.Size != 8) return false;
            Value basis = state.Read(i.Rn);
            bool update = i.Mode is A64Mode.PreIndex or A64Mode.PostIndex;
            if (update && (basis.Kind != Kind.Stack || i.Rn == i.Rd || pair && i.Rn == i.Ra)) return false;
            long displaced = checked(basis.Number + i.Imm);
            long offset = i.Mode == A64Mode.PostIndex ? basis.Number : displaced;
            int count = pair ? 2 : 1;
            long low = state.Regs[A64Instruction.Sp].Number;
            if (update && i.Mode == A64Mode.PreIndex) low = displaced;
            for (int part = 0; part < count; part++)
            {
                byte register = part == 0 ? i.Rd : i.Ra;
                long at = checked(offset + part * i.Size);
                Value value;
                if (basis.Kind == Kind.Stack)
                {
                    if (i.Size != 8 || (at & 7) != 0 || at < low || at < -1024 || at + 8 > 0) return false;
                    if (load)
                    {
                        if (!state.Stack.TryGetValue((int)at, out value) || !Set(state, register, value, i.Is64)) return false;
                    }
                    else state.Stack[(int)at] = state.Read(register);
                    continue;
                }
                if (update) return false;
                if (load)
                {
                    value = basis.Kind == Kind.Address ? Global(state, unchecked((ulong)at), i.Size) : Member(basis, at, i.Size);
                    if (value.Kind == Kind.Unknown || i.Signed || !Set(state, register, value, i.Is64)) return false;
                }
                else if (basis.Kind == Kind.Address && i.Size == 1 && state.Read(register) == new Value(Kind.Number, 1) &&
                         state.Flags.Contains(unchecked((ulong)at)) && state.Assigned == null) { }
                else if (basis.Kind == Kind.Statics && basis.Type?.Definition == field.DeclaringType &&
                         basis.Type is not GenericInstSig && i.Imm == field.Offset && i.Size == 4 &&
                         state.Assigned == null && state.Read(register) is { Kind: Kind.Offset, Type: { } owner, Field: { } instance })
                    state.Assigned = new(owner, instance);
                else return false;
            }
            return !update || Set(state, i.Rn, basis with { Number = displaced }, true);
        }
        bool Invoke(State state, A64Instruction i, out bool exits)
        {
            exits = false;
            if (state.Assigned != null) return false;
            Value result = default;
            if (i.Op == A64Op.Bl)
            {
                HelperInfo? helper = program.Helpers.At(i.Target);
                if (helper is { NoReturn: true }) { exits = true; return true; }
                if (helper is { Kind: HelperKind.MetadataInit or HelperKind.MetadataInitInline, IntArgs: 1, FloatArgs: 0 } &&
                    state.Read(0) is { Kind: Kind.Address, Number: var slot } && model.ResolveUsageSlot(unchecked((ulong)slot)) != null) { }
                else if (helper is { Kind: HelperKind.ClassInit or HelperKind.ClassInitSlow, IntArgs: 1, FloatArgs: 0 } &&
                         state.Read(0) is { Kind: Kind.Klass } klass)
                    result = helper.ReturnsValue ? klass : default;
                else if (Registered(i.Target, fromHandle[0]) && state.Read(0) is { Kind: Kind.TypeHandle, Type: { } owner } &&
                         state.Read(1) == new Value(Kind.Number))
                    result = new(Kind.TypeObject, Type: owner);
                else if (Registered(i.Target, fieldOffset[0]) && state.Read(0) is { Kind: Kind.FieldObject } reflected &&
                         state.Read(1) == new Value(Kind.Number)) result = reflected with { Kind = Kind.Offset };
                else return false;
            }
            else
            {
                Value target = state.Read(i.Rn), receiver = state.Read(0), descriptor = state.Read(3);
                if (target.Kind != Kind.MethodCode || target.Method != getField[0] || receiver.Kind != Kind.TypeObject ||
                    target.Type?.Key != receiver.Type?.Key || descriptor.Kind != Kind.MethodInfo || descriptor.Method != getField[0] ||
                    descriptor.Type?.Key != receiver.Type?.Key || state.Read(1) is not { Kind: Kind.String, Text: { } name } ||
                    state.Read(2) != new Value(Kind.Number, 0x24) ||
                    receiver.Type is not { IsValueType: true, ContainsGenericParameter: false, Definition: { } owner } type ||
                    program.Layouts.Of(type) is not { Known: true, Size: > 0 } layout) return false;
                FieldDef[] fields = owner.Fields.Where(f => f.Name == name && !f.IsStatic && !f.IsLiteral &&
                    (f.Attrs & FieldDef.AccessMask) != 6).ToArray();
                if (fields.Length != 1 || layout.Fields.Count(f => ReferenceEquals(f.Field, fields[0]) &&
                    f.Offset >= 0 && f.Size > 0 && (long)f.Offset + f.Size <= layout.Size) != 1) return false;
                result = new(Kind.FieldObject, Type: type, Field: fields[0]);
            }
            for (int r = 0; r <= 18; r++) state.Regs[r] = default;
            state.Regs[30] = default;
            state.Regs[0] = result;
            return true;
        }

        var initial = new State();
        initial.Regs[A64Instruction.Sp] = new(Kind.Stack);
        initial.Regs[30] = new(Kind.ReturnAddress);
        var pending = new Queue<(ulong Pc, State State)>(); pending.Enqueue((range.Start, initial));
        var visited = new HashSet<ulong>();
        FieldOffset? accepted = null;
        int budget = 4096, returns = 0;
        while (pending.TryDequeue(out var item))
        {
            ulong pc = item.Pc; State state = item.State;
            if (budget-- == 0 || pc < range.Start || pc >= range.End || (pc & 3) != 0) return null;
            visited.Add(pc);
            A64Instruction i = A64Decoder.Decode(image.U32(pc), pc);
            bool fallthrough = true;
            void Next(ulong target, State incoming)
            {
                if (target <= pc || target >= range.End || (target & 3) != 0) throw new InvalidOperationException();
                pending.Enqueue((target, incoming));
            }
            switch (i.Op)
            {
                case A64Op.Adr or A64Op.Adrp:
                    if (!Set(state, i.Rd, new(Kind.Address, unchecked((long)i.Target)), true)) return null;
                    break;
                case A64Op.AddImm or A64Op.SubImm:
                    Value source = state.Read(i.Rn);
                    if (i.SetFlags || source.Kind is not (Kind.Number or Kind.Address or Kind.Stack) ||
                        !Set(state, i.Rd, source with { Number = checked(source.Number + (i.Op == A64Op.AddImm ? i.Imm : -i.Imm)) }, i.Is64)) return null;
                    break;
                case A64Op.MovZ:
                    if (!Set(state, i.Rd, new(Kind.Number, i.Imm << i.Amount), i.Is64)) return null;
                    break;
                case A64Op.Orr when i.Rn == A64Instruction.Zr && i.Shift == A64Shift.Lsl && i.Amount == 0:
                    if (!Set(state, i.Rd, state.Read(i.Rm), i.Is64)) return null;
                    break;
                case A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp:
                    if (!Memory(state, i)) return null;
                    break;
                case A64Op.Bl or A64Op.Blr:
                    if (!Invoke(state, i, out bool exits)) return null;
                    if (exits) fallthrough = false;
                    break;
                case A64Op.B:
                    Next(i.Target, state); fallthrough = false;
                    break;
                case A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (state.Read(i.Rd).Kind is not (Kind.Flag or Kind.TypeObject) ||
                        i.Op is A64Op.Tbz or A64Op.Tbnz && i.Imm != 0) return null;
                    Next(i.Target, state.Copy());
                    break;
                case A64Op.Ret:
                    if (i.Word != 0xD65F03C0 || state.Regs[A64Instruction.Sp] != new Value(Kind.Stack) ||
                        state.Read(30) != new Value(Kind.ReturnAddress) || state.Assigned == null ||
                        accepted != null && (accepted.Field != state.Assigned.Field || accepted.Owner.Key != state.Assigned.Owner.Key)) return null;
                    accepted = state.Assigned; returns++; fallthrough = false;
                    break;
                case A64Op.Nop when i.Word == 0xD503201F:
                    break;
                default: return null;
            }
            if (fallthrough) Next(i.NextAddress, state);
        }
        return returns > 0 && visited.Count == (int)((range.End - range.Start) / 4) ? accepted : null;
    }
}
