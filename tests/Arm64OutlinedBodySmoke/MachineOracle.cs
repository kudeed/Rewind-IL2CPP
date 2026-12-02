using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

sealed class Host
{
    public const ulong Builder = 0x80000000, Output = 0x80000100, EntrySp = 0x90001000;
    public const ulong Flag = 0x4f8c3e1, TaskClass = 0x80002000, Runner = 0x80004000, ExceptionValue = 0x80005000;
    public const ulong InterfaceClass = 0x80001000, RunnerClass = 0x80006000, Offsets = 0x80007000;
    public const ulong Dynamic = 0x80008000, MethodInfo = 0x80009000, SlowEntry = 0x8000a000;
    public const ulong MetadataInit = 0x1f2d754, ClassInit = 0x1f2d8cc, FromException = 0x455bc58, InterfaceSlow = 0x1f4d06c;
    private readonly Dictionary<ulong, byte> _memory = [];
    public readonly List<string> Events = [];
    public Exception? ThrowFromException;
    public Host(string path, byte flag, byte ready)
    {
        Store(Flag, flag, 1);
        Store(0x4c7f398, 0x4da16b0, 8); Store(0x4da16b0, InterfaceClass, 8);
        Store(0x4c7f390, 0x4da6148, 8); Store(0x4da6148, TaskClass, 8);
        Store(TaskClass + 0xe0, ready, 4); Store(TaskClass + 0xb8, 0x80003000, 8);
        Store(0x80003010, 0xc011ec7ed, 8); Store(0x80003018, 0x1234abcd, 8);
        Store(Builder, path.StartsWith("runner") ? Runner : 0, 8);
        Store(Builder + 8, path == "exception" ? ExceptionValue : 0, 8);
        Store(Runner, RunnerClass, 8); Store(RunnerClass + 0xb0, Offsets, 8);
        int count = path == "runner-slow" ? 0 : path == "runner-loop" ? 2 : 1;
        Store(RunnerClass + 0x12e, (ulong)count, 2);
        Store(Offsets, path == "runner-loop" ? InterfaceClass + 1 : InterfaceClass, 8);
        Store(Offsets + 8, 0, 4); Store(Offsets + 16, InterfaceClass, 8); Store(Offsets + 24, 0, 4);
        Store(RunnerClass + 0x148, Dynamic, 8); Store(RunnerClass + 0x150, MethodInfo, 8);
        Store(SlowEntry, Dynamic, 8); Store(SlowEntry + 8, MethodInfo, 8);
    }
    public ulong Initial(int register) => register switch
    {
        0 => Builder, 1 => 0xf00d, 2 => Output, A64Lifter.VarSp => EntrySp, 30 => 0xdead,
        _ => 0x10000UL + (ulong)register,
    };
    public ulong Load(ulong address, int size)
    {
        ulong value = 0;
        for (int i = 0; i < size; i++) value |= (ulong)_memory.GetValueOrDefault(address + (ulong)i) << (8 * i);
        return value;
    }
    public void Store(ulong address, ulong value, int size)
    {
        for (int i = 0; i < size; i++) _memory[address + (ulong)i] = (byte)(value >> (i * 8));
    }
    public (ulong X0, ulong X1) Call(ulong target, Func<int, ulong> argument)
    {
        switch (target)
        {
            case MetadataInit:
                Events.Add("metadata:" + argument(0).ToString("x")); return (0xdead00, 0xdead01);
            case ClassInit:
                Events.Add("class:" + argument(0).ToString("x"));
                Store(argument(0) + 0xe0, 1, 4); return (0xdead10, 0xdead11);
            case FromException:
                Events.Add("exception:" + argument(0).ToString("x") + ":" + argument(1).ToString("x"));
                if (ThrowFromException != null) throw ThrowFromException;
                return (0xe7700001, 0xfedcba9876543210);
            case InterfaceSlow:
                Events.Add("slow:" + argument(0).ToString("x") + ":" + argument(1).ToString("x") + ":" + argument(2));
                return (SlowEntry, 0xdead21);
            case Dynamic:
                Events.Add("runner:" + argument(0).ToString("x") + ":" + argument(1).ToString("x"));
                return (0xa5a5a5a5a5a5a5a5, 0x8123456789abcdef);
            default: throw new Exception("Unexpected native target 0x" + target.ToString("x"));
        }
    }
}

static class NativeOracle
{
    public static void Run(NativeImage image, Host state)
    {
        ulong[] registers = Enumerable.Range(0, 33).Select(state.Initial).ToArray();
        registers[A64Instruction.Sp] = Host.EntrySp;
        bool zero = false;
        ulong Read(byte r, bool wide = true) => r == A64Instruction.Zr ? 0 : registers[r] & (wide ? ulong.MaxValue : uint.MaxValue);
        void Write(byte r, ulong value, bool wide = true) { if (r != A64Instruction.Zr) registers[r] = value & (wide ? ulong.MaxValue : uint.MaxValue); }
        ulong pc = Context.Caller;
        for (int steps = 0; steps < 1000; steps++)
        {
            if (pc == 0xdead) return;
            A64Instruction i = A64Decoder.Decode(image.U32(pc), pc);
            ulong next = pc + 4;
            void Flags(ulong result) { if (i.SetFlags) zero = (result & (i.Is64 ? ulong.MaxValue : uint.MaxValue)) == 0; }
            switch (i.Op)
            {
                case A64Op.Adr or A64Op.Adrp: Write(i.Rd, i.Target); break;
                case A64Op.MovZ: Write(i.Rd, (ulong)i.Imm << i.Amount, i.Is64); break;
                case A64Op.Orr: Write(i.Rd, Read(i.Rn, i.Is64) | Read(i.Rm, i.Is64) << i.Amount, i.Is64); break;
                case A64Op.AddImm or A64Op.SubImm:
                {
                    ulong value = i.Op == A64Op.AddImm ? Read(i.Rn, i.Is64) + (ulong)i.Imm : Read(i.Rn, i.Is64) - (ulong)i.Imm;
                    Write(i.Rd, value, i.Is64); Flags(value); break;
                }
                case A64Op.SubReg:
                {
                    ulong value = Read(i.Rn, i.Is64) - (Read(i.Rm, i.Is64) << i.Amount);
                    Write(i.Rd, value, i.Is64); Flags(value); break;
                }
                case A64Op.AddExt:
                {
                    ulong operand = i.Extend == A64Extend.Sxtw ? unchecked((ulong)(long)(int)Read(i.Rm, false)) :
                        i.Extend == A64Extend.Uxtw ? Read(i.Rm, false) : Read(i.Rm);
                    Write(i.Rd, Read(i.Rn) + (operand << i.Amount), i.Is64); break;
                }
                case A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp:
                {
                    ulong old = Read(i.Rn), address = i.Mode == A64Mode.PostIndex ? old : unchecked(old + (ulong)i.Imm);
                    if (i.Mode == A64Mode.RegOffset) throw new Exception("Unexpected indexed memory in bounded native fixture.");
                    bool load = i.Op is A64Op.Ldr or A64Op.Ldp, pair = i.Op is A64Op.Ldp or A64Op.Stp;
                    if (load)
                    {
                        ulong a = state.Load(address, i.Size), b = pair ? state.Load(address + i.Size, i.Size) : 0;
                        if (i.Signed && i.Size == 4) a = unchecked((ulong)(long)(int)a);
                        Write(i.Rd, a, i.Is64);
                        if (pair) Write(i.Ra, b, i.Is64);
                    }
                    else
                    {
                        ulong a = Read(i.Rd), b = Read(i.Ra);
                        state.Store(address, a, i.Size);
                        if (pair) state.Store(address + i.Size, b, i.Size);
                    }
                    if (i.Mode is A64Mode.PreIndex or A64Mode.PostIndex) Write(i.Rn, unchecked(old + (ulong)i.Imm));
                    break;
                }
                case A64Op.Cbz: if (Read(i.Rd, i.Is64) == 0) next = i.Target; break;
                case A64Op.Cbnz: if (Read(i.Rd, i.Is64) != 0) next = i.Target; break;
                case A64Op.Tbz: if ((Read(i.Rd) & (1UL << (int)i.Imm)) == 0) next = i.Target; break;
                case A64Op.Tbnz: if ((Read(i.Rd) & (1UL << (int)i.Imm)) != 0) next = i.Target; break;
                case A64Op.BCond:
                    if (i.Cond > 1) throw new Exception("Unexpected native condition.");
                    if (i.Cond == 0 ? zero : !zero) next = i.Target;
                    break;
                case A64Op.B: next = i.Target; break;
                case A64Op.Bl or A64Op.Blr:
                {
                    ulong target = i.Op == A64Op.Bl ? i.Target : Read(i.Rn);
                    registers[30] = next;
                    if (target == Context.Outline) { next = target; break; }
                    var result = state.Call(target, r => registers[r]);
                    for (int r = 0; r <= 18; r++) registers[r] = 0xdddd0000UL + (ulong)r;
                    registers[0] = result.X0; registers[1] = result.X1;
                    break;
                }
                case A64Op.Ret: next = Read(i.Rn); break;
                case A64Op.Nop: break;
                default: throw new Exception("Unhandled native oracle instruction " + i.Op);
            }
            pc = next;
        }
        throw new Exception("Native oracle did not terminate.");
    }
}

static class IrOracle
{
    public static void Run(Function function, Host state)
    {
        var values = new Dictionary<Node, ulong>();
        var results = new Dictionary<Node, (ulong X0, ulong X1)>();
        ulong Value(Node n)
        {
            if (values.TryGetValue(n, out ulong v)) return v;
            if (n.Op == Op.Const) return n.UImm;
            if (n.Op == Op.Param) return state.Initial((int)n.Imm) & n.Type.Mask();
            if (n.Op == Op.Undef) return 0;
            throw new Exception("IR used a value before execution: " + n.Op + "/" + n.Id);
        }
        long Signed(Node n)
        {
            ulong value = Value(n); int bits = n.Type.Bits();
            return bits == 64 ? unchecked((long)value) : unchecked((long)((value ^ (1UL << (bits - 1))) - (1UL << (bits - 1))));
        }
        ulong Execute(Node n)
        {
            ulong A(int i) => Value(n.In[i]);
            if (n.Op == Op.Load) return state.Load(A(0), n.Type.Bytes());
            if (n.Op == Op.Store) { state.Store(A(0), A(1), n.In[1].Type.Bytes()); return 0; }
            if (n.Op == Op.Call)
            {
                CallInfo call = (CallInfo)n.Aux!;
                ulong Argument(int register)
                {
                    int index = call.Slots.FindIndex(s => s.Kind == ArgSlotKind.IntReg && s.Index == register);
                    if (index < 0) throw new Exception("Missing captured argument x" + register);
                    return A(index);
                }
                ulong target = call.Indirect ? A(call.Slots.FindIndex(s => s.Kind == ArgSlotKind.Target)) : call.Target;
                results[n] = state.Call(target, Argument);
                return 0;
            }
            if (n.Op == Op.Proj)
            {
                var r = results[n.In[0]];
                return n.Imm == CallResult.IntReturn ? r.X0 : n.Imm == CallResult.IntReturn2 ? r.X1 : 0;
            }
            return n.Op switch
            {
                Op.Const => n.UImm, Op.Param => state.Initial((int)n.Imm), Op.Undef or Op.Flags => 0,
                Op.Trunc or Op.ZExt or Op.BitsToF or Op.FToBits => A(0),
                Op.SExt => unchecked((ulong)Signed(n.In[0])),
                Op.Add => unchecked(A(0) + A(1)), Op.Sub => unchecked(A(0) - A(1)),
                Op.And => A(0) & A(1), Op.Or => A(0) | A(1), Op.Xor => A(0) ^ A(1),
                Op.Neg => unchecked(0UL - A(0)), Op.Not => ~A(0),
                Op.Shl => A(0) << (int)A(1), Op.ShrU => A(0) >> (int)A(1),
                Op.ShrS => unchecked((ulong)(Signed(n.In[0]) >> (int)A(1))),
                Op.Concat => A(0) << 32 | A(1),
                Op.CmpEq => A(0) == A(1) ? 1UL : 0, Op.CmpNe => A(0) != A(1) ? 1UL : 0,
                Op.CmpLtS => Signed(n.In[0]) < Signed(n.In[1]) ? 1UL : 0,
                Op.CmpLeS => Signed(n.In[0]) <= Signed(n.In[1]) ? 1UL : 0,
                Op.CmpLtU => A(0) < A(1) ? 1UL : 0, Op.CmpLeU => A(0) <= A(1) ? 1UL : 0,
                Op.Select => A(0) != 0 ? A(1) : A(2),
                _ => throw new Exception("Unhandled IR oracle operation " + n.Op),
            };
        }
        Block block = function.Entry; Block? previous = null;
        for (int steps = 0; steps < 1000; steps++)
        {
            int predecessor = previous == null ? -1 : block.Preds.IndexOf(previous);
            var phiValues = block.Phis.Where(p => !p.Dead).Select(p =>
                (Node: p, Value: predecessor >= 0 ? Value(p.In[predecessor]) : throw new Exception("Unexpected entry phi."))).ToArray();
            foreach (var pair in phiValues) values[pair.Node] = pair.Value;
            foreach (Node n in block.Nodes.Where(n => !n.Dead && !n.IsTerminator))
                values[n] = Execute(n) & n.Type.Mask();
            Node end = block.Terminator ?? throw new Exception("Missing IR terminator.");
            if (end.Op == Op.Return) return;
            int edge = end.Op switch
            {
                Op.Jump => 0,
                Op.Branch => Value(end.In[0]) != 0 ? 0 : 1,
                _ => throw new Exception("Unexpected IR exit " + end.Op),
            };
            previous = block; block = block.Succs[edge];
        }
        throw new Exception("IR oracle did not terminate.");
    }
}
