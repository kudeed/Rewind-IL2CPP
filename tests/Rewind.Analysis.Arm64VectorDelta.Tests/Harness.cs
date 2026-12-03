using System.Buffers.Binary;
using System.Numerics;
using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
    private static ulong Mask(int bits) => bits == 64 ? ulong.MaxValue : (1UL << bits) - 1;
    private static long Signed(ulong value, int bits) => bits == 64 ? unchecked((long)value) : unchecked((long)((value & Mask(bits)) ^ (1UL << (bits - 1))) - (1L << (bits - 1)));
    private static ulong FBits(double value, int bytes) => bytes == 4 ? BitConverter.SingleToUInt32Bits((float)value) : BitConverter.DoubleToUInt64Bits(value);
    private static double FValue(ulong bits, int bytes) => bytes == 4 ? BitConverter.UInt32BitsToSingle((uint)bits) : BitConverter.UInt64BitsToDouble(bits);
    private static int FBytes(VT type) => type == VT.F32 ? 4 : type == VT.F64 ? 8 : throw new InvalidOperationException("Expected float IR.");

    private static byte[] Pack(int bytes, params ulong[] values)
    {
        var result = new byte[16];
        for (int k = 0; k < values.Length; k++)
            for (int b = 0; b < bytes; b++) result[k * bytes + b] = (byte)(values[k] >> (8 * b));
        return result;
    }
    private static ulong[] Elements(byte[] value, int bytes) => Enumerable.Range(0, 16 / bytes)
        .Select(k => Enumerable.Range(0, bytes).Aggregate(0UL, (v, b) => v | ((ulong)value[k * bytes + b] << (8 * b)))).ToArray();
    private static byte[] Bytes(Evaluator eval, Node[] nodes) => Pack(4, eval.Lanes(nodes).Select(x => (ulong)x).ToArray());
    private static void Result(Fixture fixture, int rd, byte[] expected, string label)
    {
        Check(fixture.Function.Problems.Count == 0 && fixture.Lifter.UnsupportedCounts.Count == 0, label + ": unexpected lifting diagnostic");
        var eval = fixture.Evaluate(); byte[] actual = Bytes(eval, fixture.Lanes(rd));
        Check(actual.SequenceEqual(expected), label + ": expected " + Convert.ToHexString(expected) + ", got " + Convert.ToHexString(actual));
        eval.AtMostOnce(label);
    }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0; Memory = new byte[0x2000];
            Sections.Add(new ImageSection("fixture", 0x1000, 0x100, SectionFlags.Read | SectionFlags.Execute));
        }
    }

    private sealed class Context : ILiftContext
    {
        public NativeImage Image { get; } = new Image();
        public bool IsFunctionStart(ulong address) => address == 0x1000;
        public ulong NextFunctionStart(ulong address) => address < 0x1100 ? 0x1100UL : 0;
        public bool IsNoReturn(ulong address) => false;
        public CallShape? ShapeOf(ulong address) => null;
    }

    private sealed class Fixture
    {
        public readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000 };
        public readonly Block Block = new() { Start = 0x1000 };
        public readonly IrBuilder Builder;
        public readonly SsaBuilder Ssa;
        public readonly A64Lifter Lifter = new(new Context());
        public readonly Dictionary<ulong, ulong> Memory = [];
        private ulong nextInput = 0x100000;
        private ulong nextInstruction = 0x1000;
        private static readonly MethodInfo Lift = typeof(A64Lifter).GetMethod("LiftInstruction", All)!;

        public Fixture()
        {
            Function.Blocks.Add(Block); Builder = new IrBuilder(Function) { Current = Block };
            Ssa = new SsaBuilder(Function, (VT[])typeof(A64Lifter).GetField("VarTypes", All)!.GetValue(null)!);
            Ssa.Seal(Block);
            for (int register = 0; register < 32; register++) Poison(register);
            Set(Lifter, "_fn", Function); Set(Lifter, "_b", Builder); Set(Lifter, "_ssa", Ssa); Set(Lifter, "_block", Block);
        }

        public Node Input(VT type, ulong bits)
        {
            ulong address = nextInput; nextInput += 16; Memory[address] = bits;
            return Builder.Raw(Op.Load, type, Builder.Const(VT.I64, unchecked((long)address)));
        }

        public void Gpr(int register, ulong value) => Ssa.Write(register, Block, Input(VT.I64, value));
        public void GprConstant(int register, ulong value) => Ssa.Write(register, Block, Builder.Const(VT.I64, unchecked((long)value)));
        public void Poison(int register)
        {
            for (int lane = 0; lane < 4; lane++) Ssa.Write(A64Lifter.VarV + 4 * register + lane, Block, Builder.Const(VT.I32, 0xA5C3E79B));
        }

        public void Fp(int register, int bytes, ulong bits, bool effect = true)
        {
            Node value = effect ? Input(bytes == 4 ? VT.I32 : VT.I64, bits) : Builder.Const(bytes == 4 ? VT.I32 : VT.I64, unchecked((long)bits));
            WriteElement(register, bytes, 0, value);
        }

        public void Vector(int register, int bytes, ulong[] values) => Bytes(register, Pack(bytes, values));
        public void Bytes(int register, byte[] values)
        {
            for (int lane = 0; lane < 4; lane++)
                Ssa.Write(A64Lifter.VarV + register * 4 + lane, Block,
                    Input(VT.I32, BinaryPrimitives.ReadUInt32LittleEndian(values.AsSpan(lane * 4, 4))));
        }

        private void WriteElement(int register, int bytes, int element, Node value)
        {
            int at = A64Lifter.VarV + register * 4 + element * bytes / 4;
            Ssa.Write(at, Block, Builder.Trunc(value, VT.I32));
            if (bytes == 8) Ssa.Write(at + 1, Block, Builder.Trunc(Builder.Shift(Op.ShrU, value, Builder.Const(VT.I8, 32)), VT.I32));
        }

        public void Execute(uint word)
        {
            A64Instruction instruction = A64Decoder.Decode(word, nextInstruction);
            Builder.CurrentAddr = nextInstruction; nextInstruction += 4;
            try { Lift.Invoke(Lifter, [instruction]); }
            catch (TargetInvocationException e) when (e.InnerException != null) { System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw(); }
        }

        public Node Register(int register) => Ssa.Read(register, Block);
        public Node[] Lanes(int register) => Enumerable.Range(0, 4).Select(k => Ssa.Read(A64Lifter.VarV + 4 * register + k, Block)).ToArray();
        public Evaluator Evaluate() => new(Memory);
    }

    private static void Set(object instance, string name, object value) => instance.GetType().GetField(name, All)!.SetValue(instance, value);

    // Only observed results are interpreted. The SSA cache evaluates each input load once even when guards,
    // conversion and subsequent CSELs all refer to it. Raw float-to-integer conversion deliberately REJECTS
    // NaN/Infinity/out-of-range input: a broken guard cannot accidentally pass through the host CLR's cast.
    private sealed class Evaluator(Dictionary<ulong, ulong> memory)
    {
        private readonly Dictionary<Node, ulong> cache = [];
        public readonly Dictionary<ulong, int> Reads = [];
        public ulong Value(Node node)
        {
            if (cache.TryGetValue(node, out ulong existing)) return existing;
            ulong A() => Value(node.In[0]);
            ulong B() => Value(node.In[1]);
            double FA() => FValue(A(), FBytes(node.In[0].Type));
            double FB() => FValue(B(), FBytes(node.In[1].Type));
            ulong Bool(bool value) => value ? 1UL : 0;
            ulong Float(double value) => FBits(value, FBytes(node.Type));
            ulong result = node.Op switch
            {
                Op.Const => unchecked((ulong)node.Imm),
                Op.Load => Read(A()),
                Op.Select => Value(node.In[A() != 0 ? 1 : 2]),
                Op.ZExt or Op.Trunc or Op.BitsToF or Op.FToBits => A(),
                Op.SExt => unchecked((ulong)Signed(A(), node.In[0].Type.Bits())),
                Op.Concat => ((A() & uint.MaxValue) << 32) | (B() & uint.MaxValue),
                Op.Add => unchecked(A() + B()), Op.Sub => unchecked(A() - B()), Op.Mul => unchecked(A() * B()),
                Op.And => A() & B(), Op.Or => A() | B(), Op.Xor => A() ^ B(), Op.Not => ~A(), Op.Neg => unchecked(0UL - A()),
                Op.Shl => A() << (int)(B() & (node.Type.Bits() == 64 ? 63UL : 31UL)),
                Op.ShrU => A() >> (int)(B() & (node.Type.Bits() == 64 ? 63UL : 31UL)),
                Op.ShrS => unchecked((ulong)(Signed(A(), node.In[0].Type.Bits()) >> (int)(B() & (node.Type.Bits() == 64 ? 63UL : 31UL)))),
                Op.CmpEq => Bool(A() == B()), Op.CmpNe => Bool(A() != B()),
                Op.CmpLtU => Bool(A() < B()), Op.CmpLeU => Bool(A() <= B()),
                Op.CmpLtS => Bool(Signed(A(), node.In[0].Type.Bits()) < Signed(B(), node.In[1].Type.Bits())),
                Op.CmpLeS => Bool(Signed(A(), node.In[0].Type.Bits()) <= Signed(B(), node.In[1].Type.Bits())),
                Op.FCmpEq => Bool(FA() == FB()), Op.FCmpLt => Bool(FA() < FB()), Op.FCmpLe => Bool(FA() <= FB()),
                Op.FCmpUnord => Bool(double.IsNaN(FA()) || double.IsNaN(FB())),
                Op.FNeg => A() ^ (1UL << (node.Type.Bits() - 1)),
                Op.FAbs => A() & ~(1UL << (node.Type.Bits() - 1)),
                Op.FAdd => Float(FA() + FB()), Op.FSub => Float(FA() - FB()),
                Op.FMul => Float(FA() * FB()), Op.FDiv => Float(FA() / FB()),
                Op.FExt or Op.FTrunc => Float(FA()),
                Op.SIntToF => node.Type == VT.F32
                    ? BitConverter.SingleToUInt32Bits((float)Signed(A(), node.In[0].Type.Bits()))
                    : BitConverter.DoubleToUInt64Bits((double)Signed(A(), node.In[0].Type.Bits())),
                Op.UIntToF => node.Type == VT.F32 ? BitConverter.SingleToUInt32Bits((float)A()) : BitConverter.DoubleToUInt64Bits((double)A()),
                Op.Call when node.Aux is CallInfo { Intrinsic: "math.Floor" } => Float(Math.Floor(FA())),
                Op.FToSInt => RawInteger(FA(), node.Type.Bits(), true),
                Op.FToUInt => RawInteger(FA(), node.Type.Bits(), false),
                _ => throw new NotSupportedException("Observed unsupported IR: " + node.Op + " at 0x" + node.Addr.ToString("X"))
            };
            result &= node.Type.Mask(); cache[node] = result;
            return result;
        }

        private ulong Read(ulong address)
        {
            Reads[address] = Reads.GetValueOrDefault(address) + 1;
            return memory.TryGetValue(address, out ulong bits) ? bits : throw new InvalidOperationException("Unexpected read address.");
        }

        public void AtMostOnce(string label) => Check(Reads.Values.All(n => n == 1), label + ": shared SSA input was evaluated repeatedly");
        public uint[] Lanes(Node[] nodes) => nodes.Select(n => (uint)Value(n)).ToArray();
    }

    private static ulong RawInteger(double value, int bits, bool signed)
    {
        if (!double.IsFinite(value)) throw new InvalidOperationException("An unguarded nonfinite input reached raw IR conversion.");
        BigInteger n = new(value), lo = signed ? -(BigInteger.One << (bits - 1)) : BigInteger.Zero;
        BigInteger hi = (BigInteger.One << (signed ? bits - 1 : bits)) - 1;
        if (n < lo || n > hi) throw new InvalidOperationException("An unguarded overflow reached raw IR conversion.");
        return (ulong)(n & ((BigInteger.One << bits) - 1));
    }

}
