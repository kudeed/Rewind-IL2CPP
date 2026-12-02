using System.Buffers.Binary;
using System.Text.Json;
using System.Text.Json.Serialization;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

if (args.Length != 1) throw new ArgumentException("Expected full-state ARM64 oracle cases");
var cases = JsonSerializer.Deserialize<Case[]>(File.ReadAllText(args[0])) ?? throw new InvalidDataException("Missing cases");
int passed = 0;
foreach (var test in cases)
{
    if (test.Fpcr != 0) throw new InvalidDataException("Only explicit FPCR=0 is modeled");
    var fn = new A64Lifter(new Context(new CodeImage(test.Word))).Lift(0x1000);
    if (fn.Problems.Count != 0 || fn.Blocks.Count != 1) throw new Exception(test.Name + ": " + string.Join(";", fn.Problems));
    var memory = new Dictionary<ulong, byte>();
    for (int j = 0; j < test.Memory.Length; j++) memory[0x6000UL + (ulong)j] = test.Memory[j];
    for (int j = 0; j < 520; j++) memory[0x3000UL + (ulong)j] = 0;
    ulong Read(ulong address, int size)
    {
        ulong value = 0;
        for (int j = 0; j < size; j++) value |= (ulong)(memory.TryGetValue(address + (ulong)j, out byte b) ? b : throw new Exception("Unmodeled read")) << (8 * j);
        return value;
    }
    void Write(ulong address, ulong value, int size)
    {
        for (int j = 0; j < size; j++)
        {
            if (!memory.ContainsKey(address + (ulong)j)) throw new Exception("Unmodeled write");
            memory[address + (ulong)j] = (byte)(value >> (8 * j));
        }
    }
    var cache = new Dictionary<Node, ulong>();
    ulong Eval(Node n)
    {
        if (cache.TryGetValue(n, out ulong held)) return held;
        ulong A(int j) => Eval(n.In[j]);
        double F(Node x) => x.Type == VT.F32 ? BitConverter.Int32BitsToSingle(unchecked((int)Eval(x))) : BitConverter.Int64BitsToDouble(unchecked((long)Eval(x)));
        ulong Bits(double x) => n.Type == VT.F32 ? unchecked((uint)BitConverter.SingleToInt32Bits((float)x)) : unchecked((ulong)BitConverter.DoubleToInt64Bits(x));
        ulong Param(int index) => index < A64Lifter.VarV ? test.Gp[index] : (test.Vectors[(index - A64Lifter.VarV) / 2] >> (((index - A64Lifter.VarV) % 2) * 32)) & 0xffffffff;
        ulong value = n.Op switch
        {
            Op.Const => n.UImm, Op.Param => Param((int)n.Imm),
            Op.Trunc or Op.ZExt or Op.FToBits or Op.BitsToF => A(0),
            Op.Concat => A(0) << 32 | A(1), Op.Add => unchecked(A(0) + A(1)), Op.Sub => unchecked(A(0) - A(1)),
            Op.And => A(0) & A(1), Op.Or => A(0) | A(1), Op.Xor => A(0) ^ A(1), Op.Not => ~A(0),
            Op.Shl => A(0) << (int)A(1), Op.ShrU => A(0) >> (int)A(1),
            Op.Select => A(0) != 0 ? A(1) : A(2),
            Op.FCmpEq => F(n.In[0]) == F(n.In[1]) ? 1UL : 0UL,
            Op.FCmpLt => F(n.In[0]) < F(n.In[1]) ? 1UL : 0UL,
            Op.FCmpLe => F(n.In[0]) <= F(n.In[1]) ? 1UL : 0UL,
            Op.FAbs => A(0) & (n.Type == VT.F32 ? 0x7fffffffUL : 0x7fffffffffffffffUL),
            Op.FExt => Bits(F(n.In[0])), Op.Load => Read(A(0), n.Type.Bytes()),
            Op.FMul => Bits(F(n.In[0]) * F(n.In[1])),
            Op.FToSInt => n.Type == VT.I32 ? unchecked((uint)(int)F(n.In[0])) : unchecked((ulong)(long)F(n.In[0])),
            Op.FToUInt => n.Type == VT.I32 ? unchecked((uint)F(n.In[0])) : unchecked((ulong)F(n.In[0])),
            _ => throw new Exception("Unmodeled SSA operation: " + n.Op)
        };
        value &= n.Type.Mask(); cache[n] = value; return value;
    }
    foreach (var n in fn.Blocks[0].Nodes.Where(n => !n.Dead))
    {
        if (n.Op == Op.Load) Eval(n);
        else if (n.Op == Op.Store) Write(Eval(n.In[0]), Eval(n.In[1]), n.In[1].Type.Bytes());
    }
    for (int j = 0; j < 64; j++)
        if (Read(0x3000UL + (ulong)(j * 8), 8) != test.ExpectedVectors[j]) throw new Exception(test.Name + ": vector state differs at half " + j);
    if (Read(0x3200, 8) != test.ExpectedBase) throw new Exception(test.Name + ": post-index differs");
    for (int j = 0; j < test.ExpectedMemory.Length; j++)
        if (Read(0x6000UL + (ulong)j, 1) != test.ExpectedMemory[j]) throw new Exception(test.Name + ": memory differs at byte " + j);
    passed++;
}
Console.WriteLine("REQUIRED_SIMD_FULL_STATE_PASS cases=" + passed + " all32Q-registers memory post-index aliasing wraparound FPCR0");
foreach (uint reserved in new uint[] { 0x1e180009, 0x1e190009, 0x1e98f809, 0x1ed8f809 })
{
    var rejected = new A64Lifter(new Context(new CodeImage(reserved))).Lift(0x1000);
    if (rejected.Problems.Count == 0) throw new Exception("Reserved or unsupported fixed conversion accepted: " + reserved.ToString("x8"));
}
Console.WriteLine("FIXED_POINT_CONVERSION_REFUSAL_PASS reserved-scale reserved-precision unsupported-half");
sealed record Case(string Name, uint Word, ulong[] Gp, ulong[] Vectors, byte[] Memory, ulong[] ExpectedVectors, byte[] ExpectedMemory, ulong ExpectedBase, [property: JsonRequired] uint Fpcr);
sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public CodeImage(uint instruction)
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[140];
        BinaryPrimitives.WriteUInt32LittleEndian(Memory, instruction);
        for (int j = 0; j < 32; j++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(4 + j * 4), 0x3d800000u | (uint)(j << 10) | (27u << 5) | (uint)j);
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(132), 0xf9000000u | (64u << 10) | (27u << 5) | 9u);
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(136), 0xd65f03c0);
        Sections.Add(new ImageSection(".text", 0x1000, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
sealed class Context(NativeImage image) : ILiftContext
{
    public NativeImage Image => image;
    public bool IsFunctionStart(ulong address) => address == 0x1000;
    public ulong NextFunctionStart(ulong address) => 0x108c;
    public bool IsNoReturn(ulong address) => false;
    public CallShape? ShapeOf(ulong address) => null;
}
