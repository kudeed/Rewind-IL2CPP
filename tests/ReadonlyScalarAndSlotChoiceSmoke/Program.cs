using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;

static void Check(bool pass, string label) { if (!pass) throw new Exception(label); }
int positive = 0, negative = 0;
void Yes(bool pass, string label) { Check(pass, label); positive++; }
void No(bool pass, string label) { Check(!pass, label); negative++; }
Node C(ulong value, VT type = VT.I64) => new() { Op = Op.Const, Type = type, Imm = unchecked((long)value) };
Node N(Op op, VT type, params Node[] inputs) => new() { Op = op, Type = type, In = inputs };
Node predicate = N(Op.CmpEq, VT.I1, N(Op.Param, VT.I32), C(2, VT.I32));
Node boolean = N(Op.ZExt, VT.I64, N(Op.ZExt, VT.I32, predicate));
Yes(ReadonlyScalarLoad.IsZeroOneIndex(boolean), "cset with two zero extensions");
Yes(ReadonlyScalarLoad.IsZeroOneIndex(predicate), "native predicate");
No(ReadonlyScalarLoad.IsZeroOneIndex(N(Op.SExt, VT.I64, predicate)), "csetm is 0 or -1");
No(ReadonlyScalarLoad.IsZeroOneIndex(N(Op.ZExt, VT.I64, N(Op.Param, VT.I32))), "unknown index");
Yes(ReadonlyScalarLoad.IsZeroOneIndex(N(Op.Trunc, VT.I1, N(Op.Param, VT.I64))), "I1 truncation is still Boolean");
No(ReadonlyScalarLoad.IsZeroOneIndex(N(Op.ZExt, VT.I32, N(Op.Param, VT.I64))), "malformed narrowing zext");
Yes(ReadonlyScalarLoad.TryAddress(N(Op.Add, VT.I64, C(0x1000), C(4)), n => n, out ulong address) &&
    address == 0x1004, "SSA constant address");
Yes(ReadonlyScalarLoad.TryAddress(N(Op.Sub, VT.I64, C(0x1008), C(4)), n => n, out address) &&
    address == 0x1004, "SSA subtract address");
No(ReadonlyScalarLoad.TryAddress(N(Op.Add, VT.I32, C(0x1000, VT.I32), C(4, VT.I32)), n => n, out _), "narrow arithmetic");
No(ReadonlyScalarLoad.TryAddress(N(Op.Add, VT.I64, C(0x1000), N(Op.Param, VT.I64)), n => n, out _), "runtime address");
Node cycle = N(Op.Add, VT.I64, C(0x1000), C(4)); cycle.In[1] = cycle;
No(ReadonlyScalarLoad.TryAddress(cycle, n => n, out _), "address cycle");

var image = new ScalarImage();
uint[] raw32 = [0u, 0x80000000u, 0x7FC12345u, 0xFFC00123u, 0x7F800000u, 0xFF800000u, 0x3F800000u];
foreach (uint bits in raw32)
{
    image.Put32(0x1000, bits);
    Yes(ReadonlyScalarLoad.TryRead(image, 0x1000, 4, out long read) && (uint)read == bits, "float raw bits " + bits.ToString("X8"));
}
image.Put64(0x1000, 0xFFF8123456789ABCUL);
Yes(ReadonlyScalarLoad.TryRead(image, 0x1000, 8, out long read64) &&
    unchecked((ulong)read64) == 0xFFF8123456789ABCUL, "double NaN payload bits");
image.Put64(0x1000, 0x8000000000000000UL);
Yes(ReadonlyScalarLoad.TryRead(image, 0x1000, 8, out read64) &&
    unchecked((ulong)read64) == 0x8000000000000000UL, "double negative zero");
foreach (var test in new (string Name, ScalarImage Image, ulong Address, int Size)[] {
    ("unmapped", image, 0x3000, 4),
    ("overflow", image, ulong.MaxValue - 1, 4),
    ("cross section", image, 0x10FE, 4),
    ("mutable", new ScalarImage(SectionFlags.Read | SectionFlags.Write), 0x1000, 4),
    ("executable", new ScalarImage(SectionFlags.Read | SectionFlags.Execute), 0x1000, 4),
    ("zero fill", new ScalarImage(SectionFlags.Read | SectionFlags.ZeroFill), 0x1000, 4),
    ("not readable", new ScalarImage(SectionFlags.None), 0x1000, 4),
    ("partial RELRO", new ScalarImage(SectionFlags.Read | SectionFlags.Write, 0x1003), 0x1000, 4),
    ("unsupported size", image, 0x1000, 16),
})
    No(ReadonlyScalarLoad.TryRead(test.Image, test.Address, test.Size, out _), test.Name);
var relro = new ScalarImage(SectionFlags.Read | SectionFlags.Write, 0x1100);
relro.Put64(0x1000, 0x123456789ABCDEF0UL);
Yes(ReadonlyScalarLoad.TryRead(relro, 0x1000, 8, out read64) &&
    unchecked((ulong)read64) == 0x123456789ABCDEF0UL, "loader-relocated RELRO bits");
relro.ImportSlots[0x1000] = "import";
No(ReadonlyScalarLoad.TryRead(relro, 0x1000, 8, out _), "import start");
No(ReadonlyScalarLoad.TryRead(relro, 0x1004, 4, out _), "import interior");
var nearImport = new ScalarImage();
nearImport.ImportSlots[0x1004] = "later import";
No(ReadonlyScalarLoad.TryRead(nearImport, 0x1000, 8, out _), "overlapping later import");

Node Phi(params Node[] inputs)
{
    var block = new Block();
    foreach (Node _ in inputs) block.Preds.Add(new Block());
    Node node = N(Op.Phi, inputs.Length == 0 ? VT.I64 : inputs[0].Type, inputs);
    node.Block = block; block.Phis.Add(node); return node;
}
bool Known(ulong slot) => slot is >= 0x2000 and < 0x4000 && (slot & 7) == 0;
bool Proven(Node node) => MetadataSlotChoice.IsProven(node, n => n, Known);
foreach (int count in new[] { 2, 16, 128 })
    Yes(Proven(Phi(Enumerable.Range(0, count).Select(i => C(0x2000UL + (uint)i * 8)).ToArray())), "metadata switch " + count);
No(Proven(Phi(Enumerable.Range(0, 129).Select(i => C(0x2000UL + (uint)i * 8)).ToArray())), "metadata fan-in bound");
No(Proven(Phi(C(0x2000), C(0x5000))), "unknown metadata slot");
No(Proven(Phi(C(0x2000), N(Op.Param, VT.I64))), "runtime slot address");
Node invalid = Phi(C(0x2000), C(0x2008)); invalid.Block!.Preds.Clear();
No(Proven(invalid), "predecessor arity mismatch");
invalid = Phi(C(0x2000), C(0x2008)); invalid.In[1] = C(0x2008, VT.I32);
No(Proven(invalid), "mixed-width phi");
invalid = Phi(C(0x2000), C(0x2008)); invalid.In[1] = invalid;
No(Proven(invalid), "metadata choice cycle");
Node chain = C(0x2000);
for (int i = 0; i < MetadataSlotChoice.MaxDepth + 1; i++) chain = Phi(chain, C(0x2008));
No(Proven(chain), "metadata depth bound");
Node wide = Phi(Enumerable.Range(0, 16).Select(i =>
    Phi(Enumerable.Range(0, 32).Select(j => C(0x2000UL + (uint)j * 8)).ToArray())).ToArray());
No(Proven(wide), "metadata work bound");
var narrow = Phi(C(0x2000, VT.I32), C(0x2008, VT.I32));
Yes(Proven(N(Op.ZExt, VT.I64, narrow)), "address-preserving widening");
Node high = Phi(C(0xF0000000, VT.I32), C(0xF0000008, VT.I32));
Yes(MetadataSlotChoice.IsProven(N(Op.ZExt, VT.I64, high), n => n, _ => true), "zero extension high address");
No(MetadataSlotChoice.IsProven(N(Op.SExt, VT.I64, high), n => n, _ => true), "sign-changing slot extension");
Node shared = Phi(C(0x2000), C(0x2008));
Yes(Proven(Phi(Enumerable.Repeat(shared, 128).ToArray())), "shared DAG remains bounded");

void Integration(uint falseBits, uint trueBits, bool signed = false, bool mutable = false, bool direct = false)
{
    var source = new ReadonlyFixture();
    NativeImage native = source.Model.Image;
    var memory = new byte[0x100];
    BinaryPrimitives.WriteUInt32LittleEndian(memory, falseBits);
    BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(4), trueBits);
    const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
    typeof(NativeImage).GetField("Memory", flags)!.SetValue(native, memory);
    typeof(NativeImage).GetField("MemoryBase", flags)!.SetValue(native, 0x1000UL);
    native.Sections.Clear();
    native.Sections.Add(new ImageSection(".rodata", 0x1000, 0x100,
        SectionFlags.Read | (mutable ? SectionFlags.Write : SectionFlags.None)));
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block(); fn.Blocks.Add(block);
    Node selector = fn.NewNode(Op.Param, VT.I32, null); fn.Params[0] = selector;
    Node Put(Op op, VT type, params Node[] inputs)
    {
        Node n = fn.NewNode(op, type, block, inputs); n.Addr = 0x9000;
        block.Nodes.Add(n); return n;
    }
    Node condition = Put(Op.CmpEq, VT.I1, selector, C(2, VT.I32));
    Node index = Put(signed ? Op.SExt : Op.ZExt, VT.I64, condition);
    Node offset = Put(Op.Shl, VT.I64, index, C(2));
    Node at = direct ? Put(Op.Add, VT.I64, C(0x0FF0), C(0x14)) : Put(Op.Add, VT.I64, C(0x1000), offset);
    Node load = Put(Op.Load, VT.I32, at);
    Node ret = Put(Op.Return, VT.None, load);
    new Normalizer(source.Analysis).Run(fn);
    if (signed || mutable)
    {
        Check(fn.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Load && !n.Dead), "unsafe table folded");
        negative++; return;
    }
    Check(!fn.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Load && !n.Dead), "read-only load not folded");
    ulong Eval(Node node, uint input) => node.Op switch {
        Op.Const => node.UImm,
        Op.Param => input,
        Op.ZExt => Eval(node.In[0], input),
        Op.CmpEq => Eval(node.In[0], input) == Eval(node.In[1], input) ? 1UL : 0UL,
        Op.Select => Eval(node.In[Eval(node.In[0], input) != 0 ? 1 : 2], input),
        _ => throw new Exception("unexpected normalized value " + node.Op)
    };
    Node returned = fn.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Return).In[0];
    Check(Eval(returned, 0) == (direct ? trueBits : falseBits) &&
        Eval(returned, 2) == trueBits, "normalizer changed scalar bits");
    positive++;
}
Integration(0x80000000, 0x7FC12345);
Integration(0x7F800000, 0xFF800000);
Integration(0x3F000000, 0x3F800000);
Integration(0x80000000, 0x7FC12345, direct: true);
Integration(0x3F000000, 0x3F800000, signed: true);
Integration(0x3F000000, 0x3F800000, mutable: true);
var late = LateReadonlyCases.Run(); positive += late.Positive; negative += late.Negative;
Console.WriteLine($"READONLY_SCALAR_SLOT_CHOICE_SMOKE_PASS positive={positive} negative={negative}");

sealed class ScalarImage : NativeImage
{
    private readonly ulong readOnlyEnd;
    public override ImageFormat Format => ImageFormat.Elf;
    public ScalarImage(SectionFlags flags = SectionFlags.Read, ulong readOnlyEnd = 0)
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x200];
        this.readOnlyEnd = readOnlyEnd;
        Sections.Add(new ImageSection(".scalar", 0x1000, 0x100, flags));
        Sections.Add(new ImageSection(".next", 0x1100, 0x100, SectionFlags.Read | SectionFlags.Write));
    }
    public override bool IsReadOnlyAfterLoad(ulong va) => va >= 0x1000 && va < readOnlyEnd;
    public void Put32(ulong address, uint bits) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(address - MemoryBase)), bits);
    public void Put64(ulong address, ulong bits) => BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan((int)(address - MemoryBase)), bits);
}
