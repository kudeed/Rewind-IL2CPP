using System.Reflection;
using Rewind.Analysis.Ir;
using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

const ulong start = 0x24b7da0, end = 0x24b7f0c;
uint[] original = [0xf81d0ffe,0xa90157f6,0xa9024ff4,0xb40008a1,0xb9401828,0x7100411f,0x540007cb,0xaa1f03e8,0x9100f009,0x9100e00a,0x9100d00b,0x9100c00c,0x9100b00d,0x9100a00e,0x9100900f,0x91008010,0x91007011,0x91006002,0x91005003,0x91004004,0x91003005,0x91002006,0x91001007,0x91008021,0xb0ff4613,0x9106f273,0x71003d1f,0x540005c8,0x92407d14,0x100000b5,0x38746a76,0x8b160ab5,0xaa0003f4,0xd61f02a0,0xaa0703f4,0x1400001c,0xaa0a03f4,0x1400001a,0xaa0d03f4,0x14000018,0xaa0403f4,0x14000016,0xaa0c03f4,0x14000014,0xaa0f03f4,0x14000012,0xaa0603f4,0x14000010,0xaa0903f4,0x1400000e,0xaa0503f4,0x1400000c,0xaa1103f4,0x1400000a,0xaa0303f4,0x14000008,0xaa0b03f4,0x14000006,0xaa0203f4,0x14000004,0xaa0e03f4,0x14000002,0xaa1003f4,0xbc687820,0x91000508,0xf100411f,0xbd000280,0x54fffae1,0xa9424ff4,0xa94157f6,0xf84307fe,0xd65f03c0,0x97fa275e,0xd0016c00,0xf943b000,0x97fa26c2,0x97fa2756,0xaa0003f3,0x90016c20,0xf9452800,0x97fa26bd,0xaa0003e1,0xaa1303e0,0xaa1f03e2,0x9478a93e,0x90016c20,0xf9452c00,0x97fa26b6,0xaa0003e1,0xaa1303e0,0x97fa26fd];
byte[] table = Convert.FromHexString("1d000c10061418121c0a1a040816020e");
void Check(string name, Action<uint[]> mutate, bool expectedSwitch)
{
    uint[] words = (uint[])original.Clone();
    mutate(words);
    var cfg = A64Cfg.Build(new Context(new CodeImage(words, table), start, end), start);
    if (cfg.Problems.Count != 0) throw new InvalidDataException(name + ": " + string.Join("; ", cfg.Problems));
    var dispatch = cfg.Blocks.Single(b => b.EndAddress == 0x24b7e28);
    bool found = dispatch.End == BlockEnd.Switch;
    if (found != expectedSwitch) throw new InvalidDataException(name + ": incorrect switch classification " + dispatch.End);
    if (found)
    {
        if (dispatch.SwitchIndexLoad != 0x24b7e18 || dispatch.Successors.Count != 16 || dispatch.Successors.Distinct().Count() != 16)
            throw new InvalidDataException(name + ": original table load or sixteen target identities lost");
        for (int i = 0; i < table.Length; i++)
            if (dispatch.Successors[i] != 0x24b7e28UL + ((ulong)table[i] << 2))
                throw new InvalidDataException(name + ": original table target order differs");
        if (!cfg.Blocks.SelectMany(b => b.Instructions).Any(i => i.Address == 0x24b7ea8 && i.Op == A64Op.Str))
            throw new InvalidDataException(name + ": original matrix element store unreachable");
    }
    else if (dispatch.End != BlockEnd.IndirectTailCall)
        throw new InvalidDataException(name + ": unresolved original branch was rewritten");
}
int At(ulong address) => checked((int)((address - start) / 4));
var and = A64Decoder.Decode(original[At(0x24b7e10)], 0x24b7e10);
if (and.Op != A64Op.AndImm || !and.Is64 || and.SetFlags || and.Imm != uint.MaxValue || and.Rn != 8 || and.Rd != 20)
    throw new InvalidDataException("Frozen original AND decoding differs");
Check("actual61310-low32-mask", _ => { }, true);
Check("existing-w-move", w => w[At(0x24b7e10)] = 0x2a0803f4, true);
Check("wrong-mask", w => w[At(0x24b7e10)] = 0x92403d14, false);
Check("flags-write", w => w[At(0x24b7e10)] = 0xf2407d14, false);
Check("wrong-source", w => w[At(0x24b7e10)] = 0x92407cf4, false);
Check("64bit-bound", w => w[At(0x24b7e08)] = 0xf1003d1f, false);
Check("missing-bound", w => w[At(0x24b7e08)] = 0xd503201f, false);
Console.WriteLine("MASKED_SWITCH_INDEX_PASS actual61310=1 existing=1 negative=5; Lift=0 Recover=0");

// A dispatch overwrites its index register after loading the table entry. The
// switch must use the load-time x0 index, not the later x1 value in x20.
uint Adr(byte rd, ulong at, ulong target)
{
    long delta = (long)target - (long)at;
    return 0x10000000u | ((uint)delta & 3) << 29 | (((uint)(delta >> 2) & 0x7ffff) << 5) | rd;
}
uint[] snapshotWords = [0x7100041fu, 0x54000168u, 0x2a0003f4u,
    Adr(19, 0x100c, 0x2000), Adr(21, 0x1010, 0x1024), 0x38746a76u,
    0x8b160ab5u, 0xaa0103f4u, 0xd61f02a0u, 0x52800140u, 0xd65f03c0u, 0x52800280u, 0xd65f03c0u];
var snapshotImage = new SnapshotImage(snapshotWords);
var snapshotContext = new Context(snapshotImage, 0x1000, 0x1034);
var lifter = new A64Lifter(snapshotContext);
Function lifted = lifter.Lift(0x1000);
if (lifted.Problems.Count != 0) throw new InvalidDataException(string.Join("; ", lifted.Problems));
Node dispatchNode = lifted.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Switch);
var inputs = new HashSet<Node>();
void Visit(Node node) { if (inputs.Add(node)) foreach (Node input in node.In) Visit(input); }
Visit(dispatchNode.In[0]);
if (!inputs.Contains(lifted.Params[0]) || inputs.Contains(lifted.Params[1]))
    throw new InvalidDataException("Switch did not retain the original load-time index");
// Hoist the only table definition beyond the 32-instruction textual lookback.
uint[] hoisted = new uint[41 + snapshotWords.Length];
hoisted[0] = Adr(19, 0x1000, 0x2000);
Array.Fill(hoisted, 0xd503201fu, 1, 40);
snapshotWords.CopyTo(hoisted, 41);
hoisted[44] = 0xd503201fu; // remove the old local table ADR
var hoistedContext = new Context(new SnapshotImage(hoisted), 0x1000, 0x1034 + 41 * 4);
var hoistedCfg = A64Cfg.Build(hoistedContext, 0x1000);
if (hoistedCfg.Problems.Count != 0 || hoistedCfg.Blocks.Count(b => b.End == BlockEnd.Switch) != 1)
    throw new InvalidDataException("Hoisted read-only table base was not proved across the original flow");
// Check the table-base fixed point directly, including an explicit clobbering backedge.
var constantProof = typeof(A64Cfg).GetMethod("DominatingTableConstant", BindingFlags.Static | BindingFlags.NonPublic)!;
ulong? Prove(ulong[] roots, ulong[]? targets) => (ulong?)constantProof.Invoke(null,
    [snapshotContext, roots, 0x1000UL, 0x1034UL, 0x1014UL, 0x1020UL, (byte)19, targets]);
if (Prove([0x1000], [0x1024, 0x102c]) != 0x2000 || Prove([0x1000, 0x1014], null) != null)
    throw new InvalidDataException("Table-base proof ignored an unknown entry root");
snapshotImage.Word(0x1024, 0xd2800013u); // mov x19,#0
snapshotImage.Word(0x1028, 0x17fffffbu); // b 0x1014, bypassing the ADR definition
if (Prove([0x1000], [0x1024, 0x102c]) != null)
    throw new InvalidDataException("Table-base proof ignored the clobbering switch backedge");
Console.WriteLine("SWITCH_SNAPSHOT_PASS lifted=1 dominating-base=1 unknown-root=1 conflicting-backedge=1");

// A bottom-tested induction loop uses the same read-only table without a
// preceding bound check. Its bound is valid only after closing all case edges.
uint[] loopWords = [0x52800008u, Adr(19, 0x1004, 0x2000), 0x2a0803f4u,
    Adr(21, 0x100c, 0x101c), 0x38746a76u, 0x8b160ab5u, 0xd61f02a0u,
    0xd503201fu, 0x14000002u, 0xd503201fu, 0x11000508u, 0x7100091fu, 0x54fffec1u, 0xd65f03c0u];
foreach (string scenario in new[] { "valid", "skip-increment", "skip-compare", "repeat-increment", "extra-root", "wrong-step" })
{
    var loopImage = new SnapshotImage(loopWords);
    if (scenario == "skip-increment") loopImage.TableEntry(0, 4); // cmp at 0x102c
    if (scenario == "skip-compare") loopImage.TableEntry(0, 5); // b.ne at 0x1030
    if (scenario == "repeat-increment") loopImage.Word(0x1034, 0x17fffffdu); // b 0x1028 after exhausted loop
    if (scenario == "wrong-step") loopImage.Word(0x1028, 0x11000908u); // add w8,w8,#2
    var context = new Context(loopImage, 0x1000, 0x1038);
    var cfg = A64Cfg.Build(context, 0x1000, scenario == "extra-root" ? new ulong[] { 0x1008 } : null);
    if (cfg.Problems.Count != 0 || cfg.Blocks.Any(b => b.End == BlockEnd.Switch) != (scenario == "valid"))
        throw new InvalidDataException("Loop table proof: " + scenario + ": " + string.Join("; ", cfg.Problems));
}
Console.WriteLine("LOOP_SWITCH_PASS valid=1 rejected=5");

sealed class SnapshotImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public SnapshotImage(uint[] words)
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1002];
        for (int i = 0; i < words.Length; i++) Word(0x1000UL + (ulong)i * 4, words[i]);
        Memory[0x1000] = 0; Memory[0x1001] = 2;
        Sections.Add(new ImageSection(".text", 0x1000, (ulong)words.Length * 4, SectionFlags.Read | SectionFlags.Execute));
        Sections.Add(new ImageSection(".rodata", 0x2000, 2, SectionFlags.Read));
    }
    public void TableEntry(int index, byte value) => Memory[0x1000 + index] = value;
    public void Word(ulong at, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(at - MemoryBase), 4), word);
}

sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public CodeImage(uint[] words, byte[] table)
    {
        Arch = CpuArch.Arm64; PointerSize = 8;
        MemoryBase = 0xd78000;
        Memory = new byte[checked((int)(0x24b7da0UL - MemoryBase + (ulong)(words.Length * 4)))];
        table.CopyTo(Memory.AsSpan(0x1bc));
        for (int i = 0; i < words.Length; i++)
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(0x24b7da0UL - MemoryBase)) + i * 4), words[i]);
        Sections.Add(new ImageSection("original-rdata", 0xd781bc, (ulong)table.Length, SectionFlags.Read));
        Sections.Add(new ImageSection("original61310", 0x24b7da0, (ulong)(words.Length * 4), SectionFlags.Read | SectionFlags.Execute));
    }
}
sealed class Context(NativeImage image, ulong start, ulong end) : ILiftContext
{
    public NativeImage Image => image;
    public bool IsFunctionStart(ulong address) => address == start || address == end;
    public ulong NextFunctionStart(ulong address) => address < start ? start : end;
    public bool IsNoReturn(ulong address) => false;
    public CallShape? ShapeOf(ulong address) => null;
}
