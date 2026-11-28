using System.Buffers.Binary;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;

if (args.Length != 1) throw new ArgumentException("Expected native oracle cases JSON");
var cases = JsonSerializer.Deserialize<Case[]>(File.ReadAllText(args[0]))!;
int passed = 0;
foreach (var test in cases)
{
    var image = new CodeImage(test.Functions);
    var context = new Context(image, test.Functions, true);
    var fn = new A64Lifter(context).Lift(0x1000);
    if (fn.Problems.Count != 0) throw new Exception(test.Name + ": " + string.Join(";", fn.Problems));
    if (fn.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Call && n.Aux is CallInfo { Target: 0x2000 or 0x4000 }))
        throw new Exception(test.Name + ": outlined helper was not inlined");
    var memory = new Dictionary<ulong, byte>();
    void Write(ulong address, ulong value, int size) { for (int j = 0; j < size; j++) memory[address + (ulong)j] = (byte)(value >> (j * 8)); }
    ulong Read(ulong address, int size)
    {
        if (address < 0x8000 || address + (ulong)size > 0x10000) throw new Exception("IR memory out of bounds");
        ulong value = 0;
        for (int j = 0; j < size; j++) value |= (ulong)memory.GetValueOrDefault(address + (ulong)j) << (j * 8);
        return value;
    }
    foreach (var (address, value) in test.Memory) Write(ulong.Parse(address), value, 8);
    var values = new Dictionary<Node, ulong>();
    var results = new Dictionary<Node, ulong>();
    ulong Param(int reg) => reg switch { 0 => test.Args[0], 1 => test.Args[1], 2 => test.Args[2], 29 => 0xbad0, 30 => 0x8000, 31 => 0xf000, _ => 0 };
    ulong Eval(Node n)
    {
        if (values.TryGetValue(n, out ulong result)) return result;
        ulong A(int j) => Eval(n.In[j]);
        result = n.Op switch {
            Op.Const => n.UImm, Op.Param => Param((int)n.Imm),
            Op.Add => unchecked(A(0) + A(1)), Op.Sub => unchecked(A(0) - A(1)),
            Op.And => A(0) & A(1), Op.Or => A(0) | A(1), Op.Xor => A(0) ^ A(1),
            Op.Shl => A(0) << (int)A(1), Op.ShrU => A(0) >> (int)A(1),
            Op.CmpEq => A(0) == A(1) ? 1UL : 0UL, Op.CmpNe => A(0) != A(1) ? 1UL : 0UL,
            Op.CmpLtU => A(0) < A(1) ? 1UL : 0UL, Op.CmpLeU => A(0) <= A(1) ? 1UL : 0UL,
            Op.Trunc or Op.ZExt => A(0), Op.Concat => (A(0) << 32) | A(1),
            Op.Load => Read(A(0), n.Type.Bytes()),
            Op.Proj when n.Imm == CallResult.IntReturn => results[n.In[0]],
            _ => throw new Exception("Unsupported oracle IR operation: " + n.Op)
        };
        result &= n.Type.Mask(); values[n] = result; return result;
    }
    Block block = fn.Entry;
    Block? previous = null;
    ulong? returned = null;
    for (int steps = 0; steps < 10000 && returned == null; steps++)
    {
        int incoming = previous == null ? -1 : block.Preds.IndexOf(previous);
        var phis = block.Phis.Where(p => !p.Dead).Select(p => (p, value: Eval(p.In[incoming]))).ToArray();
        foreach (var (phi, value) in phis) values[phi] = value;
        foreach (var node in block.Nodes) values.Remove(node);
        Block? next = null;
        foreach (var n in block.Nodes.Where(n => !n.Dead))
        {
            switch (n.Op)
            {
                case Op.Call:
                    if (n.Aux is not CallInfo { Target: 0x3000 } info) throw new Exception("Unexpected external call");
                    int argument = info.Slots.FindIndex(s => s.Kind == ArgSlotKind.IntReg && s.Index == 0);
                    if (argument < 0) throw new Exception("Missing external scalar argument");
                    results[n] = unchecked(Eval(n.In[argument]) + 7);
                    break;
                case Op.Store: Write(Eval(n.In[0]), Eval(n.In[1]), n.In[1].Type.Bytes()); break;
                case Op.Jump: next = block.Succs.Single(); break;
                case Op.Branch: next = block.Succs[Eval(n.In[0]) != 0 ? 0 : 1]; break;
                case Op.Return: returned = Eval(n.In[0]); break;
                // Loads execute in program order. Other pure SSA expressions
                // are evaluated when consumed; unknown consumed values fail.
                case Op.Load: Eval(n); break;
            }
        }
        if (returned == null) { previous = block; block = next ?? throw new Exception("IR block did not transfer control"); }
    }
    if (returned != test.Expected) throw new Exception(test.Name + ": returned " + returned + " expected " + test.Expected);
    foreach (var (address, value) in test.ExpectedMemory)
        if (Read(ulong.Parse(address), 8) != value) throw new Exception(test.Name + ": memory mismatch at " + address);
    passed++;
}
// Refusal cases must retain the call and its diagnostic opportunity.
var baseFunctions = new Dictionary<string, uint[]> { ["4096"] = [0x94000400, 0xd65f03c0], ["8192"] = [0x91001c00, 0xd65f03c0] };
var rejects = new (string Name, uint[] Body, bool Approved)[] {
    ("not approved", [0x91001c00, 0xd65f03c0], false),
    ("recursive", [0x94000000, 0xd65f03c0], true),
    ("back to caller", [0x97fffc00, 0xd65f03c0], true),
    ("unknown instruction", [0xffffffff, 0xd65f03c0], true),
    ("no return", [0x14000000], true),
};
foreach (var test in rejects)
{
    var functions = new Dictionary<string, uint[]>(baseFunctions) { ["8192"] = test.Body };
    var fn = new A64Lifter(new Context(new CodeImage(functions), functions, test.Approved)).Lift(0x1000);
    if (!fn.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Call && n.Aux is CallInfo { Target: 0x2000 }))
        throw new Exception("Unsafe helper accepted: " + test.Name + "; decoded=" + A64Decoder.Decode(test.Body[0],0x2000).Op + "\n" + fn.Dump());
}
// An identified service boundary must survive outline eligibility. The alias
// jumps to exactly the callee of a complete, independently identified wrapper;
// neither a similar native body nor an arbitrary address is sufficient.
uint[] metadataWrapper = [0xf81f0ffe, 0x940007ff, 0xd5033bbf, 0xf84107fe, 0xd65f03c0];
var metadataFunctions = new Dictionary<string, uint[]> {
    ["4096"] = metadataWrapper, ["8192"] = [0x14000400],
    ["12288"] = [0xd65f03c0], ["16384"] = [0x17fffc00]
};
RuntimeHelpers MetadataHelpers()
{
    var helpers = new RuntimeHelpers();
    helpers.Add(0x1000, new HelperInfo(HelperKind.MetadataInit, 1, false, false, "identified unary service"));
    return helpers;
}
var metadata = MetadataHelpers();
var starts = metadataFunctions.Keys.Select(ulong.Parse).ToArray();
if (metadata.AddArm64MetadataAliases(new CodeImage(metadataFunctions), starts, address => address == 0x4000) != 1 ||
    metadata.At(0x2000) is not { Kind: HelperKind.MetadataInitInline, IntArgs: 1, NoReturn: false, ReturnsValue: true } ||
    metadata.At(0x3000) != null || metadata.At(0x4000) != null)
    throw new Exception("Identified metadata alias or managed-target exclusion differs");
if (metadata.AddArm64MetadataAliases(new CodeImage(metadataFunctions), starts, address => address == 0x4000) != 0)
    throw new Exception("Metadata alias discovery is not stable for an existing helper table");
for (int word = 0; word < metadataWrapper.Length; word++)
{
    uint[] changed = metadataWrapper.ToArray();
    changed[word] = word == 1 ? 0x94000800U : 0xd503201fU;
    var functions = new Dictionary<string, uint[]>(metadataFunctions) { ["4096"] = changed };
    if (MetadataHelpers().AddArm64MetadataAliases(new CodeImage(functions), starts, _ => false) != 0)
        throw new Exception("Incomplete or different metadata wrapper accepted at word " + word);
}
if (new RuntimeHelpers().AddArm64MetadataAliases(new CodeImage(metadataFunctions), starts, _ => false) != 0)
    throw new Exception("An unidentified wrapper established a metadata service");
var occupied = MetadataHelpers();
var existing = new HelperInfo(HelperKind.ClassInit, 1, false, false, "independently identified helper");
occupied.Add(0x2000, existing);
occupied.AddArm64MetadataAliases(new CodeImage(metadataFunctions), starts, address => address == 0x4000);
if (!ReferenceEquals(occupied.At(0x2000), existing)) throw new Exception("Metadata alias overwrote an identified helper");
Console.WriteLine($"ARM64_INLINE_DIFFERENTIAL_PASS native-cases={passed} refusal-cases={rejects.Length} metadata-alias-boundary-cases=9");

sealed record Case(string Name, Dictionary<string, uint[]> Functions, ulong[] Args, Dictionary<string, ulong> Memory, ulong Expected, Dictionary<string, ulong> ExpectedMemory);
sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public CodeImage(Dictionary<string, uint[]> functions)
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x4000];
        foreach (var (address, words) in functions)
            for (int j = 0; j < words.Length; j++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(ulong.Parse(address) - MemoryBase) + j * 4), words[j]);
        Sections.Add(new ImageSection("il2cpp", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
sealed class Context(NativeImage image, Dictionary<string, uint[]> functions, bool approved) : ILiftContext
{
    public NativeImage Image => image;
    public bool IsFunctionStart(ulong address) => functions.ContainsKey(address.ToString());
    public ulong NextFunctionStart(ulong address) => functions.Keys.Select(ulong.Parse).Where(a => a > address).DefaultIfEmpty(0x5000UL).Min();
    public bool IsNoReturn(ulong address) => false;
    public CallShape? ShapeOf(ulong address) => null;
    public bool ShouldInline(ulong address) => approved && address is 0x2000 or 0x4000;
}
