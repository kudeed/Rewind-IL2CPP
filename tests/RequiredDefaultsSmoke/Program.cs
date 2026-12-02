using System.Reflection;
using System.Text;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

const BindingFlags Hidden = BindingFlags.NonPublic | BindingFlags.Static;
static void Check(bool condition, string message)
{
    if (!condition) throw new InvalidDataException(message);
}
Type owner = typeof(DefaultsTable);
Type fact = owner.GetNestedType("DefaultFact", BindingFlags.NonPublic)
    ?? throw new TypeLoadException("DefaultFact");
MethodInfo transfer = owner.GetMethod("TransferDefaultFacts", Hidden)
    ?? throw new MissingMethodException("TransferDefaultFacts");
object Fact(ulong address = 0, TypeDef? type = null, bool corlib = false) =>
    Activator.CreateInstance(fact, [address, type, corlib])!;
TypeDef? TypeAt(Array state, int register) => state.GetValue(register) is { } value
    ? (TypeDef?)fact.GetProperty("Type")!.GetValue(value) : null;
var expected = new TypeDef { Name = "Object", Namespace = "System" };
var types = new Dictionary<(string Namespace, string Name), TypeDef?> { [("System", "Object")] = expected };
HashSet<ulong> lookups = [0x1000], getters = [0x1100], slots = [0x3000];
var image = new Image();
foreach (string scenario in new[] { "direct", "saved", "volatile", "unknown-call", "wrong-image", "pair",
    "partial-store", "writeback-store", "unmapped-slot", "unaligned-slot", "unknown-name", "unknown-type" })
{
    Array state = Array.CreateInstance(typeof(Nullable<>).MakeGenericType(fact), 31);
    var stored = new List<(ulong Slot, TypeDef Type)>();
    void Step(A64Instruction instruction) => transfer.Invoke(null,
        [image, instruction, state, lookups, getters, slots, types, (Action<ulong, TypeDef>)((slot, type) => stored.Add((slot, type)))]);
    state.SetValue(Fact(corlib: scenario != "wrong-image"), 0);
    state.SetValue(Fact(0x2000), 1); state.SetValue(Fact(scenario == "unknown-name" ? 0x2080UL : 0x2040UL), 2);
    state.SetValue(Fact(0x3000), 20);
    if (scenario == "unknown-type") types[("System", "Object")] = null;
    Step(new() { Op = A64Op.Bl, Target = scenario == "unknown-call" ? 0x1200UL : 0x1000UL });
    types[("System", "Object")] = expected;
    byte source = 0;
    if (scenario is "saved" or "volatile")
    {
        source = scenario == "saved" ? (byte)19 : (byte)8;
        Step(new() { Op = A64Op.Orr, Is64 = true, Rd = source, Rn = A64Instruction.Zr, Rm = 0 });
        Step(new() { Op = A64Op.Bl, Target = 0x1200 });
        Check((TypeAt(state, source) != null) == (scenario == "saved"), "Call preservation: " + scenario);
    }
    if (scenario == "pair") state.SetValue(Fact(type: expected), 19);
    if (scenario == "unmapped-slot") state.SetValue(Fact(0x4000), 20);
    Step(new() { Op = scenario == "pair" ? A64Op.Stp : A64Op.Str, Rd = source, Ra = 19,
        Rn = 20, Size = scenario == "partial-store" ? (byte)4 : (byte)8,
        Mode = scenario == "writeback-store" ? A64Mode.PreIndex : A64Mode.Offset,
        Imm = scenario == "unaligned-slot" ? 1 : 0 });
    int count = scenario == "pair" ? 2 : scenario is "direct" or "saved" ? 1 : 0;
    Check(stored.Count == count && stored.All(p => ReferenceEquals(p.Type, expected)), "Stored type identity: " + scenario);
    if (scenario == "pair") Check(stored[0].Slot == 0x3000 && stored[1].Slot == 0x3008, "Pair store slot order");
}
var read = owner.GetMethod("ReadDefaultIdentifier", Hidden)!;
Check((string?)read.Invoke(null, [image, 0x2000UL, false]) == "System", "Immutable identifier");
Check(read.Invoke(null, [image, 0x3000UL, true]) == null, "Writable identifier rejected");
Check(read.Invoke(null, [image, 0x20ffUL, false]) == null, "Identifier cannot terminate outside its section");
var address = owner.GetMethod("DefaultAddress", Hidden)!;
foreach (var (basis, delta, valid, result) in new[]
{
    (10UL, -5L, true, 5UL), (10UL, 5L, true, 15UL),
    (0UL, -1L, false, 0UL), (ulong.MaxValue, 1L, false, 0UL), (0UL, long.MinValue, false, 0UL)
})
{
    object?[] invocation = [basis, delta, 0UL];
    Check((bool)address.Invoke(null, invocation)! == valid && (!valid || (ulong)invocation[2]! == result), "Address overflow boundary");
}
Console.WriteLine("DEFAULTS_PASS transfers=12 identifiers=3 address-boundaries=5");

sealed class Image : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public Image()
    {
        Arch = CpuArch.Arm64; PointerSize = 8; Memory = new byte[0x3100];
        Sections.Add(new ImageSection(".text", 0x1000, 0x200, SectionFlags.Read | SectionFlags.Execute));
        Sections.Add(new ImageSection(".rodata", 0x2000, 0x100, SectionFlags.Read));
        Sections.Add(new ImageSection(".data", 0x3000, 0x100, SectionFlags.Read | SectionFlags.Write));
        Encoding.UTF8.GetBytes("System\0").CopyTo(Memory, 0x2000);
        Encoding.UTF8.GetBytes("Object\0").CopyTo(Memory, 0x2040);
        Encoding.UTF8.GetBytes("Invalid!\0").CopyTo(Memory, 0x2080);
        Memory[0x20ff] = (byte)'A';
    }
}
