using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

int checks = 0;
void Check(bool ok, string label) { if (!ok) throw new Exception(label); checks++; }
using var fixtures = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
var bodies = new Dictionary<ulong, A64Instruction[]>();
var sizes = new Dictionary<ulong, int>();
foreach (JsonElement f in fixtures.RootElement.GetProperty("functions").EnumerateArray())
{
    ulong at = f.GetProperty("address").GetUInt64();
    byte[] bytes = Convert.FromHexString(f.GetProperty("bytes").GetString()!);
    Check(bytes.Length == f.GetProperty("length").GetInt32() &&
        Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == f.GetProperty("sha256").GetString(), "frozen native bytes");
    sizes[at] = bytes.Length;
    bodies[at] = Enumerable.Range(0, bytes.Length / 4).Select(i =>
        A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(i * 4)), at + (ulong)i * 4)).ToArray();
}
var exports = fixtures.RootElement.GetProperty("exports").EnumerateObject().ToDictionary(p => p.Name, p => p.Value.GetUInt64());
var found = Arm64ExportHelperShapes.Identify(exports, sizes, at => bodies.GetValueOrDefault(at) ?? [], _ => null, _ => null);
HelperInfo mark = found[0x1F2D6F8];
Check(mark.ManagedStoreBarrierOnly && mark.Arm64Clobbers == new A64CallClobbers(0x1F00, 0, false), "alias inherits complete write set");
Check(found[0x1EC2A68].Arm64Clobbers == mark.Arm64Clobbers, "real mark body and branch alias agree");
Check(!found.ContainsKey(0x1F34D40) && !found.ContainsKey(0x1F02C74), "store wrappers acquire no preservation claim");

// Exercise production ShapeOf and its ARM64 SeparateCounters path over a tiny synthetic image.
var shapeImage = new FixtureImage(0x1000, new uint[] { 0xD65F03C0 });
var helpers = new Helpers(); helpers.Add(0x1F2D6F8, mark);
helpers.Add(0x2000, mark with { Arm64Clobbers = null });
helpers.Add(0x3000, new HelperInfo(HelperKind.WriteBarrier, 2, false, false, "name-only normal barrier"));
var program = new ProgramAnalysis(EmptyModel(shapeImage), helpers);
CallShape exact = program.ShapeOf(0x1F2D6F8)!;
Check(exact.Returns == CallReturn.Void && exact.Arm64Clobbers == mark.Arm64Clobbers &&
    exact.Slots is { Count: 1 } && exact.Slots[0] == new ArgSlot(ArgSlotKind.IntReg, 0), "physical contract survives slot separation");
Check(ReferenceEquals(exact, program.ShapeOf(0x1F2D6F8)), "cached shape retains contract");
Check(program.ShapeOf(0x2000) is { Returns: CallReturn.Unknown, Arm64Clobbers: null }, "unproven mark-only stays conservative");
Check(program.ShapeOf(0x3000) is { Arm64Clobbers: null }, "symbol-only normal barrier stays ordinary");

// Store every integer and all four SIMD lanes before and after the recognized call.
// The values must stay identical exactly where the complete native body writes nothing.
var words = new List<uint> { 0xA9BF7BFD };
var before = new List<(ulong Address, string Name, bool Written)>();
var after = new List<ulong>();
for (int phase = 0; phase < 2; phase++)
{
    for (int x = 0; x <= 30; x++)
    {
        ulong at = 0x1000UL + (ulong)words.Count * 4;
        if (phase == 0) before.Add((at, "x" + x, x is >= 8 and <= 12 || x == 30)); else after.Add(at);
        words.Add(StoreX(x, phase * 0x800 + x * 8));
    }
    for (int v = 0; v < 32; v++)
    {
        ulong at = 0x1000UL + (ulong)words.Count * 4;
        if (phase == 0) before.Add((at, "q" + v, false)); else after.Add(at);
        words.Add(StoreQ(v, phase * 0x800 + 0x200 + v * 16));
    }
    if (phase == 0) words.Add(BranchLink(0x1000UL + (ulong)words.Count * 4, 0x1F2D6F8));
}
words.AddRange([0xA8C17BFD, 0xD65F03C0]);
var registers = Lift(new FixtureImage(0x1000, words.ToArray()), exact);
Node[] nodes = registers.Blocks.SelectMany(b => b.Nodes).ToArray();
Check(nodes.Count(n => n.Op == Op.Call) == 1 && !nodes.Any(n => n.Op == Op.Proj), "call effect remains without invented return lanes");
for (int i = 0; i < before.Count; i++)
{
    Node[] pre = nodes.Where(n => n.Op == Op.Store && n.Addr == before[i].Address).ToArray();
    Node[] post = nodes.Where(n => n.Op == Op.Store && n.Addr == after[i]).ToArray();
    Check(pre.Length == post.Length && pre.Length > 0, before[i].Name + " store correspondence");
    for (int j = 0; j < pre.Length; j++)
        Check(before[i].Written ? post[j].In[1].Op == Op.Undef : SamePure(pre[j].In[1], post[j].In[1]), before[i].Name + " exact physical write set");
}

// NZCV also survives this exact leaf. Ordinary calls still invalidate it.
uint[] flagWords = [0xA9BF7BFD, 0xEB01001F, BranchLink(0x1008, 0x1F2D6F8), 0x1A9F17E2,
    0xB9000262, 0xA8C17BFD, 0xD65F03C0];
var flags = Lift(new FixtureImage(0x1000, flagWords), exact);
Node flagValue = flags.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Store && n.Addr == 0x1010).In[1];
Check(!Reach(flagValue).Any(n => n.Op is Op.Undef or Op.FlagCond or Op.Proj) &&
    Reach(flagValue).Any(n => n.Op is Op.CmpEq or Op.CmpNe), "original condition survives without unknown flags");

var unknown = new CallShape { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], Returns = CallReturn.Unknown };
var ordinary = Lift(new FixtureImage(0x1000, words.ToArray()), unknown);
Check(ordinary.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Proj), "unknown callee keeps return projections");
var contradictory = new CallShape { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], Returns = CallReturn.Integer,
    Arm64Clobbers = exact.Arm64Clobbers };
Check(Lift(new FixtureImage(0x1000, words.ToArray()), contradictory).Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Proj),
    "result-bearing signature cannot use void preservation contract");

// A real four-instruction BusJam setter forms &field twice: ADD x8,x0,#0x128;
// STR x1,[x0,#0x128]; MOV x0,x8; B mark. These nodes must compare by pure address bits.
using var callers = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "caller-fixtures.json")));
var caller = callers.RootElement.GetProperty("methods")[0];
byte[] callerBytes = Convert.FromHexString(caller.GetProperty("bytes").GetString()!);
Check(Convert.ToHexString(SHA256.HashData(callerBytes)).ToLowerInvariant() == caller.GetProperty("sha256").GetString(), "real setter native hash");
ulong callerStart = caller.GetProperty("start").GetUInt64();
var setter = Lift(new FixtureImage(callerStart, callerBytes), exact);
Node store = setter.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Store);
Node tail = setter.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.TailCall);
var sigs = new SigFactory(); var obj = sigs.Primitive(Il2CppTypeEnum.Object);
var owner = new TypeDef { Name = "VehicleCombination", Namespace = "BusJam", Assembly = new AssemblyModel { Name = "Assembly-CSharp" } };
owner.Sig = sigs.TypeDef(owner);
var assignment = new HAssign(new HField { Field = new FieldDef { Name = "renderWhole", DeclaringType = owner, Type = obj },
    Object = new HArg(-1) { Type = owner.Sig }, Type = obj }, new HArg(0) { Type = obj });
var hir = new HBlock { Statements = [assignment] };
var witness = ManagedStoreBarrierProof.Record(store, assignment);
bool Match() => ManagedStoreBarrierProof.CanElide(witness, tail, tail.In[0], hir, true, _ => false);
Check(Match(), "real setter exact repeated address accepted with existing typed store");
Check(!ManagedStoreBarrierProof.CanElide(null, tail, tail.In[0], hir, true, _ => false), "physical preservation alone never erases barrier");
Node original = tail.In[0];
Check(original.Op == Op.Add && original.In.Length == 2, "actual setter address expression");
Node baseNode = original.In[0], offset = original.In[1];
Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
Node A(Node left, Node right, VT type = VT.I64) => new() { Op = Op.Add, Type = type, In = [left, right] };
tail.In[0] = A(C(offset.Imm), baseNode); Check(Match(), "commuted literal address accepted");
tail.In[0] = A(baseNode, C(offset.Imm + 8)); Check(!Match(), "different offset rejected");
tail.In[0] = A(new Node { Op = Op.Param, Type = VT.I64, Imm = baseNode.Imm }, C(offset.Imm)); Check(!Match(), "same register label is not same SSA leaf");
tail.In[0] = A(baseNode, C(offset.Imm), VT.I32); Check(!Match(), "truncated address rejected");
tail.In[0] = new Node { Op = Op.Load, Type = VT.I64, In = [original] }; Check(!Match(), "lookalike read never equated");
tail.In[0] = A(baseNode, C(offset.Imm));
var intervening = new Node { Op = Op.Call, Aux = new CallInfo(), Block = tail.Block };
tail.Block!.Nodes.Insert(tail.Block.Nodes.IndexOf(tail), intervening); Check(!Match(), "equivalent address cannot bypass intervening effect");
tail.Block.Nodes.Remove(intervening); tail.In[0] = original;
Check(Match(), "proof never changes existing assignment or native operations");
Console.WriteLine(JsonSerializer.Serialize(new { pass = true, checks,
    scope = "complete mark-only physical registers and exact pure store-address identity", real_model_loaded = false }));

static uint StoreX(int register, int offset) => 0xF9000000U | ((uint)(offset / 8) << 10) | (19U << 5) | (uint)register;
static uint StoreQ(int register, int offset) => 0x3D800000U | ((uint)(offset / 16) << 10) | (19U << 5) | (uint)register;
static uint BranchLink(ulong from, ulong to) => 0x94000000U | ((uint)(((long)to - (long)from) / 4) & 0x03FFFFFFU);
static IEnumerable<Node> Reach(Node n)
{
    var seen = new HashSet<Node>(); var pending = new Stack<Node>(); pending.Push(n);
    while (pending.Count != 0)
    { Node current = pending.Pop(); if (!seen.Add(current)) continue; yield return current; foreach (Node input in current.In) pending.Push(input); }
}
static bool SamePure(Node a, Node b, int depth = 0) => ReferenceEquals(a, b) || depth < 16 &&
    a.Op == b.Op && a.Type == b.Type && a.Imm == b.Imm && a.Op is not (Op.Param or Op.Undef or Op.Load or Op.Call or Op.Proj) &&
    a.In.Length == b.In.Length && a.In.Zip(b.In).All(p => SamePure(p.First, p.Second, depth + 1));
static Function Lift(FixtureImage image, CallShape shape)
{
    var lifter = new A64Lifter(new Context(image, shape)); Function f = lifter.Lift(image.MemoryStart);
    if (f.Problems.Count != 0 || lifter.UnsupportedCounts.Count != 0) throw new Exception("fixture failed lifting: " + f.Dump());
    return f;
}
static Il2CppModel EmptyModel(NativeImage image)
{
    const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(hidden, null, [typeof(byte[]), typeof(int), typeof(int)], null)!
        .Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
    var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(hidden, null, [typeof(NativeImage), typeof(int)], null)!
        .Invoke([image, MetaVersion.V31_1]);
    return new Il2CppModel(image, metadata, binary);
}
sealed class Context(FixtureImage image, CallShape shape) : ILiftContext
{
    public NativeImage Image => image;
    public bool IsFunctionStart(ulong at) => at == image.MemoryStart || at == 0x1F2D6F8;
    public ulong NextFunctionStart(ulong at) => at < image.MemoryEnd
        ? image.MemoryEnd : 0;
    public bool IsNoReturn(ulong target) => false;
    public CallShape? ShapeOf(ulong target) => target == 0x1F2D6F8 ? shape : null;
}
sealed class FixtureImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public FixtureImage(ulong start, uint[] words) : this(start, Encode(words)) { }
    public FixtureImage(ulong start, byte[] bytes)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = start; Memory = bytes;
        Sections.Add(new ImageSection(".text", start, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
        FunctionTable.Add(new FunctionRange(start, start + (ulong)bytes.Length, 0));
    }
    private static byte[] Encode(uint[] words)
    {
        var bytes = new byte[words.Length * 4];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), words[i]);
        return bytes;
    }
}
