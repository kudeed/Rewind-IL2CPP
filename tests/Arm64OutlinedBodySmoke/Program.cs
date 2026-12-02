using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

if (args.Length != 0) throw new ArgumentException("This smoke runs only the bounded native outline fixtures.");
var frozen = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-body.json"))).RootElement;
byte[] original = Convert.FromHexString(frozen.GetProperty("hex").GetString()!);
Check(Convert.ToHexStringLower(SHA256.HashData(original)) == frozen.GetProperty("native_sha256").GetString(), "Native fixture hash changed.");
int negative = 0, differential = 0;
var fixture = new Context(original);
A64Cfg accepted = Arm64OutlinedBody.Read(fixture, Context.Outline) ?? throw new Exception("Complete real wrapper was rejected.");
Check(accepted.Blocks.SelectMany(b => b.Instructions).Count() == 62, "The complete body, including post-RET branch, is required.");
Function lifted = new A64Lifter(fixture).Lift(Context.Caller);
Check(lifted.Problems.Count == 0, string.Join("; ", lifted.Problems));
Node[] nodes = lifted.Blocks.SelectMany(b => b.Nodes).ToArray();
Check(!nodes.Any(n => n.Aux is CallInfo { Indirect: false } c && c.Target == Context.Outline), "Outline call remained opaque.");
Check(nodes.Any(n => n.Op == Op.Store && n.Addr == 0x2093dfc), "Original private initialization flag write disappeared.");
Check(nodes.Any(n => n.Op == Op.Branch && n.Addr == 0x2093ddc), "Original CBNZ initialization branch disappeared.");
Check(nodes.Any(n => n.Op == Op.Proj && n.Imm == CallResult.IntReturn2 && n.In[0].Aux is CallInfo { Indirect: true }),
    "Unknown indirect aggregate lost its x1 return lane.");
Check(!nodes.Any(n => n.Op == Op.Proj && n.Imm == CallResult.IntReturn2 &&
    n.In[0].Aux is CallInfo { Target: Host.InterfaceSlow }), "Known one-register helper acquired a second return lane.");

foreach (string path in new[] { "completed", "exception", "runner-fast", "runner-loop", "runner-slow" })
foreach (byte flag in new byte[] { 0, 1, 2 })
foreach (byte classReady in new byte[] { 0, 1 })
{
    var expected = new Host(path, flag, classReady);
    var actual = new Host(path, flag, classReady);
    NativeOracle.Run(fixture.Native, expected);
    IrOracle.Run(lifted, actual);
    Compare(expected, actual, path + "/" + flag + "/" + classReady);
    Check(actual.Events.Count(e => e.StartsWith("metadata:")) == (flag == 0 ? 2 : 0), "CBNZ was incorrectly treated as bit-0 TBNZ.");
    if (path == "exception") Check(actual.Events.Contains("exception:80005000:0"), "Hidden FromException argument was not cleared.");
    differential++;
}
var thrown = new Exception("original exception identity");
foreach (byte flag in new byte[] { 0, 2 })
{
    var expected = new Host("exception", flag, 0) { ThrowFromException = thrown };
    var actual = new Host("exception", flag, 0) { ThrowFromException = thrown };
    Exception? a = Catch(() => NativeOracle.Run(fixture.Native, expected));
    Exception? b = Catch(() => IrOracle.Run(lifted, actual));
    Check(ReferenceEquals(a, thrown) && ReferenceEquals(b, thrown), "Exception was swallowed or replaced.");
    Check(expected.Events.SequenceEqual(actual.Events), "Exception path reordered effects.");
    differential++;
}
// Same complete instruction body with its actual TBNZ bit-0 variant must retain that different predicate.
var bitFixture = new Context(original);
bitFixture.Native.Put(0x2093ddc, 0x37000128);
Function bitLifted = new A64Lifter(bitFixture).Lift(Context.Caller);
Check(bitLifted.Problems.Count == 0, "Bit-test variant failed to lift.");
var bitExpected = new Host("completed", 2, 1);
var bitActual = new Host("completed", 2, 1);
NativeOracle.Run(bitFixture.Native, bitExpected);
IrOracle.Run(bitLifted, bitActual);
Compare(bitExpected, bitActual, "actual bit-test variant");
Check(bitActual.Events.Count(e => e.StartsWith("metadata:")) == 2, "TBNZ and CBNZ variants were conflated.");
differential++;

void Reject(string name, Action<Context> mutate)
{
    var f = new Context(original); mutate(f);
    Check(Arm64OutlinedBody.Read(f, Context.Outline) == null, "Unsafe native outline accepted: " + name);
    negative++;
}
Reject("no complete FDE", f => f.Native.FunctionTable.RemoveAll(r => r.Start == Context.Outline));
Reject("chained FDE", f => f.Native.FunctionTable[1] = f.Native.FunctionTable[1] with { Chained = true });
Reject("truncated FDE", f => f.Native.FunctionTable[1] = f.Native.FunctionTable[1] with { End = Context.End - 4 });
Reject("EH contract", f => f.Protected.Add(Context.Outline));
Reject("known no-return", f => f.NoReturn.Add(Context.Outline));
Reject("nonexecutable body", f => f.Native.Sections[0] = f.Native.Sections[0] with { Flags = SectionFlags.Read });
Reject("unmodelled instruction", f => f.Native.Put(Context.Outline + 8, 0xd4000001)); // svc
Reject("unbalanced frame", f => f.Native.Put(Context.Outline, 0xa9bd57fe));
Reject("wrong restore register", f => f.Native.Put(0x2093e9c, 0xa9414ff5));
Reject("non-frame stack access", f => f.Native.Put(0x2093e00, 0xf94003f3));
Reject("unsaved callee register", f => f.Native.Put(0x2093dd8, 0xaa0003f6));
Reject("branch to partial epilogue", f => f.Native.Put(0x2093e7c, Context.Branch(0x2093e7c, 0x2093ea0)));
Reject("recursive call", f => f.Native.Put(0x2093de8, Context.Branch(0x2093de8, Context.Outline, true)));
Reject("indirect exit", f => f.Native.Put(0x2093ea4, 0xd61f0000));
Reject("return through non-LR", f => f.Native.Put(0x2093ea4, 0xd65f0000));

var disabled = new Context(original) { AllowOutline = false };
Function untouched = new A64Lifter(disabled).Lift(Context.Caller);
Check(untouched.Blocks.SelectMany(b => b.Nodes).Any(n => n.Aux is CallInfo { Target: Context.Outline }),
    "Explicit no-inline selection was ignored.");
var protectedCaller = new Context(original);
protectedCaller.Protected.Add(Context.Caller);
Function protectedBody = new A64Lifter(protectedCaller).Lift(Context.Caller);
Check(protectedBody.Blocks.SelectMany(b => b.Nodes).Any(n => n.Aux is CallInfo { Target: Context.Outline }),
    "A caller with an exception contract was expanded.");
negative += 2;
// A switch may use a table/index producer before the BL in the same raw block. Splitting there would
// remove that producer from SwitchIndex's local scan even though x19-x29 survive the native call.
// Exercise the expansion boundary directly with that already-decoded CFG; no model load is needed.
{
    var f = new Context(original);
    var raw = new A64Block { Start = Context.Caller, End = BlockEnd.Switch,
        Instructions = [
            new A64Instruction { Address = Context.Caller, Op = A64Op.Ldr, Rd = 19, Rn = 20, Rm = 21,
                Is64 = true, Size = 8, Mode = A64Mode.RegOffset },
            new A64Instruction { Address = Context.Caller + 4, Op = A64Op.Bl, Target = Context.Outline },
            new A64Instruction { Address = Context.Caller + 8, Op = A64Op.Br, Rn = 19 }],
        Successors = [Context.Caller + 0x40, Context.Caller + 0x44] };
    var cfg = new A64Cfg { Start = Context.Caller, Limit = Context.Caller + 0x48, Blocks = [raw] };
    var site = new Block { Id = 0, Start = raw.Start, End = raw.EndAddress };
    var arm0 = new Block { Id = 1, Start = Context.Caller + 0x40 };
    var arm1 = new Block { Id = 2, Start = Context.Caller + 0x44 };
    site.Succs.AddRange([arm0, arm1]); arm0.Preds.Add(site); arm1.Preds.Add(site);
    var function = new Function { Address = cfg.Start, End = cfg.Limit, Regs = RegisterModel.Arm64,
        Blocks = [site, arm0, arm1] };
    var rawOf = new Dictionary<Block, A64Block> { [site] = raw };
    var lifter = new A64Lifter(f);
    const System.Reflection.BindingFlags privateInstance = System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic;
    typeof(A64Lifter).GetField("_fn", privateInstance)!.SetValue(lifter, function);
    typeof(A64Lifter).GetMethod("ExpandOutline", privateInstance)!.Invoke(lifter, [cfg, rawOf]);
    Check(function.Blocks.Count == 3 && rawOf.Count == 1 && ReferenceEquals(rawOf[site], raw) &&
        raw.Instructions.Count == 3 && raw.End == BlockEnd.Switch &&
        site.Succs.SequenceEqual(new[] { arm0, arm1 }) && arm0.Preds.SequenceEqual(new[] { site }) &&
        arm1.Preds.SequenceEqual(new[] { site }), "A caller switch block was split across its table/index producer.");
    negative++;
}
Console.WriteLine($"ARM64_OUTLINED_BODY_SMOKE_PASS differential={differential} negative={negative} real_native_instructions=62 hidden_argument_preserved=true distinct_flag_predicates=true two_gpr_return=true no_managed_equivalence_assumed=true");

static void Check(bool value, string message) { if (!value) throw new Exception(message); }
static Exception? Catch(Action action) { try { action(); return null; } catch (Exception e) { return e; } }
static void Compare(Host expected, Host actual, string name)
{
    Check(expected.Events.SequenceEqual(actual.Events), name + ": call effects differ: " + string.Join(",", actual.Events));
    for (ulong offset = 0; offset <= 16; offset += 8)
        Check(expected.Load(Host.Output + offset, 8) == actual.Load(Host.Output + offset, 8), name + ": returned lane/SP or saved receiver differs at " + offset);
    Check(actual.Load(Host.Output + 16, 8) == Host.EntrySp - 16, name + ": caller SP was not restored.");
    Check(expected.Load(Host.Flag, 1) == actual.Load(Host.Flag, 1), name + ": initialization flag write differs.");
    Check(expected.Load(Host.TaskClass + 0xe0, 4) == actual.Load(Host.TaskClass + 0xe0, 4), name + ": class initialization side effect differs.");
}

sealed class Context : ILiftContext
{
    public const ulong Caller = 0x2093000, Outline = 0x2093dc8, End = 0x2093ec0;
    public readonly FixtureImage Native;
    public NativeImage Image => Native;
    public bool AllowOutline = true;
    public HashSet<ulong> Protected = [], NoReturn = [];
    private readonly SortedSet<ulong> _starts = [Caller, Caller + 32, Outline, End];
    public Context(byte[] body)
    {
        Native = new FixtureImage(body);
        uint[] caller = [0xa9bf4ffe, 0xaa0203f3, Branch(Caller + 8, Outline, true), 0xa9000660,
            0x910003e2, 0xf9000a62, 0xa8c14ffe, 0xd65f03c0];
        for (int i = 0; i < caller.Length; i++) Native.Put(Caller + (ulong)i * 4, caller[i]);
    }
    public static uint Branch(ulong from, ulong to, bool call = false) =>
        (call ? 0x94000000u : 0x14000000u) | ((uint)(((long)to - (long)from) >> 2) & 0x03ffffffu);
    public bool IsFunctionStart(ulong address) => _starts.Contains(address);
    public ulong NextFunctionStart(ulong address) => _starts.FirstOrDefault(a => a > address);
    public bool IsNoReturn(ulong address) => NoReturn.Contains(address);
    public bool ShouldInline(ulong target) => AllowOutline && target == Outline;
    public CxxFunctionInfo? ExceptionInfo(ulong address) => Protected.Contains(address) ? new CxxFunctionInfo() : null;
    public CallShape? ShapeOf(ulong target)
    {
        int count = target switch { Host.MetadataInit or Host.ClassInit => 1, Host.FromException => 2, Host.InterfaceSlow => 3, _ => 0 };
        if (count == 0) return null;
        return new CallShape { Slots = Enumerable.Range(0, count).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList(),
            Returns = target is Host.MetadataInit or Host.ClassInit ? CallReturn.Void : CallReturn.Integer,
            IntResults = target == Host.FromException ? 2 : 1 };
    }
}
sealed class FixtureImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public FixtureImage(byte[] body)
    {
        MemoryBase = Context.Caller; Memory = new byte[4096]; Arch = CpuArch.Arm64; PointerSize = 8;
        body.CopyTo(Memory, checked((int)(Context.Outline - MemoryBase)));
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        FunctionTable.Add(new FunctionRange(Context.Caller, Context.Caller + 32, 0, false));
        FunctionTable.Add(new FunctionRange(Context.Outline, Context.End, 0, false));
    }
    public void Put(ulong address, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(address - MemoryBase)), 4), word);
}
