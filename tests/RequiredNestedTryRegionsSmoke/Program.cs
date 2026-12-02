using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

static void Check(bool condition, string message)
{
    if (!condition) throw new InvalidDataException(message);
}

var good = Plan();
Check(good.Accepted, "Nested catch protection must produce nested regions: " + good.Error);
Check(good.Fn.TryRegions.Count == 2 && good.Fn.TryRegions[0].Outer == 2 &&
    good.Fn.TryRegions[1].Outer == -1, "Inner catch must remain protected by the outer try");
Check(good.Inner.Scope == 0 && good.After.Scope == 2, "Protected calls must retain their distinct scopes");
Check(good.InnerHandler.Scope == 1 && good.OuterHandler.Scope == 3, "Handlers must retain distinct catch scopes");
var outerGate = good.Entry.Succs.Single();
var innerGate = outerGate.Succs[1];
Check(outerGate.Scope == -1 && innerGate.Scope == 2 && innerGate.Succs[1] == good.Inner,
    "Shared entry must enter outer and inner gates in order");
Check(good.Inner.Preds.SequenceEqual(new[] { innerGate }), "No stale predecessor may bypass either gate");
var cycle = Plan(cyclic: true);
Check(!cycle.Accepted && cycle.Error == "cyclic protection of catch handlers",
    "Cyclic handler protection must be rejected explicitly");
var bypass = Plan(bypass: true);
Check(!bypass.Accepted && bypass.Error != null, "An unprotected entry bypass must not acquire a try scope");
Console.WriteLine("NESTED_TRY_REGIONS_PASS enclosure shared-entry cycle bypass");

static (bool Accepted, string? Error, Function Fn, Block Entry, Block Inner, Block After,
    Block InnerHandler, Block OuterHandler) Plan(bool cyclic = false, bool bypass = false)
{
    const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    var image = new CodeImage();
    var lifter = new A64Lifter(new Context(image));
    var fn = new Function { Address = 0x1000, End = 0x4000, Regs = RegisterModel.Arm64 };
    var raw = new Dictionary<Block, A64Block>();
    Block Add(ulong at, uint word)
    {
        var block = new Block { Id = fn.Blocks.Count, Start = at, End = at + 4, Scope = -1 };
        fn.Blocks.Add(block); image.Word(at, word);
        raw.Add(block, new A64Block { Start = at, End = BlockEnd.FallThrough,
            Instructions = [A64Decoder.Decode(word, at)] });
        return block;
    }
    uint Call(ulong at, ulong target) => 0x94000000u | (uint)((long)(target - at) / 4) & 0x03ffffffu;
    void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    var entry = Add(0x1000, 0xd503201f); // nop
    var inner = Add(0x1010, Call(0x1010, 0x8000));
    var after = Add(0x1020, Call(0x1020, 0x8000));
    var exit = Add(0x1030, 0xd65f03c0); raw[exit].End = BlockEnd.Return;
    var innerPad = Add(0x2000, Call(0x2000, 0x9000)); // begin catch
    var innerCall = Add(0x2010, Call(0x2010, 0x8000));
    var innerEnd = Add(0x2020, Call(0x2020, 0x9010)); // end catch
    var outerPad = Add(0x3000, Call(0x3000, 0x9000));
    var outerCall = Add(0x3010, Call(0x3010, 0x8000));
    var outerEnd = Add(0x3020, Call(0x3020, 0x9010));
    Edge(entry, inner); Edge(inner, after); Edge(after, exit);
    Edge(innerPad, innerCall); Edge(innerCall, innerEnd); Edge(innerEnd, after);
    Edge(outerPad, outerCall); Edge(outerCall, outerEnd); Edge(outerEnd, exit);
    if (bypass) Edge(entry, after);
    var table = new ItaniumExceptionTable { CallSites = [
        new(0x1010, 0x1014, 0x2000, 1, 1),
        new(0x1020, 0x1024, 0x3000, 1, 1),
        new(0x2010, 0x2014, 0x3000, 1, 1)] };
    if (cyclic) table.CallSites.Add(new(0x3010, 0x3014, 0x2000, 1, 1));
    typeof(A64Lifter).GetField("_fn", hidden)!.SetValue(lifter, fn);
    typeof(A64Lifter).GetField("_beginCatch", hidden)!.SetValue(lifter, 0x9000UL);
    typeof(A64Lifter).GetField("_endCatch", hidden)!.SetValue(lifter, 0x9010UL);
    bool accepted = (bool)typeof(A64Lifter).GetMethod("PlanRegions", hidden)!.Invoke(lifter,
        [table, new List<ulong> { 0x2000, 0x3000 }, raw, fn.Blocks.ToDictionary(b => b.Start)])!;
    string? error = (string?)typeof(A64Lifter).GetField("_ehFailure", hidden)!.GetValue(lifter);
    return (accepted, error, fn, entry, inner, after, innerPad, outerPad);
}

sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public CodeImage()
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x9000];
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
    public void Word(ulong at, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(at - MemoryBase), 4), word);
}
sealed class Context(NativeImage image) : ILiftContext
{
    public NativeImage Image => image;
    public bool IsFunctionStart(ulong address) => address == 0x1000;
    public ulong NextFunctionStart(ulong address) => 0x4000;
    public bool IsNoReturn(ulong address) => false;
    public CallShape? ShapeOf(ulong address) => null;
}
