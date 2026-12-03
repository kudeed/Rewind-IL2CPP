using System.Buffers.Binary;
using System.Security.Cryptography;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

void Check(bool condition, string message)
{
    if (!condition) throw new InvalidDataException(message);
}

Function Lift(CodeImage image, CallShape? shape = null, CallReturn returns = CallReturn.Unknown)
{
    Function fn = new A64Lifter(new Context(image, shape, returns)).Lift(image.Entry);
    Check(fn.Problems.Count == 0, "Original lifting failed: " + string.Join("; ", fn.Problems));
    return fn;
}

Node StoreValue(Function fn, ulong address, int ordinal = 0)
    => fn.Blocks.SelectMany(block => block.Nodes)
         .Where(node => !node.Dead && node.Op == Op.Store && node.Addr == address)
         .ElementAt(ordinal).In[1];

void Projection(Node value, Node call, int result, string message)
    => Check(value is { Op: Op.Proj, In.Length: 1 } && value.Imm == result && ReferenceEquals(value.In[0], call), message);

// Two consecutive unknown calls must retain each original x1 snapshot separately.
var unknown = Lift(new CodeImage(0x1000, new uint[] { 0xd63f0100, 0xa9000660, 0xd63f0100, 0xa9010660, 0xf9001262, 0xd65f03c0 }));
var calls = unknown.Blocks.SelectMany(block => block.Nodes).Where(node => node.Op == Op.Call).ToArray();
Check(calls.Length == 2, "Expected both original indirect calls");
for (int i = 0; i < calls.Length; i++)
{
    ulong address = 0x1004UL + (ulong)i * 8;
    Projection(StoreValue(unknown, address), calls[i], CallResult.IntReturn, "First word must come from its original call");
    Projection(StoreValue(unknown, address, 1), calls[i], CallResult.IntReturn2, "Second word must come from the same original call");
}
Check(StoreValue(unknown, 0x1010).Op == Op.Undef, "x2 is caller-clobbered, never an invented additional return");

uint[] direct = [0x94000040, 0xa9000660, 0xd65f03c0];
var cases = new (CallReturn Kind, int IntegerResults, bool X0, bool X1)[]
{
    (CallReturn.Integer, 1, true, false),
    (CallReturn.Integer, 2, true, true),
    (CallReturn.Void, 2, false, false),
    (CallReturn.Float, 2, false, false),
    (CallReturn.Double, 2, false, false),
    (CallReturn.Unknown, 1, true, true),
};
foreach (var test in cases)
{
    var fn = Lift(new CodeImage(0x1000, direct), new CallShape { Returns = test.Kind, IntResults = test.IntegerResults, Slots = [] });
    var call = fn.Blocks.SelectMany(block => block.Nodes).Single(node => node.Op == Op.Call);
    for (int word = 0; word < 2; word++)
    {
        Node value = StoreValue(fn, 0x1004, word);
        bool present = word == 0 ? test.X0 : test.X1;
        if (present) Projection(value, call, word == 0 ? CallResult.IntReturn : CallResult.IntReturn2, "Known/unknown result contract differs");
        else Check(value.Op == Op.Undef, "Known scalar/void/FP ABI must not acquire a GP-pair return");
    }
}
var knownScalar = Lift(new CodeImage(0x1000, direct), returns: CallReturn.Integer);
Check(StoreValue(knownScalar, 0x1004, 1).Op == Op.Undef, "A known integer runtime return without an argument shape remains one word");
var unknownDirect = Lift(new CodeImage(0x1000, direct));
Check(StoreValue(unknownDirect, 0x1004, 1).Op == Op.Proj, "An unknown direct target also retains the second result");

if (args.Length != 1) throw new ArgumentException("Expected exact original30409 native bytes path");
byte[] original = File.ReadAllBytes(args[0]);
Check(original.Length == 0xe0 && Convert.ToHexStringLower(SHA256.HashData(original)) == "98e1a89fcd2e81f8353d27a4268ce86bb97ddd0e5c1ef2a126e920c849a7e394",
      "Original30409 native range changed");
var actual = Lift(new CodeImage(0x2cf31c0, original));
foreach (var (address, storeAddress) in new (ulong, ulong)[] { (0x2cf3238, 0x2cf3240), (0x2cf3284, 0x2cf3288) })
{
    Node call = actual.Blocks.SelectMany(block => block.Nodes).Single(node => node.Op == Op.Call && node.Addr == address);
    Projection(StoreValue(actual, storeAddress, 1), call, CallResult.IntReturn2,
               "Actual Span/NativeArray second word must retain its original call result");
}
Console.WriteLine("UNKNOWN_PAIR_RETURN256_PASS original30409 Span/NativeArray x1 snapshots; consecutive calls; unknown direct; known scalar/pair/void/FP contracts; x2 clobber");

sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public ulong Entry => MemoryBase;
    public int ByteLength => Memory.Length;
    public CodeImage(ulong start, uint[] words) : this(start, Bytes(words)) { }
    public CodeImage(ulong start, byte[] bytes)
    {
        Arch = CpuArch.Arm64;
        PointerSize = 8;
        MemoryBase = start;
        Memory = bytes;
        Sections.Add(new ImageSection(".text", start, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
    }
    private static byte[] Bytes(uint[] words)
    {
        byte[] bytes = new byte[words.Length * 4];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), words[i]);
        return bytes;
    }
}

sealed class Context(CodeImage image, CallShape? shape, CallReturn returns) : ILiftContext
{
    public NativeImage Image => image;
    public bool IsFunctionStart(ulong address) => address == image.Entry;
    public ulong NextFunctionStart(ulong address) => image.Entry + (ulong)image.ByteLength;
    public bool IsNoReturn(ulong address) => false;
    public CallShape? ShapeOf(ulong address) => shape;
    public CallReturn ReturnOf(ulong address) => returns;
}
