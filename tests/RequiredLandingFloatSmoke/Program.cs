using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
static void Check(bool condition, string message)
{
    if (!condition) throw new InvalidDataException(message);
}
static CallShape ClosedVoid() => new()
{
    Returns = CallReturn.Void, Slots = [], FramePointeeBytes = [], MayReturnFrameAddress = false
};
static A64Instruction Load(ulong pc, byte register, long offset = 16) => new()
{
    Op = A64Op.Ldr, Address = pc, Rd = register, Rn = A64Instruction.Sp,
    Vector = true, Size = 4, Mode = A64Mode.Offset, Imm = offset
};
var equivalent = typeof(A64Lifter).GetMethod("SameLandingFloatSetup", Hidden)
    ?? throw new MissingMethodException("SameLandingFloatSetup");
foreach (string scenario in new[] { "saved", "copy-chain", "unknown-shape", "unknown-footprint", "may-return",
    "volatile", "different-cell", "overwritten-cell", "changed-sp", "outgoing-stack", "incoming-cell",
    "intervening-call", "unknown-instruction", "extra-prefix-load", "missing-call", "different-predecessor",
    "frame-atomic-escape", "frame-bitfield" })
{
    var context = new Context(new CodeImage([0xb9400001, 0xd65f03c0])) { Shape = ClosedVoid() };
    var lifter = new A64Lifter(context);
    var entry = new Block { Id = 0, Start = 0x1000 };
    var pad = new Block { Id = 1, Start = 0x2000 };
    var fn = new Function { Address = entry.Start };
    fn.Blocks.AddRange([entry, pad]);
    typeof(A64Lifter).GetField("_fn", Hidden)!.SetValue(lifter, fn);
    byte saved = scenario == "volatile" ? (byte)7 : (byte)8;
    var raw = new Dictionary<Block, A64Block>
    {
        [entry] = new() { Start = entry.Start, Instructions =
        [
            new() { Op = A64Op.SubImm, Address = 0x1000, Rd = A64Instruction.Sp, Rn = A64Instruction.Sp, Is64 = true, Imm = 32 },
            Load(0x1004, saved),
            new() { Op = A64Op.Nop, Address = 0x1008 },
            new() { Op = A64Op.Bl, Address = 0x100c, Target = 0x5000 }
        ] },
        [pad] = new() { Start = pad.Start }
    };
    var primary = new List<A64Instruction> { Load(0x2100, 0) };
    var alternate = new List<A64Instruction>
    {
        new() { Op = A64Op.FMov, Address = 0x2000, Rd = 0, Rn = saved, FpSize = 4 }
    };
    var table = new ItaniumExceptionTable { CallSites = [new(0x100c, 0x1010, pad.Start, 1, 1)] };
    switch (scenario)
    {
        case "frame-atomic-escape":
        case "frame-bitfield":
            raw[entry].Instructions =
            [
                raw[entry].Instructions[0],
                new() { Op = A64Op.AddImm, Address = 0x1004, Rd = 19, Rn = A64Instruction.Sp, Is64 = true },
                Load(0x1008, saved),
                new() { Op = scenario == "frame-atomic-escape" ? A64Op.Stlr : A64Op.Bfm,
                    Address = 0x100c, Rd = 19, Rn = 2, Rm = 3, Ra = 4, Is64 = true, Size = 8 },
                new() { Op = A64Op.Bl, Address = 0x1010, Target = 0x5000 }
            ];
            table.CallSites[0] = new(0x1010, 0x1014, pad.Start, 1, 1);
            break;
        case "copy-chain":
            raw[entry].Instructions[1] = Load(0x1004, 9);
            raw[entry].Instructions[2] = new() { Op = A64Op.FMov, Address = 0x1008, Rd = 8, Rn = 9, FpSize = 4 };
            break;
        case "unknown-shape": context.Shape = null; break;
        case "unknown-footprint": context.Shape!.FramePointeeBytes = null; break;
        case "may-return": context.Shape!.MayReturnFrameAddress = true; break;
        case "different-cell": primary[0] = Load(0x2100, 0, 12); break;
        case "overwritten-cell":
            raw[entry].Instructions[2] = new() { Op = A64Op.Str, Address = 0x1008, Rd = 0,
                Rn = A64Instruction.Sp, Size = 4, Mode = A64Mode.Offset, Imm = 16 };
            break;
        case "changed-sp":
            raw[entry].Instructions[2] = new() { Op = A64Op.SubImm, Address = 0x1008,
                Rd = A64Instruction.Sp, Rn = A64Instruction.Sp, Is64 = true, Imm = 16 };
            break;
        case "outgoing-stack": context.Shape!.Slots = [new(ArgSlotKind.Stack, 2)]; break;
        case "incoming-cell":
            raw[entry].Instructions[1] = Load(0x1004, saved, 32);
            primary[0] = Load(0x2100, 0, 32);
            break;
        case "intervening-call":
            raw[entry].Instructions[2] = new() { Op = A64Op.Bl, Address = 0x1008, Target = 0x5000 };
            break;
        case "unknown-instruction": raw[entry].Instructions[2] = new() { Op = A64Op.Unknown, Address = 0x1008 }; break;
        case "extra-prefix-load": primary.Add(Load(0x2104, 1)); break;
        case "missing-call": table.CallSites.Clear(); break;
        case "different-predecessor":
            var other = new Block { Id = 2, Start = 0x1100 };
            fn.Blocks.Add(other);
            entry.Succs.Add(other); other.Preds.Add(entry);
            raw[other] = new() { Start = other.Start, Instructions =
                [Load(0x1100, 8, 12), new() { Op = A64Op.Bl, Address = 0x1104, Target = 0x5000 }] };
            table.CallSites.Add(new(0x1104, 0x1108, pad.Start, 1, 1));
            break;
    }
    bool result = (bool)equivalent.Invoke(lifter, [primary, alternate, pad.Start, table, raw,
        fn.Blocks.ToDictionary(b => b.Start)])!;
    Check(result == (scenario is "saved" or "copy-chain"), "Landing float proof: " + scenario);
}

// Inspect native borrowed-pointer uses, rather than trusting only ABI extents.
var borrow = typeof(A64Lifter).GetMethod("LandingBorrowDoesNotEscape", Hidden)
    ?? throw new MissingMethodException("LandingBorrowDoesNotEscape");
foreach (var (name, word, returns, expected) in new[]
{
    ("bounded-read", 0xb9400001U, CallReturn.Void, true), // ldr w1,[x0]
    ("outside-footprint", 0xb9400401U, CallReturn.Void, false), // ldr w1,[x0,#4]
    ("pointer-store", 0xf9000020U, CallReturn.Void, false), // str x0,[x1]
    ("pointer-return", 0xd503201fU, CallReturn.Integer, false), // nop; ret
    ("pointer-truncate", 0x2a0003e1U, CallReturn.Void, false), // mov w1,w0
    ("atomic-pointer-store", 0xc89ffc20U, CallReturn.Void, false), // stlr x0,[x1]
    ("bitfield-old-destination", 0xb3407c20U, CallReturn.Void, false), // bfxil x0,x1,#0,#32
    ("system-call", 0xd4000001U, CallReturn.Void, false), // svc #0
    ("unknown-native", 0x00000000U, CallReturn.Void, false)
})
{
    var context = new Context(new CodeImage([word, 0xd65f03c0])) { Shape = ClosedVoid() };
    context.Shape!.Returns = returns;
    var lifter = new A64Lifter(context);
    bool result = (bool)borrow.Invoke(lifter, [0x4000UL, (byte)0, 4])!;
    Check(result == expected, "Borrow proof: " + name);
}
Console.WriteLine("LANDING_FLOAT_PASS prefix-scenarios=18 borrow-scenarios=9");

sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public CodeImage(uint[] words)
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x4000; Memory = new byte[words.Length * 4];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i * 4), words[i]);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
sealed class Context(NativeImage image) : ILiftContext
{
    public CallShape? Shape;
    public NativeImage Image => image;
    public bool IsFunctionStart(ulong address) => address is 0x4000 or 0x4008 or 0x5000;
    public ulong NextFunctionStart(ulong address) => address < 0x4000 ? 0x4000UL : address < 0x4008 ? 0x4008UL : 0x5000UL;
    public bool IsNoReturn(ulong address) => false;
    public CallShape? ShapeOf(ulong address) => Shape;
}
