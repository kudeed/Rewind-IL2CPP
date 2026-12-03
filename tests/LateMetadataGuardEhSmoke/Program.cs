using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

internal static class Program
{
    private static int positive, negative;
    private static void Main()
    {
        Accept("ordinary metadata guard", new GuardFixture());
        Accept("guard outside unrelated EH", new GuardFixture(withEh: true));
        Accept("TBZ low-bit metadata flag", new GuardFixture(bitTest: true));
        Accept("TBNZ low-bit metadata flag", new GuardFixture(bitTest: true, nonzero: true));
        Accept("multiple exact metadata initializers", new GuardFixture(additionalInitCalls: 2));
        Reject("guard inside protected scope", new GuardFixture(withEh: true, guardScope: 0));
        Reject("cold arm inside protected scope", new GuardFixture(withEh: true, coldScope: 0));
        Reject("warm continuation inside handler scope", new GuardFixture(withEh: true, warmScope: 1));
        Reject("extra cold-arm store", new GuardFixture(extraStore: true));
        Reject("extra cold-arm call", new GuardFixture(extraCall: true));
        Reject("unresolved metadata slot", new GuardFixture(resolveSlot: false));
        Reject("non-writable flag", new GuardFixture(writable: false));
        Reject("non-byte load", new GuardFixture(wrongLoad: true));
        Reject("wrong native store opcode", new GuardFixture(wrongStore: true));
        Reject("second cold predecessor", new GuardFixture(extraPred: true));
        Reject("payload bit is not an initialization flag", new GuardFixture(bitTest: true, bitMask: 2));
        Reject("mixed helper in multi-call cold path", new GuardFixture(additionalInitCalls: 1, wrongExtraHelper: true));
        Reject("unresolved metadata slot in multi-call cold path", new GuardFixture(additionalInitCalls: 1, invalidExtraSlot: true));
        Console.WriteLine($"LATE_METADATA_GUARD_EH_SMOKE_PASS positive={positive} negative={negative}");
    }

    private static void Accept(string label, GuardFixture f)
    {
        var result = new Normalizer(f.Analysis).Run(f.Function);
        if (!result.ReceiverNotes.Any(x => x.Contains("proven late metadata initialization guards", StringComparison.Ordinal)))
            throw new InvalidOperationException(label + ": guard was not proved");
        if (f.Guard.Terminator is { Op: Op.Branch })
            throw new InvalidOperationException(label + ": proven branch was not folded");
        positive++;
    }

    private static void Reject(string label, GuardFixture f)
    {
        var result = new Normalizer(f.Analysis).Run(f.Function);
        if (result.ReceiverNotes.Any(x => x.Contains("proven late metadata initialization guards", StringComparison.Ordinal)))
            throw new InvalidOperationException(label + ": unsafe guard accepted");
        if (f.Guard.Terminator is not { Op: Op.Branch })
            throw new InvalidOperationException(label + ": rejected branch was rewritten");
        negative++;
    }

    private sealed class GuardFixture
    {
        private const ulong Flag = 0x2000, Slot = 0x3000, Helper = 0x9000;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        internal readonly Block Guard = new() { Id = 0, Start = 0x1000, End = 0x1010 };
        internal readonly Block Cold = new() { Id = 1, Start = 0x1010, End = 0x1020 };
        internal readonly Block Warm = new() { Id = 2, Start = 0x1020, End = 0x1030 };

        internal GuardFixture(bool withEh = false, int guardScope = -1, int coldScope = -1,
            int warmScope = -1, bool extraStore = false, bool extraCall = false,
            bool resolveSlot = true, bool writable = true, bool wrongLoad = false,
            bool wrongStore = false, bool extraPred = false, bool bitTest = false,
            bool nonzero = false, int bitMask = 1, int additionalInitCalls = 0,
            bool wrongExtraHelper = false, bool invalidExtraSlot = false)
        {
            var source = new Fixture(false, Use.FirstOnly);
            Analysis = source.Analysis;
            NativeImage image = source.Model.Image;
            byte[] memory = new byte[0x3000];
            typeof(NativeImage).GetField("Memory", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(image, memory);
            typeof(NativeImage).GetField("MemoryBase", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(image, 0x1000UL);
            image.Sections.Add(new ImageSection(".text", 0x1000, 0x100, SectionFlags.Read | SectionFlags.Execute));
            image.Sections.Add(new ImageSection(".data", 0x2000, 0x100,
                SectionFlags.Read | (writable ? SectionFlags.Write : SectionFlags.None)));
            image.Sections.Add(new ImageSection(".metadata", 0x3000, 0x100, SectionFlags.Read));
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(0), wrongLoad ? 0xb9400000u : 0x39400000u);
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(8 + 4 * additionalInitCalls),
                wrongStore ? 0xb9000000u : 0x39000000u);
            if (resolveSlot)
                for (int i = 0; i <= additionalInitCalls; i++)
                    if (!(invalidExtraSlot && i == additionalInitCalls && i != 0))
                        Analysis.Defaults.Slots[Slot + (ulong)(8 * i)] = source.Host;
            Analysis.Helpers.Add(Helper, new HelperInfo(HelperKind.MetadataInit, 1, false, false, "fixture metadata init"));

            Guard.Scope = guardScope;
            Cold.Scope = coldScope;
            Warm.Scope = warmScope;
            Function.Blocks = [Guard, Cold, Warm];
            if (withEh) Function.TryRegions.Add(new TryRegionInfo { Index = 0, Funclet = 0x1080 });

            Node Add(Block b, Op op, VT type, params Node[] inputs)
            {
                var n = new Node { Op = op, Type = type, In = inputs, Block = b,
                    Addr = b == Guard ? 0x1000UL : b == Cold ? 0x1004UL : 0x1020UL };
                b.Nodes.Add(n);
                return n;
            }
            Node Const(Block b, long value, VT type = VT.I64) => Add(b, Op.Const, type);
            Node C(Block b, long value, VT type = VT.I64)
            {
                Node n = Const(b, value, type); n.Imm = value; return n;
            }
            Node Address(Block b) => Add(b, Op.Add, VT.I64,
                C(b, (long)(Flag & ~0xffUL)), C(b, (long)(Flag & 0xff)));

            Node flag = Add(Guard, Op.Load, wrongLoad ? VT.I32 : VT.I8, Address(Guard));
            Node tested = flag;
            if (bitTest)
            {
                Node extended = Add(Guard, Op.ZExt, VT.I32, flag);
                tested = Add(Guard, Op.And, VT.I32, extended, C(Guard, bitMask, VT.I32));
            }
            Node condition = Add(Guard, nonzero ? Op.CmpNe : Op.CmpEq, VT.I1,
                tested, C(Guard, 0, tested.Type));
            Add(Guard, Op.Branch, VT.None, condition);

            Node slot = C(Cold, (long)Slot);
            Node call = Add(Cold, Op.Call, VT.None, slot);
            call.Addr = 0x1004;
            call.Aux = new CallInfo { Target = Helper, Slots = [new(ArgSlotKind.IntReg, 0)] };
            for (int i = 1; i <= additionalInitCalls; i++)
            {
                Node extraSlot = C(Cold, (long)(Slot + (ulong)(8 * i)));
                Node extra = Add(Cold, Op.Call, VT.None, extraSlot);
                extra.Addr = (ulong)(0x1004 + 4 * i);
                extra.Aux = new CallInfo { Target = wrongExtraHelper && i == additionalInitCalls
                    ? Helper + 1 : Helper, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }
            Node one = Add(Cold, Op.Trunc, VT.I8, C(Cold, 1, VT.I32));
            Node store = Add(Cold, Op.Store, VT.None, Address(Cold), one);
            store.Addr = (ulong)(0x1008 + 4 * additionalInitCalls);
            if (extraStore) Add(Cold, Op.Store, VT.None, Address(Cold), C(Cold, 0, VT.I8));
            if (extraCall)
            {
                Node second = Add(Cold, Op.Call, VT.None, slot);
                second.Aux = new CallInfo { Target = Helper, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }
            Add(Cold, Op.Jump, VT.None);
            Add(Warm, Op.Return, VT.None);
            Guard.Succs.AddRange(nonzero ? [Warm, Cold] : [Cold, Warm]);
            Cold.Preds.Add(Guard);
            Cold.Succs.Add(Warm);
            Warm.Preds.AddRange([Guard, Cold]);
            if (extraPred)
            {
                Block other = new() { Id = 3, Start = 0x1030, End = 0x1040 };
                Function.Blocks.Add(other);
                other.Succs.Add(Cold);
                Cold.Preds.Add(other);
            }
        }
    }
}

internal static class HirRunner { internal const long FirstValue = 1; internal const long SecondValue = 2; }
