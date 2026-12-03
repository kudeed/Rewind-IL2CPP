using System.Collections;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

internal static partial class Program
{
    // Every positive starts at raw ARM64, uses the registered method's independently checked ABI, and
    // passes the actual private-frame, initializer, preserved-register and complete-graph proof.
    private static uint Adrp(int rd, ulong at, ulong page)
    {
        long pages = ((long)(page & ~0xFFFUL) - (long)(at & ~0xFFFUL)) >> 12;
        return 0x90000000U | ((uint)(pages & 3) << 29) | ((uint)((pages >> 2) & 0x7FFFF) << 5) | (uint)rd;
    }

    private static uint[] ClassGuardCode(ulong start, ulong helper = 0x7300, int slotOffset = 0,
        int flagOffset = 4, bool lowBit = false, bool wrongArgument = false, bool usedReturn = false) =>
    [
        SubSp(16), Str(0, 0), Str(30, 8),
        Adrp(9, start + 12, 0x9000),
        0xF9400000U | ((uint)(slotOffset / 8) << 10) | (9U << 5) | 10, // ldr x10,[x9,#slot]
        (lowBit ? 0x39400000U | ((uint)flagOffset << 10) : 0xB9400000U | ((uint)(flagOffset / 4) << 10)) |
            (10U << 5) | 11, // ldrb w11 or ldr w11,[klass,#flag]
        (lowBit ? 0x37000000U : 0x35000000U) | (3U << 5) | 11, // tbnz bit0 / cbnz: ready at +36
        Mov(0, wrongArgument ? 9 : 10), Bl(start + 32, helper),
        usedReturn ? 0xD503201FU : Ldr(0, 0),
        Add(0, 0, 1), Ldr(30, 8), AddSp(16), Ret,
    ];

    private static HelperInfo ClassHelper(HelperKind kind) =>
        new(kind, 1, false, kind == HelperKind.ClassInitSlow, "class-fixture");

    private static Fixture ClassFixture(uint[]? own = null, uint[]? copy = null, HelperInfo? helper = null)
    {
        var fixture = new Fixture(own ?? ClassGuardCode(0x1000), copy ?? ClassGuardCode(0x2000),
            classHelper: helper ?? ClassHelper(HelperKind.ClassInit));
        fixture.Analysis.Defaults.Slots[0x9000] = fixture.Method.DeclaringType;
        fixture.Analysis.Defaults.Slots[0x9008] = fixture.Method.DeclaringType;
        fixture.Analysis.Klass.Bitflags = 8;
        fixture.Image.Word64(0x9000, 0x9500);
        fixture.Image.Word64(0x9008, 0x9580);
        return fixture;
    }

    private static void ClassInitVoid()
    {
        var ordinary = ClassFixture();
        Check(Prove(ordinary, out string reason), "Actual void ClassInit and I32 CctorFinished guard prove through the full pipeline: " + reason);

        var slow = ClassFixture(helper: ClassHelper(HelperKind.ClassInitSlow));
        Check(Prove(slow, out reason), "Actual value-returning ClassInitSlow remains distinct and proves when its result is unused: " + reason);

        var direct = ClassInitialization(ordinary);
        object? identities = Normalize(ordinary, direct);
        Check(identities is IList { Count: 1 }, "The ordinary class helper has one complete initialization identity");
        object identity = ((IList)identities!)[0]!;
        Check((HelperKind)identity.GetType().GetProperty("Kind", All)!.GetValue(identity)! == HelperKind.ClassInit,
            "A void ClassInit identity preserves its actual kind");
        Check((ulong)identity.GetType().GetProperty("Target", All)!.GetValue(identity)! == 0x7300 &&
            (ulong)identity.GetType().GetProperty("Slot", All)!.GetValue(identity)! == 0x8000,
            "Identity retains the actual class helper target and exact metadata slot");

        void Reject(string name, Fixture fixture, string? reasonFragment = null)
        {
            bool proved = Prove(fixture, out string why);
            Check(!proved, "Full native proof rejects " + name);
            if (reasonFragment != null) Check(why.Contains(reasonFragment, StringComparison.Ordinal), name + " has a precise refusal: " + why);
        }
        Reject("a different known class slot", ClassFixture(copy: ClassGuardCode(0x2000, slotOffset: 8)),
            "initialization identity/order differs");
        Reject("a different same-kind helper target", ClassFixture(copy: ClassGuardCode(0x2000, helper: 0x7500)),
            "initialization identity/order differs");
        Reject("ClassInit versus ClassInitSlow", ClassFixture(copy: ClassGuardCode(0x2000, helper: 0x7400)),
            "initialization identity/order differs");
        Reject("an argument different from the guard klass", ClassFixture(copy: ClassGuardCode(0x2000, wrongArgument: true)));
        Reject("an unknown CctorFinished offset", ClassFixture(copy: ClassGuardCode(0x2000, flagOffset: 12)));
        Reject("a consumed void helper result", ClassFixture(copy: ClassGuardCode(0x2000, usedReturn: true)));
        Reject("a consumed Slow helper result", ClassFixture(copy: ClassGuardCode(0x2000, usedReturn: true),
            helper: ClassHelper(HelperKind.ClassInitSlow)));
        // This is deliberately not admitted for the new void helper, even when both native graphs match.
        // The historical Slow proof is the only path that knows initialized_and_no_error bit semantics.
        Reject("same void helper with unproved Bitflags low-bit semantics",
            ClassFixture(ClassGuardCode(0x1000, flagOffset: 8, lowBit: true),
                ClassGuardCode(0x2000, flagOffset: 8, lowBit: true)));

        var unknownSlot = ClassFixture();
        unknownSlot.Analysis.Defaults.Slots.Remove(0x9000);
        Reject("an unresolved metadata class slot", unknownSlot);
        var unknownFlag = ClassFixture();
        unknownFlag.Analysis.Klass.CctorFinished = 0;
        Reject("an unrecognized class layout", unknownFlag);

        foreach (var (name, helper) in new (string, HelperInfo)[]
        {
            ("void helper incorrectly returning a value", ClassHelper(HelperKind.ClassInit) with { ReturnsValue = true }),
            ("Slow helper incorrectly void", ClassHelper(HelperKind.ClassInitSlow) with { ReturnsValue = false }),
            ("wrong integer-argument count", ClassHelper(HelperKind.ClassInit) with { IntArgs = 2 }),
            ("floating argument", ClassHelper(HelperKind.ClassInit) with { FloatArgs = 1 }),
            ("double floating contract", ClassHelper(HelperKind.ClassInit) with { IsDouble = true }),
            ("return-buffer contract", ClassHelper(HelperKind.ClassInit) with { BufferFirst = true }),
            ("noreturn contract", ClassHelper(HelperKind.ClassInit) with { NoReturn = true }),
        })
            Reject(name, ClassFixture(helper: helper), "native preflight:");

        // Probe the actual failed-at-preflight observation, not another proof to fabricate a receipt.
        var malformed = ClassFixture(helper: ClassHelper(HelperKind.ClassInit) with { ReturnsValue = true });
        Type runType = ProofType.GetNestedType("ProofRun", All)!;
        object run = Activator.CreateInstance(runType, nonPublic: true)!;
        object?[] args = [malformed.Analysis, malformed.Method, 0x2000UL, run, null];
        Check(!(bool)Invoke("TryProveCore", args)!, "Malformed known helper fails the actual recorded proof");
        Check((int)runType.GetField("Lifts", All)!.GetValue(run)! == 0, "A native contract rejection causes no Lift");
        var observations = (IList)runType.GetField("Observations", All)!.GetValue(run)!;
        string trace = System.Text.Json.JsonSerializer.Serialize(observations);
        Check(trace.Contains("unknown or inconsistent native helper contract", StringComparison.Ordinal) &&
            trace.Contains("0x1020", StringComparison.Ordinal) && trace.Contains("ClassInit", StringComparison.Ordinal),
            "The same rejected proof names the exact native BL, helper kind and reason");

        var actual = ClassFixture();
        object successful = Activator.CreateInstance(runType, nonPublic: true)!;
        object?[] actualArgs = [actual.Analysis, actual.Method, 0x2000UL, successful, null];
        Check((bool)Invoke("TryProveCore", actualArgs)!, "The successful actual proof exposes its own bounded initialization receipt");
        Check((int)runType.GetField("Lifts", All)!.GetValue(successful)! == 2, "Receipt collection performs exactly the original two Lifts");
        string successTrace = System.Text.Json.JsonSerializer.Serialize(
            (IList)runType.GetField("Observations", All)!.GetValue(successful)!);
        Check(successTrace.Contains("cctor_finished_offset", StringComparison.Ordinal) &&
            successTrace.Contains("0x9000", StringComparison.Ordinal) &&
            successTrace.Contains("ClassInit", StringComparison.Ordinal),
            "The same-run trace includes class layout, actual slot resolution and accepted initializer identity");
    }
}
