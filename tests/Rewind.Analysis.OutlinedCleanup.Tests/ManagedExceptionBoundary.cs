using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    private sealed class BoundaryContext(ElfImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == Fixture.Caller || address == Fixture.Caller + 0x100;
        public ulong NextFunctionStart(ulong address) => address < Fixture.Caller + 0x100 ? Fixture.Caller + 0x100 : 0;
        public bool IsNoReturn(ulong target) => target is NativeBoundaryFixture.Resume or NativeBoundaryFixture.Terminate;
        public CallShape? ShapeOf(ulong target) => null;
    }

    // The real ARM64 lifter sees a typed managed catch, its selector test, a normal cleanup, and a foreign
    // cleanup reached by the rejected selector or by __cxa_end_catch's own cleanup-only LSDA entry.
    // The scanner is invoked directly so these tests isolate diagnostics from frame-lifetime expansion.
    private sealed class NativeBoundaryFixture
    {
        public readonly Fixture Data;
        public const ulong Begin = 0x2500, End = 0x2510, Allocate = 0x2520, Resume = 0x2530, Terminate = 0x2540;
        public const ulong NormalCall = Fixture.Caller + 0x84, OmittedCall = Fixture.Caller + 0xA4;

        public NativeBoundaryFixture(int selector = 1, int family = 0)
        {
            Data = new Fixture(family);
            for (ulong at = Fixture.Caller; at < Fixture.Caller + 0x100; at += 4) Data.Word(at, 0xD503201F);
            Data.Image.ImportStubs.Add(Begin, "__cxa_begin_catch");
            Data.Image.ImportStubs.Add(End, "__cxa_end_catch");
            Data.Image.ImportStubs.Add(Allocate, "__cxa_allocate_exception");
            W(0x00, 0xD10203FF); // sub sp, sp, #128
            W(0x08, Fixture.Bl(Fixture.Caller + 8, Fixture.InitTarget));
            W(0x0C, B(0x0C, 0x20));
            W(0x20, Fixture.Bl(Fixture.Caller + 0x20, Fixture.MoveTarget));
            W(0x24, B(0x24, 0x80));
            W(0x60, 0xAA0003F3); // mov x19, x0
            W(0x64, 0x7100003FU | ((uint)selector << 10)); // cmp w1, #selector
            W(0x68, 0x54000001U | (0x38U >> 2 << 5)); // b.ne +0x38 (foreign cleanup)
            W(0x6C, Fixture.Bl(Fixture.Caller + 0x6C, Begin));
            W(0x70, 0xF9400008); // ldr x8, [x0]
            W(0x74, 0xF9000BE8); // str x8, [sp, #16]
            W(0x78, Fixture.Bl(Fixture.Caller + 0x78, End));
            W(0x7C, B(0x7C, 0x80));
            W(0x80, 0x910043E0); // add x0, sp, #16
            W(0x84, Fixture.Bl(NormalCall, Data.Helper));
            W(0x88, 0x910203FF); // add sp, sp, #128
            W(0x8C, 0xD65F03C0);
            W(0x9C, 0xAA0003F3); // independent end_catch cleanup pad
            W(0xA0, 0x910043E0);
            W(0xA4, Fixture.Bl(OmittedCall, Data.Helper));
            W(0xA8, B(0xA8, 0xC0));
            W(0xC0, 0xAA1303E0);
            W(0xC4, Fixture.Bl(Fixture.Caller + 0xC4, Resume));
            W(0xE0, Fixture.Bl(Fixture.Caller + 0xE0, Terminate));
            Data.CallerTable.Lsda = 0x9000;
            Data.CallerTable.CallSites.Clear();
            Data.CallerTable.CallSites.AddRange([
                new(Fixture.Caller, Fixture.Caller + 0x20, 0, 0),
                new(Fixture.Caller + 0x20, Fixture.Caller + 0x24, Fixture.Caller + 0x60, 1, selector),
                new(Fixture.Caller + 0x24, Fixture.Caller + 0x78, 0, 0),
                new(Fixture.Caller + 0x78, Fixture.Caller + 0x7C, Fixture.Caller + 0x9C, 0),
                new(Fixture.Caller + 0x7C, Fixture.Caller + 0xA0, 0, 0),
                new(Fixture.Caller + 0xA0, Fixture.Caller + 0xA8, Fixture.Caller + 0xE0, 3, 2, true),
                new(Fixture.Caller + 0xA8, Fixture.Caller + 0x100, 0, 0)
            ]);
        }

        public void W(int offset, uint word) => Data.Word(Fixture.Caller + (ulong)offset, word);
        public static uint B(int from, int to) => 0x14000000U | ((uint)((to - from) >> 2) & 0x03FFFFFFU);
        public Function Lift() => new A64Lifter(new BoundaryContext(Data.Image)).Lift(Fixture.Caller);
        public void Scan(Function function) => typeof(OutlinedCleanups).GetMethod("UnrepresentedExceptionCleanups",
            BindingFlags.NonPublic | BindingFlags.Static)!.Invoke(null, [function, Data.Analysis, new HashSet<ulong> { Data.Helper }]);
        public static bool HasOmittedDiagnostic(Function function) => function.Problems.Any(p => p.Contains("0x30A4") && p.Contains("not represented by the lifter"));
        public static bool HasCall(Function function, ulong address) => function.Blocks.SelectMany(b => b.Nodes)
            .Any(n => !n.Dead && n.Op is Op.Call or Op.TailCall && n.Addr == address);
    }

    private static void ManagedExceptionBoundaryDelta()
    {
        for (int variant = 0; variant < 2; variant++)
        {
            var fixture = new NativeBoundaryFixture(selector: variant == 0 ? 1 : 7, family: variant);
            Function function = fixture.Lift();
            Check(function.Problems.Count == 0 && function.TryRegions.Count == 1, "The actual A64 lifter builds the typed managed catch");
            NativeExceptionFlowProof? proof = function.NativeExceptionFlow;
            Check(proof != null && proof.UnreachableCalls.Contains(NativeBoundaryFixture.OmittedCall), "Settled selector plus runtime-only cleanup entry produces the exact native call proof");
            Check(proof!.IsCurrentFor(function, fixture.Data.Image, fixture.Data.CallerTable) && proof.NativeSha256.Length == 64, "The proof is bound to the lifted function and native snapshot");
            Check(!proof.UnreachableCalls.Contains(NativeBoundaryFixture.NormalCall), "The normal cleanup is never classified outside managed flow");
            Check(NativeBoundaryFixture.HasCall(function, NativeBoundaryFixture.NormalCall) &&
                  !NativeBoundaryFixture.HasCall(function, NativeBoundaryFixture.OmittedCall), "The actual lifted body retains the managed cleanup and omits only the foreign path");
            string body = function.Dump();
            fixture.Scan(function);
            Check(!NativeBoundaryFixture.HasOmittedDiagnostic(function) && function.Dump() == body, "Consuming the proof changes no execution IR or existing diagnostics");
            DeadCode.Run(function);
            Check(proof.IsCurrentFor(function, fixture.Data.Image, fixture.Data.CallerTable), "A semantics-preserving IR transform retains the same native fact");
            Backing(function, "NativeExceptionFlow", null!);
            fixture.Scan(function);
            Check(NativeBoundaryFixture.HasOmittedDiagnostic(function), "Without the lifter-owned proof the original omitted-edge diagnostic is retained");
        }

        void Reject(string name, Action<NativeBoundaryFixture> alter)
        {
            var fixture = new NativeBoundaryFixture();
            alter(fixture);
            Function function = fixture.Lift();
            Check(function.NativeExceptionFlow?.UnreachableCalls.Contains(NativeBoundaryFixture.OmittedCall) != true, name + " cannot exclude the native cleanup");
            fixture.Scan(function);
            Check(NativeBoundaryFixture.HasOmittedDiagnostic(function), name + " retains the omitted cleanup diagnostic");
        }

        Reject("catch-all pad reachable from an ordinary managed call", f =>
        {
            f.Data.CallerTable.CallSites[0] = new(Fixture.Caller, Fixture.Caller + 8, 0, 0);
            f.Data.CallerTable.CallSites.Add(new(Fixture.Caller + 8, Fixture.Caller + 12, Fixture.Caller + 0xA0, 3, 2, true));
            f.Data.CallerTable.CallSites.Add(new(Fixture.Caller + 12, Fixture.Caller + 0x20, 0, 0));
        });
        Reject("mixed end_catch and ordinary throwing call in one cleanup-only site", f =>
        {
            f.W(0x74, Fixture.Bl(Fixture.Caller + 0x74, Fixture.InitTarget));
            f.Data.CallerTable.CallSites[2] = new(Fixture.Caller + 0x24, Fixture.Caller + 0x74, 0, 0);
            f.Data.CallerTable.CallSites[3] = new(Fixture.Caller + 0x74, Fixture.Caller + 0x7C, Fixture.Caller + 0x9C, 0);
        });
        Reject("missing LSDA coverage of an ordinary call", f => f.Data.CallerTable.CallSites.RemoveAt(0));
        Reject("ambiguous LSDA coverage", f => f.Data.CallerTable.CallSites.Add(new(Fixture.Caller + 8, Fixture.Caller + 12, 0, 0)));
        Reject("unknown reachable indirect jump", f => f.W(0x24, 0xD61F0120)); // br x9
        Reject("external canonical-pad trampoline", f =>
        {
            f.Data.Word(0x2800, NativeBoundaryFixture.B(-0x800, 0x60));
            f.Data.CallerTable.CallSites[1] = new(Fixture.Caller + 0x20, Fixture.Caller + 0x24, 0x2800, 1, 1);
        });
        Reject("internal pad whose intermediate canonical hop leaves the function", f =>
        {
            f.W(0x60, NativeBoundaryFixture.B(0x60, -0x800));
            f.Data.Word(0x2800, NativeBoundaryFixture.B(-0x800, 0x64));
        });

        // A normal branch into the same catch-all cleanup must also remain native/unsupported; it is present
        // in lifted IR, so the omitted-edge scanner is not responsible for this separate ExceptionEdge guard.
        var ordinary = new NativeBoundaryFixture();
        ordinary.W(0x24, NativeBoundaryFixture.B(0x24, 0xA0));
        Function normalEntry = ordinary.Lift();
        Check(normalEntry.NativeExceptionFlow?.UnreachableCalls.Contains(NativeBoundaryFixture.OmittedCall) != true &&
              NativeBoundaryFixture.HasCall(normalEntry, NativeBoundaryFixture.OmittedCall), "Ordinary control flow into catch-all cleanup is represented and never exempted");
        Node normalCall = normalEntry.Blocks.SelectMany(b => b.Nodes).Single(n => !n.Dead && n.Op == Op.Call && n.Addr == NativeBoundaryFixture.OmittedCall);
        object?[] arguments = [normalEntry, ordinary.Data.Analysis, normalCall, null];
        bool edgeAllowed = (bool)typeof(OutlinedCleanups).GetMethod("ExceptionEdge", BindingFlags.NonPublic | BindingFlags.Static)!.Invoke(null, arguments)!;
        Check(!edgeAllowed && arguments[3] != null, "The existing catch-all expansion guard still rejects a represented managed-reachable caller");

        void Stale(string name, Action<NativeBoundaryFixture, Function> alter)
        {
            var fixture = new NativeBoundaryFixture();
            Function function = fixture.Lift();
            NativeExceptionFlowProof proof = function.NativeExceptionFlow ?? throw new InvalidOperationException("positive proof missing");
            alter(fixture, function);
            Check(!proof.IsCurrentFor(function, fixture.Data.Image, fixture.Data.CallerTable), name + " invalidates the proof");
            fixture.Scan(function);
            Check(NativeBoundaryFixture.HasOmittedDiagnostic(function), name + " cannot hide the omitted-edge diagnostic");
        }
        Stale("native bytes changed after lifting", (f, _) => f.W(0x10, 0xD503205F));
        Stale("LSDA contents changed after lifting", (f, _) => f.Data.CallerTable.CallSites.Add(new(Fixture.Caller + 0xD0, Fixture.Caller + 0xD4, 0, 0)));
        Stale("runtime import binding changed after lifting", (f, _) => f.Data.Image.ImportStubs[NativeBoundaryFixture.End] = "ordinary_program_call");

        var owned = new NativeBoundaryFixture();
        Function original = owned.Lift();
        NativeExceptionFlowProof ownedProof = original.NativeExceptionFlow ?? throw new InvalidOperationException("positive proof missing");
        var clone = new Function { Address = original.Address, End = original.End, Regs = original.Regs };
        Backing(clone, "NativeExceptionFlow", ownedProof);
        Check(!ownedProof.IsCurrentFor(clone, owned.Data.Image, owned.Data.CallerTable), "Copying a proof to another Function, including an inline clone, is rejected");
        owned.Scan(clone);
        Check(NativeBoundaryFixture.HasOmittedDiagnostic(clone), "A clone cannot inherit omission rights from its source function");
        var otherImage = new NativeBoundaryFixture();
        Check(!ownedProof.IsCurrentFor(original, otherImage.Data.Image, otherImage.Data.CallerTable), "A different ELF object cannot reuse the proof even for identical bytes");
        original.End -= 4;
        Check(!ownedProof.IsCurrentFor(original, owned.Data.Image, owned.Data.CallerTable), "A changed native function extent invalidates the proof");
    }
}
