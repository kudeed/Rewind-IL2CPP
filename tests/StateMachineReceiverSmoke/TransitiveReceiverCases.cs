using System.Buffers.Binary;
using System.Globalization;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Binary;

internal static class TransitiveReceiverCases
{
    private const uint Ret = 0xD65F03C0, Kill = 0xD2800000;
    private const ulong Root = 0x1000, Child = 0x1100;
    private static uint Bl(ulong at, ulong to) => 0x94000000u | ((uint)((long)to - (long)at) >> 2 & 0x03FFFFFFu);

    internal static void Run()
    {
        Case("one exact call", [Bl(Root, Child), Ret], [Kill, Ret], true);
        Case("read before nested call", [0xAA0003F3u, Bl(Root + 4, Child), Ret], [Kill, Ret], false);
        Case("nested receiver read", [Bl(Root, Child), Ret], [0xAA0003F3u, Kill, Ret], false);
        Case("nested void return is no overwrite", [Bl(Root, Child), Ret], [Ret], false, allowVoid: true);
        Case("nested one path returns unchanged", [Bl(Root, Child), Ret], [0xB4000061u, Kill, Ret, Ret], false);
        Case("nested every path overwrites", [Bl(Root, Child), Ret], [0xB4000061u, Kill, Ret, Kill, Ret], true);
        Case("nested guard consumes x0", [Bl(Root, Child), Ret], [0xB4000060u, Kill, Ret, Kill, Ret], false);
        Case("nested unknown instruction", [Bl(Root, Child), Ret], [0u, Kill, Ret], false);
        Case("indirect call is not proof", [0xD63F0100u, Ret], [Kill, Ret], false);
        Case("unknown direct target", [Bl(Root, Child + 0x80), Ret], [Kill, Ret], false);
        Case("cyclic calls", [Bl(Root, Child), Ret], [Bl(Child, Root), Ret], false);
        Case("caller saved convention alone is insufficient", [Bl(Root, Child), Kill, Ret], [Ret], false);
        foreach (int depth in new[] { 4, 5 })
        {
            var image = new ProofImage();
            for (int n = 0; n <= depth; n++)
            {
                ulong at = Root + (ulong)n * 0x100;
                image.Add(at, n == depth ? [Kill, Ret] : [Bl(at, at + 0x100), Ret]);
            }
            Program.Check(Arm64ReceiverProof.IsUnusedThroughCalls(image, Root, Root + 8, image.Range) == (depth == 4),
                "bounded transitive depth " + depth);
            Program.Check(!Arm64ReceiverProof.IsUnusedThroughCalls(image, Root, Root + 4, image.Range),
                "root must use its complete exact unwind range");
        }
        Pipeline(false, false);
        Pipeline(true, false);
        Pipeline(false, true);
    }

    private static void Case(string name, uint[] root, uint[] child, bool expected, bool allowVoid = false)
    {
        var image = new ProofImage(); image.Add(Root, root); image.Add(Child, child);
        Program.Check(!Arm64ReceiverProof.IsUnused(image, Root, Root + (ulong)root.Length * 4, allowVoidReturn: allowVoid),
            name + ": original single-body proof remains conservative");
        Program.Check(Arm64ReceiverProof.IsUnusedThroughCalls(image, Root, Root + (ulong)root.Length * 4,
            image.Range, allowVoidReturn: allowVoid) == expected, name + ": bounded all-path proof");
    }

    // Optional private evidence is supplied explicitly by the caller. No game
    // bytes, game method names, native addresses, or default paths live here.
    internal static void CheckNativeEvidence(string casesPath)
    {
        using JsonDocument cases = JsonDocument.Parse(File.ReadAllText(casesPath));
        string evidencePath = Path.Combine(Path.GetDirectoryName(Path.GetFullPath(casesPath))!,
            cases.RootElement.GetProperty("evidence_file").GetString()!);
        byte[] data = File.ReadAllBytes(evidencePath);
        Program.Check(Convert.ToHexString(SHA256.HashData(data)).Equals(
            cases.RootElement.GetProperty("evidence_sha256").GetString(), StringComparison.OrdinalIgnoreCase),
            "explicit native evidence file binds expected SHA");
        using JsonDocument document = JsonDocument.Parse(data);
        static ulong Address(JsonElement value) => ulong.Parse(value.GetString()![2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture);
        var bodies = document.RootElement.GetProperty("functions").EnumerateArray().Select(function =>
            (Start: Address(function.GetProperty("start")), End: Address(function.GetProperty("end")),
             Bytes: Convert.FromHexString(function.GetProperty("hex").GetString()!),
             Sha: function.GetProperty("sha256").GetString())).ToArray();
        ulong first = bodies.Min(body => body.Start), last = bodies.Max(body => body.End);
        if (last <= first || last - first > 16 * 1024 * 1024) throw new ArgumentException("Evidence image range is too large");
        var image = new ProofImage(first, checked((int)(last - first)));
        foreach (var body in bodies)
        {
            Program.Check((ulong)body.Bytes.Length == body.End - body.Start &&
                Convert.ToHexString(SHA256.HashData(body.Bytes)).Equals(body.Sha, StringComparison.OrdinalIgnoreCase),
                "complete native function bytes bind frozen input SHA");
            image.Add(body.Start, body.Bytes);
        }
        foreach (JsonElement test in cases.RootElement.GetProperty("root_cases").EnumerateArray())
        {
            ulong start = Address(test.GetProperty("start"));
            FunctionRange range = image.Range(start) ?? throw new ArgumentException("Missing explicit root range");
            Program.Check(Arm64ReceiverProof.IsUnused(image, range.Start, range.End) == test.GetProperty("local_expected").GetBoolean(),
                "explicit native root single-body result");
            Program.Check(Arm64ReceiverProof.IsUnusedThroughCalls(image, range.Start, range.End, image.Range) == test.GetProperty("transitive_expected").GetBoolean(),
                "explicit native root transitive result");
            ulong withheld = Address(test.GetProperty("withheld_range"));
            Program.Check(!Arm64ReceiverProof.IsUnusedThroughCalls(image, range.Start, range.End,
                target => target == withheld ? null : image.Range(target)),
                "withholding required native range refuses the call chain");
        }
        foreach (JsonElement test in cases.RootElement.GetProperty("transfer_cases").EnumerateArray())
            Program.Check(Arm64ReceiverProof.ExactDirectTransfer(image, Address(test.GetProperty("site")),
                Address(test.GetProperty("target")), test.GetProperty("tail").GetBoolean()),
                "explicit native callsite names the exact direct target");
    }

    private static void Pipeline(bool childReadsThis, bool wrongTransfer)
    {
        var fixture = new ReceiverFixture(Shape.NoGuard);
        // A reference-producing call leaves an unrelated object in x0. The
        // later instance target belongs to the caller's own class.
        fixture.Callee.DeclaringType = fixture.StateMachine;
        fixture.StateMachine.Methods = [fixture.Caller, fixture.Before, fixture.After, fixture.Callee];
        fixture.Owner.Methods = [];
        fixture.Before.ReturnType = fixture.Owner.Sig;
        ulong child = ReceiverFixture.Target + 0x100;
        var writeInstruction = typeof(ReceiverImage).GetMethod("Put",
            System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.Instance)!;
        void Put(ulong at, uint word) => writeInstruction.Invoke(fixture.Image, [at, word]);
        Put(ReceiverFixture.Target, 0xA9BF7BFDu);
        Put(ReceiverFixture.Target + 4, Bl(ReceiverFixture.Target + 4, child));
        Put(ReceiverFixture.Target + 8, 0xA8C17BFDu);
        Put(ReceiverFixture.Target + 12, Ret);
        Put(child, childReadsThis ? 0xAA0003E1u : Kill); Put(child + 4, Ret);
        fixture.Image.FunctionTable.Add(new FunctionRange(child, child + 8, 0));
        if (wrongTransfer) Put(ReceiverFixture.CallSite, Bl(ReceiverFixture.CallSite, ReceiverFixture.Target + 4));
        HMethod body = fixture.Build();
        var expressions = Program.Expressions(body);
        var calls = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, fixture.Callee)).ToArray();
        bool accepted = !childReadsThis && !wrongTransfer;
        Program.Check(calls.Length == 1, "transitive HIR retains exactly one target call");
        Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Before)) == 1,
            "transitive HIR retains the stale receiver's effectful producer exactly once");
        Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.After)) == 1,
            "transitive HIR retains following effects exactly once");
        Program.Check(ReferenceEquals(fixture.Call.In[0], fixture.Stale),
            "transitive proof does not rewrite original SSA call input");
        Program.Check(body.Problems.Any(p => p.StartsWith("unproven instance receiver at ", StringComparison.Ordinal)) != accepted,
            "only complete native proof removes the incompatible receiver diagnostic");
        if (accepted)
        {
            Program.Check(calls[0].This is HArg { Index: -1 } && ReferenceEquals(calls[0].ReceiverIndependentTarget, fixture.Callee),
                "proved same-class call uses caller this with exact receiver-independent permission");
            Program.Check(!expressions.OfType<HOpaque>().Any(), "accepted transitive pipeline uses no replacement marker");
            using var emitted = new EmittedTransitiveReceiver(fixture, body);
            emitted.Run();
        }
        else
            Program.Check(calls[0].This is HOpaque { Text: "unproven_receiver" } && calls[0].ReceiverIndependentTarget == null,
                "read-x0 or mismatched transfer stays unresolved");
    }

    private sealed class ProofImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal ProofImage(ulong start = 0x1000, int size = 0x2000)
        { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = start; Memory = new byte[size]; }
        internal void Add(ulong start, uint[] words)
        {
            var bytes = new byte[words.Length * 4];
            for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), words[i]);
            Add(start, bytes);
        }
        internal void Add(ulong start, byte[] bytes)
        {
            bytes.CopyTo(Memory, checked((int)(start - MemoryBase)));
            Sections.Add(new ImageSection(".text", start, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
            FunctionTable.Add(new FunctionRange(start, start + (ulong)bytes.Length, 0));
        }
        internal FunctionRange? Range(ulong start)
        { foreach (var range in FunctionTable) if (range.Start == start) return range; return null; }
    }
}
