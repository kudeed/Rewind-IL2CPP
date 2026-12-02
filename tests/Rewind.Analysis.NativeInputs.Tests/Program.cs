using System.Collections;
using System.IO.Compression;
using System.Security.Cryptography;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private const int PairWriterAddress = 0x1000, PairAssertAddress = 0x1800;
    private static int assertions;
    private static void Check(bool value, string reason)
    { assertions++; if (!value) throw new InvalidOperationException(reason); }
    private static object Get(object value, string name) => value.GetType().GetField(name, All)!.GetValue(value)!;
    private static object? Invoke(object value, string name, params object?[] args) => value.GetType().GetMethod(name, All)!.Invoke(value, args);
    private const int PairHeader = 0x200, PairCie = 0x300, PairWriterFde = 0x320,
        PairAssertFde = 0x340, PairNames = 0x2800, PairSections = 0x3000, PairFileSize = 0x3400;

    private static void Pair16(byte[] bytes, int at, ushort value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(at, 2), value);
    private static void Pair32(byte[] bytes, int at, uint value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), value);
    private static void Pair64(byte[] bytes, int at, ulong value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(at, 8), value);
    private static byte[] FactoryElf(uint[] body, uint[] callee)
    {
        byte[] bytes = new byte[PairFileSize];
        bytes[0] = 0x7F; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        Pair16(bytes, 16, 3); Pair16(bytes, 18, 183); Pair32(bytes, 20, 1);
        Pair64(bytes, 32, 0x40); Pair64(bytes, 40, PairSections);
        Pair16(bytes, 52, 64); Pair16(bytes, 54, 56); Pair16(bytes, 56, 1);
        Pair16(bytes, 58, 64); Pair16(bytes, 60, 5); Pair16(bytes, 62, 4);
        Pair32(bytes, 0x40, 1); Pair32(bytes, 0x44, 5);
        Pair64(bytes, 0x48, 0); Pair64(bytes, 0x50, 0); Pair64(bytes, 0x58, 0);
        Pair64(bytes, 0x60, PairFileSize); Pair64(bytes, 0x68, PairFileSize); Pair64(bytes, 0x70, 0x1000);
        var names = new List<byte> { 0 };
        uint Name(string value)
        {
            uint at = (uint)names.Count;
            names.AddRange(System.Text.Encoding.ASCII.GetBytes(value)); names.Add(0); return at;
        }
        uint textName = Name(".text"), headerName = Name(".eh_frame_hdr"),
            frameName = Name(".eh_frame"), namesName = Name(".shstrtab");
        void Section(int index, uint name, uint kind, ulong flags, ulong address, ulong offset, ulong size)
        {
            int at = PairSections + index * 64;
            Pair32(bytes, at, name); Pair32(bytes, at + 4, kind); Pair64(bytes, at + 8, flags);
            Pair64(bytes, at + 16, address); Pair64(bytes, at + 24, offset); Pair64(bytes, at + 32, size);
            Pair64(bytes, at + 48, 8);
        }
        Section(1, textName, 1, 6, 0x1000, 0x1000, 0x1100);
        Section(2, headerName, 1, 2, PairHeader, PairHeader, 28);
        Section(3, frameName, 1, 2, PairCie, PairCie, 0x100);
        Section(4, namesName, 3, 0, 0, PairNames, (ulong)names.Count);
        names.CopyTo(bytes, PairNames);

        bytes[PairHeader] = 1; bytes[PairHeader + 1] = 0x1B;
        bytes[PairHeader + 2] = 3; bytes[PairHeader + 3] = 0x3B;
        Pair32(bytes, PairHeader + 4, PairCie - PairHeader - 4); Pair32(bytes, PairHeader + 8, 2);
        Pair32(bytes, PairHeader + 12, PairWriterAddress - PairHeader);
        Pair32(bytes, PairHeader + 16, PairWriterFde - PairHeader);
        Pair32(bytes, PairHeader + 20, PairAssertAddress - PairHeader);
        Pair32(bytes, PairHeader + 24, PairAssertFde - PairHeader);
        Pair32(bytes, PairCie, 16); Pair32(bytes, PairCie + 4, 0);
        byte[] cie = [1, (byte)'z', (byte)'R', 0, 1, 0x78, 30, 1, 0x1B, 0x0C, 31, 0];
        cie.CopyTo(bytes, PairCie + 8);
        void Fde(int at, int start, int length)
        {
            Pair32(bytes, at, 16); Pair32(bytes, at + 4, (uint)(at + 4 - PairCie));
            Pair32(bytes, at + 8, (uint)(start - at - 8)); Pair32(bytes, at + 12, (uint)length);
            bytes[at + 16] = 0;
        }
        Fde(PairWriterFde, PairWriterAddress, body.Length * 4); Fde(PairAssertFde, PairAssertAddress, callee.Length * 4);
        for (int i = 0; i < body.Length; i++) Pair32(bytes, PairWriterAddress + i * 4, body[i]);
        for (int i = 0; i < callee.Length; i++) Pair32(bytes, PairAssertAddress + i * 4, callee[i]);
        return bytes;
    }

    private static string Hash(byte[] bytes) => Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
    private static void Reject<T>(Action action, string why) where T : Exception
    {
        assertions++;
        try { action(); }
        catch (T error) { if (string.IsNullOrWhiteSpace(error.Message)) throw new InvalidOperationException("Empty diagnostic", error); return; }
        throw new InvalidOperationException(why);
    }
    private sealed class Fixture : IDisposable
    {
        public readonly string DirectoryPath = Path.Combine(Path.GetTempPath(), "rewind-native-input-" + Guid.NewGuid().ToString("N"));
        public readonly string Burst, Unity, Package;
        public readonly byte[] BurstBytes = FactoryElf([0xD65F03C0], [0xD65F03C0]);
        public readonly byte[] UnityBytes = FactoryElf([0xD503201F, 0xD65F03C0], [0xD65F03C0]);
        public readonly ProgramAnalysis Analysis;
        public Fixture()
        {
            Directory.CreateDirectory(DirectoryPath);
            Burst = Path.Combine(DirectoryPath, "lib_burst_generated.so"); Unity = Path.Combine(DirectoryPath, "libunity.so");
            Package = Path.Combine(DirectoryPath, "native.apk");
            File.WriteAllBytes(Burst, BurstBytes); File.WriteAllBytes(Unity, UnityBytes);
            var image = new ElfImage(BurstBytes, "program.so");
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Analysis = new ProgramAnalysis(new Il2CppModel(image, metadata, binary), new Rewind.Analysis.Runtime.RuntimeHelpers());
        }
        public void BindImages()
        { Analysis.BindBurstImage(Burst, Hash(BurstBytes)); Analysis.BindUnityImage(Unity, Hash(UnityBytes)); }
        public string Archive(params (string Name, byte[] Bytes)[] entries)
        {
            using (var file = File.Create(Package))
            using (var archive = new ZipArchive(file, ZipArchiveMode.Create))
                foreach (var entry in entries)
                {
                    using Stream content = archive.CreateEntry(entry.Name).Open(); content.Write(entry.Bytes);
                }
            return Hash(File.ReadAllBytes(Package));
        }
        public string ValidArchive() => Archive(("lib/arm64-v8a/lib_burst_generated.so", BurstBytes),
            ("lib/arm64-v8a/libunity.so", UnityBytes), ("lib/arm64-v8a/libgame.so", BurstBytes));
        public void Dispose() => Directory.Delete(DirectoryPath, recursive: true);
    }
    private static void Binding()
    {
        using var f = new Fixture();
        Reject<ArgumentException>(() => f.Analysis.BindBurstImage(f.Burst, "bad"), "Truncated hash must fail");
        Reject<ArgumentException>(() => f.Analysis.BindBurstImage(f.Burst, new string('g', 64)), "Nonhex hash must fail");
        Reject<InvalidDataException>(() => f.Analysis.BindBurstImage(f.Burst, new string('0', 64)), "Wrong content identity must fail");
        Reject<FileNotFoundException>(() => f.Analysis.BindBurstImage(f.Burst + ".missing", Hash(f.BurstBytes)), "Missing image must fail");
        File.WriteAllBytes(f.Burst, new byte[63]);
        Reject<InvalidDataException>(() => f.Analysis.BindBurstImage(f.Burst, Hash(new byte[63])), "Truncated image must fail");
        byte[] foreign = f.BurstBytes.ToArray(); Pair16(foreign, 18, 62); File.WriteAllBytes(f.Burst, foreign);
        Reject<InvalidDataException>(() => f.Analysis.BindBurstImage(f.Burst, Hash(foreign)), "Wrong architecture must fail");
        File.WriteAllBytes(f.Burst, f.BurstBytes);
        NativeInputIdentity identity = f.Analysis.BindBurstImage(f.Burst, Hash(f.BurstBytes).ToUpperInvariant());
        Check(identity == new NativeInputIdentity(Path.GetFullPath(f.Burst), f.BurstBytes.Length, Hash(f.BurstBytes)), "Identity is canonical and complete");
        Check(ReferenceEquals(identity, f.Analysis.BindBurstImage(f.Burst, Hash(f.BurstBytes))), "Identical binding is idempotent");
        Reject<InvalidOperationException>(() => f.Analysis.BindBurstImage(f.Unity, Hash(f.UnityBytes)), "Different image cannot replace bound bytes");
        Reject<InvalidOperationException>(() => f.Analysis.BindBurstImage(f.Burst, Hash(f.UnityBytes)), "Different hash cannot replace bound identity");
        f.Analysis.BindUnityImage(f.Unity, Hash(f.UnityBytes));
        object frozen = Invoke(f.Analysis, "FrozenBurstInput")!;
        File.WriteAllBytes(f.Burst, f.UnityBytes);
        var image = (ElfImage)frozen.GetType().GetProperty("Image", All)!.GetValue(frozen)!;
        Check(image.U32(0x1000) == 0xD65F03C0, "Bound image retains original bytes after disk file changes");
        Check(ReferenceEquals(identity, f.Analysis.BindBurstImage(f.Burst, Hash(f.BurstBytes))), "Repeated binding returns frozen identity rather than rereading changed file");
    }
    private static void Packages()
    {
        using var missing = new Fixture();
        Reject<InvalidOperationException>(() => missing.Analysis.BindBurstPackage(missing.Package, new string('0', 64)), "Package needs both images first");
        foreach (string defect in new[] { "missing-burst", "missing-unity", "duplicate", "nested", "backslash", "changed", "wrong-hash" })
        {
            using var f = new Fixture(); f.BindImages();
            var entries = new List<(string, byte[])> { ("lib/arm64-v8a/lib_burst_generated.so", f.BurstBytes), ("lib/arm64-v8a/libunity.so", f.UnityBytes) };
            if (defect == "missing-burst") entries.RemoveAt(0);
            if (defect == "missing-unity") entries.RemoveAt(1);
            if (defect == "duplicate") entries.Add(entries[0]);
            if (defect == "nested") entries.Add(("lib/arm64-v8a/../other.so", f.BurstBytes));
            if (defect == "backslash") entries.Add(("lib/arm64-v8a/sub\\other.so", f.BurstBytes));
            if (defect == "changed") entries[1] = (entries[1].Item1, f.BurstBytes);
            string hash = f.Archive(entries.ToArray());
            Reject<InvalidDataException>(() => f.Analysis.BindBurstPackage(f.Package, defect == "wrong-hash" ? new string('0', 64) : hash), "Invalid package: " + defect);
            string valid = f.ValidArchive();
            Check(f.Analysis.BindBurstPackage(f.Package, valid).Sha256 == valid, "Failed package validation did not publish partial state");
        }
        using var good = new Fixture(); good.BindImages(); string expected = good.ValidArchive();
        NativeInputIdentity identity = good.Analysis.BindBurstPackage(good.Package, expected);
        Check(ReferenceEquals(identity, good.Analysis.BindBurstPackage(good.Package, expected.ToUpperInvariant())), "Package binding is idempotent");
        Reject<InvalidOperationException>(() => good.Analysis.BindBurstPackage(good.Package, new string('0', 64)), "Package cannot change identity");
        object package = Invoke(good.Analysis, "FrozenBurstPackage")!;
        var libraries = (IReadOnlySet<string>)package.GetType().GetProperty("Arm64Libraries", All)!.GetValue(package)!;
        Check(libraries.Count == 3 && libraries.Contains("lib/arm64-v8a/libgame.so"), "Complete ARM64 package library set is retained");
        ProgramAnalysis fork = good.Analysis.Fork();
        Check(ReferenceEquals(package, Invoke(fork, "FrozenBurstPackage")) &&
            ReferenceEquals(Invoke(good.Analysis, "FrozenUnityInput"), Invoke(fork, "FrozenUnityInput")) &&
            ReferenceEquals(Invoke(good.Analysis, "FrozenBurstInput"), Invoke(fork, "FrozenBurstInput")), "Fork shares exact immutable dependency snapshots");
    }
    private static void Sealing()
    {
        foreach (string query in new[] { "FrozenBurstInput", "FrozenUnityInput", "FrozenBurstPackage", "fork" })
        {
            using var f = new Fixture();
            ProgramAnalysis? fork = query == "fork" ? f.Analysis.Fork() : null;
            if (fork == null) Check(Invoke(f.Analysis, query) == null, "Absent input is explicit before any proof");
            Reject<InvalidOperationException>(() => f.Analysis.BindBurstImage(f.Burst, Hash(f.BurstBytes)), "Query seals all source inputs: " + query);
            Reject<InvalidOperationException>(() => f.Analysis.BindUnityImage(f.Unity, Hash(f.UnityBytes)), "Query seals runtime input: " + query);
            if (fork != null) Reject<InvalidOperationException>(() => fork.BindBurstImage(f.Burst, Hash(f.BurstBytes)), "Fork cannot independently replace input universe");
        }
        using var bound = new Fixture(); bound.BindImages(); _ = Invoke(bound.Analysis, "FrozenBurstInput");
        string hash = bound.ValidArchive();
        Reject<InvalidOperationException>(() => bound.Analysis.BindBurstPackage(bound.Package, hash), "Late package cannot change already queried input universe");
    }
    private static void Options()
    {
        Type program = Assembly.Load("rewind-lab").GetType("Rewind.Lab.Program", true)!;
        string[] Parse(params string[] args)
        {
            try { return (string[])program.GetMethod("ReadNativeInputOptions", All)!.Invoke(null, [args])!; }
            catch (TargetInvocationException error) when (error.InnerException is ArgumentException inner) { throw inner; }
        }
        string hash = new('a', 64);
        Check(Parse("hir", "game.apk", "filter", "none", "--burst-image", "burst.so", "--burst-sha256", hash)
            .SequenceEqual(new[] { "hir", "game.apk", "filter", "none" }), "Dependency options preserve positional command syntax");
        Reject<ArgumentException>(() => Parse("hir", "--burst-image", "burst.so"), "Missing paired hash rejects");
        Reject<ArgumentException>(() => Parse("hir", "--unity-sha256", hash), "Missing paired path rejects");
        Reject<ArgumentException>(() => Parse("hir", "--burst-image", "a", "--burst-image", "b"), "Repeated option rejects");
        Reject<ArgumentException>(() => Parse("hir", "--burst-image", "--unity-image"), "Missing option value rejects");
        Reject<ArgumentException>(() => Parse("hir", "--burst-image", "a", "--burst-sha256", "bad"), "Malformed option hash rejects");
        Reject<ArgumentException>(() => Parse("hir", "--burst-package", "a", "--burst-package-sha256", hash), "Package option needs both native images");
        Reject<ArgumentException>(() => Parse("probe", "--burst-image", "a", "--burst-sha256", hash), "Command without analysis cannot silently ignore native inputs");
        Check(Parse("hir", "game.apk", "filter", "none").Length == 4 && program.GetField("_burstInputOptions", All)!.GetValue(null) == null,
            "Fresh option parsing clears previous command state");
    }
    private static void Main()
    {
        Binding(); Packages(); Sealing(); Options();
        Console.WriteLine($"NATIVE_INPUTS_PASS assertions={assertions}");
    }
}
