using System.Reflection;
using System.Security.Cryptography;
using Rewind.Analysis;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const ulong IsInst = 0x1EF5334, Thunk = 0x1F2D8D0, Init = 0x1F63A74;
    private static int _checks;

    private static int Main(string[] args)
    {
        try
        {
            if (args.Length != 0 && (args.Length != 2 || args[0] != "--native-image"))
                throw new ArgumentException("Usage: Arm64ManagedIsInstRegistrationSmoke [--native-image <ELF>]");
            ElfFixture fixture = ElfFixture.Load();
            FixtureCases(fixture);
            if (args.Length == 2) NativeGate(fixture, args[1]);
            Console.WriteLine($"ARM64_MANAGED_ISINST_REGISTRATION_PASS checks={_checks} old_consumer_reexecuted=false game_model_loaded=false");
            return 0;
        }
        catch (Exception error)
        {
            Console.Error.WriteLine(error);
            return 1;
        }
    }

    private static void Check(bool condition, string message)
    {
        _checks++;
        if (!condition) throw new InvalidOperationException(message);
    }

    // Empty metadata containers only supply version/context APIs to the real Add entry.
    // No registration scan, global-metadata.dat, game method or game type is loaded.
    private static Il2CppModel EmptyModel(NativeImage image)
    {
        ConstructorInfo metadata = typeof(MetadataFile).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic,
            null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        ConstructorInfo binary = typeof(Il2CppBinary).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic,
            null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image,
            (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]))
            { UnityVersion = new UnityVersion(2022, 3, 62, 'f', 2) };
    }

    private static (int Added, RuntimeHelpers Helpers) Add(NativeImage image, RuntimeHelpers? helpers = null, ulong? managedEntry = null)
    {
        Il2CppModel model = EmptyModel(image);
        if (managedEntry is { } address) model.MethodsByAddress.Add(address, []);
        helpers ??= new RuntimeHelpers();
        return (Arm64ManagedIsInstShape.Add(model, new ModelCodeContext(model), helpers), helpers);
    }

    private static void FixtureCases(ElfFixture fixture)
    {
        var image = new ElfImage(fixture.Build(), "frozen-isinst-elf-fixture");
        foreach (ElfFixture.Body body in fixture.Bodies)
            Check(image.FunctionTable.Count(r => r.Start == body.Address && r.End == body.Address + (ulong)body.Bytes.Length && !r.Chained) == 1,
                $"real ELF parser recovered complete FDE {body.Address:X}");
        Check(image.IsReadOnlyAfterLoad(ElfFixture.Got) && image.Ptr(ElfFixture.Got) == ElfFixture.Defaults,
            "real ELF RELA and RELRO bind defaults");
        Check(image.U8(ElfFixture.Locale) == 0 && image.TryCString(ElfFixture.Locale) == "",
            "frozen native locale bytes are the empty string");
        Check(Arm64ExportHelperShapes.ReadOnlyText(image, ElfFixture.Locale) == null,
            "shared nonempty helper-name reader remains unchanged");
        Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, ElfFixture.Locale) == "",
            "specific anchor reader accepts the immutable empty locale");
        Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, ElfFixture.ShortLocale) == "C",
            "ordinary short immutable locale still accepted");
        var positive = Add(image);
        Check(positive.Added == 2 && positive.Helpers.KindAt(IsInst) == HelperKind.ManagedClassIsInst &&
            positive.Helpers.KindAt(Thunk) == HelperKind.ManagedClassIsInst,
            "actual Add registers complete implementation and entire branch alias");
        Check(Add(image, positive.Helpers).Added == 0, "registration is idempotent");

        void Reject(string name) => Check(Add(image).Added == 0, name);
        void WithSections(Action change, Action inspect)
        {
            ImageSection[] saved = image.Sections.ToArray();
            try { change(); inspect(); }
            finally { image.Sections.Clear(); image.Sections.AddRange(saved); }
        }
        int localeSection = image.Sections.FindIndex(s => s.Contains(ElfFixture.Locale));
        foreach (SectionFlags flags in new[] { SectionFlags.Read | SectionFlags.Write, SectionFlags.Read | SectionFlags.Execute,
                     SectionFlags.Read | SectionFlags.ZeroFill, SectionFlags.None })
            WithSections(() => image.Sections[localeSection] = image.Sections[localeSection] with { Flags = flags },
                () =>
                {
                    Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, ElfFixture.Locale) == null,
                        "empty locale rejects section permissions " + flags);
                    Reject("Add rejects invalid locale section " + flags);
                });
        foreach (SectionFlags flags in new[] { SectionFlags.Read | SectionFlags.Write, SectionFlags.Read | SectionFlags.Execute,
                     SectionFlags.Read | SectionFlags.ZeroFill })
            WithSections(() => image.Sections.Add(new ImageSection("ambiguous-alias", ElfFixture.Locale, 1, flags)),
                () =>
                {
                    Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, ElfFixture.Locale) == null,
                        "empty locale rejects alias " + flags);
                    Reject("Add rejects mutable/executable/zero-fill alias");
                });

        WithBytes(image, ElfFixture.Locale, [67], () =>
        {
            Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, ElfFixture.Locale) == null,
                "nonempty locale needs its terminator inside the immutable section");
            Reject("Add rejects unterminated locale");
        });
        WithBytes(image, ElfFixture.Locale, [255], () =>
        {
            Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, ElfFixture.Locale) == null,
                "non-ASCII or invalid UTF8 locale is not an anchor");
            Reject("Add rejects invalid locale bytes");
        });
        WithBytes(image, 0xD15493, [0], () => Reject("System name cannot become an empty locale"));
        WithBytes(image, 0xD295BC, [0], () => Reject("Object name cannot become an empty locale"));
        WithBytes(image, ElfFixture.Got, new byte[8], () => Reject("unresolved defaults pointer rejected"));
        Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, image.MemoryEnd + 16) == null, "unmapped locale rejected");
        Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, ulong.MaxValue) == null, "overflowing locale rejected");

        int initIndex = image.FunctionTable.FindIndex(r => r.Start == Init);
        FunctionRange initRange = image.FunctionTable[initIndex];
        try
        {
            image.FunctionTable[initIndex] = initRange with { End = Init + 4 };
            Reject("truncated initializer FDE cannot prove Object slot");
            image.FunctionTable[initIndex] = initRange with { Chained = true };
            Reject("chained initializer rejected");
            image.FunctionTable[initIndex] = initRange;
            image.FunctionTable.Add(initRange);
            Reject("ambiguous duplicate initializer range rejected");
        }
        finally
        {
            image.FunctionTable.RemoveAll(r => r.Start == Init);
            image.FunctionTable.Add(initRange);
            image.FunctionTable.Sort((a, b) => a.Start.CompareTo(b.Start));
        }
        Check(Add(image, managedEntry: Init + 4).Added == 0, "known interior entry remains rejected");
        Check(Add(image, managedEntry: Init).Added == 0, "managed initializer identity remains rejected");
        ulong export = image.Exports["il2cpp_init"];
        try { image.Exports.Remove("il2cpp_init"); Reject("missing API anchor rejected"); }
        finally { image.Exports.Add("il2cpp_init", export); }

        var conflict = new RuntimeHelpers();
        conflict.Add(IsInst, new HelperInfo(HelperKind.Box, 2, false, true, "conflicting test classification"));
        var conflictResult = Add(image, conflict);
        Check(conflictResult.Added == 1 && conflict.KindAt(IsInst) == HelperKind.Box &&
            conflict.KindAt(Thunk) == HelperKind.ManagedClassIsInst,
            "core kind conflict is retained without hiding a proved separate alias");
        Check(Add(image).Added == 2, "all negative mutations restored");
        Console.WriteLine($"ISINST_REGISTRATION_FIXTURE_PASS complete_fdes={fixture.Bodies.Length} checks={_checks}");
    }

    private static void WithBytes(NativeImage image, ulong address, byte[] replacement, Action inspect)
    {
        byte[] memory = (byte[])typeof(NativeImage).GetField("Memory", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(image)!;
        int offset = checked((int)(address - image.MemoryStart));
        byte[] saved = memory.AsSpan(offset, replacement.Length).ToArray();
        try { replacement.CopyTo(memory, offset); inspect(); }
        finally { saved.CopyTo(memory, offset); }
    }

    private static void NativeGate(ElfFixture fixture, string path)
    {
        byte[] bytes = File.ReadAllBytes(path);
        Check(Convert.ToHexString(SHA256.HashData(bytes)).Equals(fixture.NativeSha, StringComparison.OrdinalIgnoreCase),
            "external ELF is the frozen native input");
        var image = new ElfImage(bytes, path);
        Check(image.U8(ElfFixture.Locale) == 0, "external locale is the actual NUL byte");
        Check(Arm64ManagedIsInstShape.ReadOnlyAnchorText(image, ElfFixture.Locale) == "",
            "external immutable empty locale read through actual image reader");
        var result = Add(image);
        Check(result.Added >= 2 && result.Helpers.KindAt(IsInst) == HelperKind.ManagedClassIsInst &&
            result.Helpers.KindAt(Thunk) == HelperKind.ManagedClassIsInst,
            "actual Add succeeds with full external FDE/exports/RELA/RELRO image");
        Console.WriteLine($"ISINST_REGISTRATION_NATIVE_IMAGE_PASS added={result.Added} complete_fdes={image.FunctionTable.Count} " +
            "context=native-entry-subset game_metadata_loaded=false consumer_acceptance=false");
    }
}
