using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal const ulong Wrapper = 0x1C5AB4C, Api = 0x1F02DC0, Tail = 0x1F2D8CC, Core = 0x1F631E0;
    private static int _checks;
    internal static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    private static void Main(string[] args)
    {
        if (args.Length == 1 && args[0] == "--v20-class-init-interleaved-metadata-only")
        {
            DirectClassConstructorGuardCases.RunInterleavedMetadata();
            return;
        }
        if (args.Length == 1 && args[0] == "--b15-wider-getter-type-only")
        {
            WiderGetterTypeCases.Run();
            return;
        }
        if (args.Length == 1 && args[0] == "--v18-class-init-source-and-refusal-only")
        {
            ClassConstructorMethodInfoCaptureCases.Run();
            ClassConstructorRefusalDiagnosticsCases.Run();
            Console.WriteLine("V18_CLASS_INIT_SOURCE_AND_REFUSAL_PASS");
            return;
        }
        FrameworkReferenceCases.Run();
        ClassConstructorMethodInfoCaptureCases.Run();
        ClassConstructorRefusalDiagnosticsCases.Run();
        ClassConstructorRereadMergeCases.Run();
        if (args.Length == 1 && args[0] == "--direct-class-init-guard-only")
        {
            DirectClassConstructorGuardCases.Run();
            return;
        }
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        JsonElement frozen = json.RootElement;
        var image = new ClassInitImage(frozen);
        Helpers Identify(ClassInitImage native)
        {
            var h = new Helpers(); Arm64ClassConstructorShape.Add(native, Layout(), _ => false, h); return h;
        }
        Helpers helpers = Identify(image);
        Check(helpers.At(Wrapper) is { Kind: HelperKind.RuntimeClassConstructor, IntArgs: 1,
            ReturnsValue: false, NoReturn: false }, "exact complete native flag wrapper has a retained-effect contract");
        Check(new ProgramAnalysis(ClassInitFixture.EmptyModel(image), helpers).ShapeOf(Wrapper) is
            { Count: 1, Returns: CallReturn.Unknown }, "logical void leaves physical result lanes unknown until caller proof");
        int nativeNegative = 0;
        void Reject(string label, Action<ClassInitImage> change)
        {
            var mutant = new ClassInitImage(frozen); change(mutant);
            Check(Identify(mutant).At(Wrapper) == null, label); nativeNegative++;
        }
        for (int i = 0; i < 4; i++)
        { int offset = i; Reject("wrapper instruction bound " + i, m => m.Word(Wrapper + (ulong)offset * 4, 0)); }
        Reject("different completion flag offset", m => m.Word(Wrapper, 0xB940E408));
        Reject("different class input register", m => m.Word(Wrapper, 0xB940E028));
        Reject("inverted completion test", m => m.Word(Wrapper + 4, 0x35000048));
        Reject("nonzero path cannot perform an extra action", m => m.Word(Wrapper + 8, 0xD503201F));
        Reject("link branch is not a tail alias", m => m.Word(Wrapper + 12, Branch(Wrapper + 12, Tail, true)));
        Reject("wrong semantic target", m => m.Word(Wrapper + 12, Branch(Wrapper + 12, Api + 4)));
        Reject("intermediate alias cannot have extra behavior", m => m.Extent(Tail, 8));
        Reject("wrapper trailing bytes are not ignored", m => m.Extent(Wrapper, 20));
        Reject("truncated wrapper rejected", m => m.Extent(Wrapper, 12));
        Reject("missing public semantic anchor", m => m.Exports.Remove("il2cpp_runtime_class_init"));
        Reject("public alias cannot be an arbitrary code prefix", m => m.Extent(Api, 8));
        Reject("public alias may not return instead of forwarding", m => m.Word(Api, 0xD65F03C0));
        Reject("missing complete implementation", m => m.FunctionTable.RemoveAll(f => f.Start == Core));
        // Zero is a decoded UDF, not Invalid; this unallocated primary class stays Invalid.
        Reject("invalid implementation decode", m => m.Word(Core, 0x02000000));
        Reject("conflicting wrapper extent", m => m.FunctionTable.Add(new FunctionRange(Wrapper, Wrapper + 12, 0)));
        Reject("chained wrapper extent", m => m.FunctionTable.Add(new FunctionRange(Wrapper, Wrapper + 16, 0, true)));
        Reject("interior wrapper entry", m => m.Symbols[Wrapper + 4] = "interior");
        Reject("mutable code alias", m => m.Sections.Add(new ImageSection("mutable", Wrapper + 1, 1, SectionFlags.Read | SectionFlags.Write)));
        var wrongLayout = Layout(); wrongLayout.CctorFinished += 4;
        var wrongOffsetHelpers = new Helpers();
        Arm64ClassConstructorShape.Add(image, wrongLayout, _ => false, wrongOffsetHelpers);
        Check(wrongOffsetHelpers.At(Wrapper) == null,
            "the wrapper flag layout mismatch is not guessed"); nativeNegative++;
        Check(wrongOffsetHelpers.At(Api)?.Kind == HelperKind.RuntimeClassConstructor &&
            wrongOffsetHelpers.At(Tail)?.Kind == HelperKind.RuntimeClassConstructor,
            "independent public aliases do not acquire the wrapper's wrong flag layout");
        var aliasDiagnostics = new List<string>();
        var diagnosticHelpers = new Helpers();
        int diagnosticAdded = Arm64ClassConstructorShape.Add(image, Layout(), _ => false,
            diagnosticHelpers, diagnostics: aliasDiagnostics);
        Check(diagnosticAdded >= 2 && diagnosticHelpers.At(Tail)?.Kind == HelperKind.RuntimeClassConstructor &&
            aliasDiagnostics.Any(x => x.Contains($"0x{Tail:X}", StringComparison.Ordinal) &&
                x.Contains("direct public API branch alias", StringComparison.Ordinal)),
            "direct 4-byte public class-init aliases are registered and reported by address");
        var conflictHelpers = new Helpers();
        conflictHelpers.Add(Tail, new HelperInfo(HelperKind.ObjectNew, 1, false, true, "intentional lower-confidence signature seed"));
        var conflictDiagnostics = new List<string>();
        Arm64ClassConstructorShape.Add(image, Layout(), _ => false, conflictHelpers,
            diagnostics: conflictDiagnostics);
        Check(conflictHelpers.At(Tail)?.Kind == HelperKind.RuntimeClassConstructor &&
            conflictDiagnostics.Any(x => x.Contains($"direct alias at 0x{Tail:X} overrides", StringComparison.Ordinal)),
            "complete public API branch alias overrides a conflicting signature seed");
        var wrapperConflictHelpers = new Helpers();
        wrapperConflictHelpers.Add(Wrapper, new HelperInfo(HelperKind.ObjectNew, 1, false, true, "intentional wrapper conflict"));
        var wrapperConflictDiagnostics = new List<string>();
        Arm64ClassConstructorShape.Add(image, Layout(), _ => false, wrapperConflictHelpers,
            diagnostics: wrapperConflictDiagnostics);
        Check(wrapperConflictHelpers.At(Wrapper)?.Kind == HelperKind.ObjectNew &&
            wrapperConflictDiagnostics.Any(x => x.Contains($"conflict at 0x{Wrapper:X}", StringComparison.Ordinal)),
            "guarded wrapper preserves an incompatible pre-seeded helper kind");
        wrongLayout = Layout(); wrongLayout.InitializationExceptionGCHandleSize = 8;
        Check(Arm64ClassConstructorShape.Add(image, wrongLayout, _ => false, new Helpers()) == 0,
            "different runtime generation excluded"); nativeNegative++;
        Check(Arm64ClassConstructorShape.Add(image, Layout(), a => a == Core, new Helpers()) == 0,
            "managed implementation cannot establish a native runtime contract"); nativeNegative++;
        var interiorHelpers = new Helpers();
        Arm64ClassConstructorShape.Add(image, Layout(), _ => false, interiorHelpers, [Wrapper + 4]);
        Check(interiorHelpers.At(Wrapper) == null,
            "caller-known interior entries prevent wrapper prefix matches"); nativeNegative++;
        Check(interiorHelpers.At(Api)?.Kind == HelperKind.RuntimeClassConstructor &&
            interiorHelpers.At(Tail)?.Kind == HelperKind.RuntimeClassConstructor,
            "independent complete public aliases remain proven despite another wrapper's interior entry");
        const ulong alias = Wrapper - 16;
        image.Add(alias, [Branch(alias, Wrapper)]);
        Check(Identify(image).At(alias)?.Kind == HelperKind.RuntimeClassConstructor, "only complete B-only wrapper aliases are registered");
        image.Extent(alias, 8);
        Check(Identify(image).At(alias) == null, "B plus trailing code is not an effect alias"); nativeNegative++;

        int hirPositive = 0, hirNegative = 0;
        using var emitted = new ClassInitEmitted();
        foreach (string mode in new[] { "plain", "before-field-init", "throwing", "duplicate", "before-throw", "after-throw", "no-cctor", "stripped-method" })
        {
            var f = new ClassInitFixture(image, helpers, mode);
            string before = f.Snapshot(); HMethod body = f.Build();
            Check(before == f.Snapshot(), mode + ": original nodes/CFG are unchanged");
            HCall[] effects = Expressions(body).OfType<HCall>().Where(c => c.Method.Name == "RunClassConstructor" && ReferenceEquals(c.Method.DeclaringType, f.RuntimeOwner)).ToArray();
            Check(effects.Length == (mode == "duplicate" ? 2 : 1), mode + ": retains every explicit class-constructor request");
            Check(effects.All(c => c.Arguments is [HTypeExpr { Op: HTypeOp.TypeToken }] && c.This == null),
                mode + ": exact runtime handle, not a System.Type or a native pointer");
            HStmt[] atCalls = body.Blocks.SelectMany(b => b.Statements).Where(s => s is HEval { Expression: HCall c } &&
                c.Method.Name == "RunClassConstructor" && ReferenceEquals(c.Method.DeclaringType, f.RuntimeOwner)).ToArray();
            Check(atCalls.Select(s => s.Address).SequenceEqual(f.ConstructorCalls.Select(c => c.Addr)),
                mode + ": effects remain at their original instruction addresses");
            Check(!Expressions(body).OfType<HOpaque>().Any() && body.UnidentifiedNativeCalls.Count == 0,
                mode + ": no missing native operation disguised as a successful proof");
            Check(body.Notes.Count(n => n.StartsWith("explicit runtime class constructor", StringComparison.Ordinal)) == effects.Length,
                mode + ": accepted operation has a specific proof note");
            if (mode == "stripped-method")
                Check(effects.All(c => c.Method.Index == -1 && c.Method.Token == 0 && c.Method.Address == 0 &&
                    FrameworkClassConstructor.IsReferenceOnly(f.Model, c.Method)) && f.RuntimeOwner.Methods.Length == 0,
                    "stripped framework reference has no invented original token or method body");
            emitted.Add(mode, f, body); hirPositive++;
        }
        foreach (string mode in new[] { "live-x0", "live-x1", "live-fp", "noncontiguous-result", "direct-result", "extra-argument", "wrong-register",
            "slot-address", "null-pointer", "slot-width", "unknown-slot", "non-type-slot", "open-type", "missing-runtime-owner", "missing-handle", "private-method",
            "instance-method", "virtual-method", "wrong-return", "wrong-handle", "duplicate-method", "foreign-runtime", "tail" })
        {
            var f = new ClassInitFixture(image, helpers, mode); string before = f.Snapshot(); HMethod body = f.Build();
            Check(before == f.Snapshot(), mode + ": rejection leaves the original caller unchanged");
            Check(!Expressions(body).OfType<HCall>().Any(c => c.Method.Name == "RunClassConstructor" && ReferenceEquals(c.Method.DeclaringType, f.RuntimeOwner)), mode + ": no inferred runtime call");
            Check(Expressions(body).OfType<HOpaque>().Count(e => e.Text == "native_0x1C5AB4C") == 1,
                mode + ": one original native effect remains explicit");
            Check(body.UnidentifiedNativeCalls.Count == 1 && body.Problems.Contains("call to unidentified native function 0x1C5AB4C"),
                mode + ": native observation and recovery gap remain");
            hirNegative++;
        }
        int clr = emitted.Run();
        Console.WriteLine(JsonSerializer.Serialize(new { pass = true, checks = _checks, native_negative = nativeNegative,
            hir_positive = hirPositive, hir_negative = hirNegative, clr, game_model_loads = 0,
            scope = "complete class-constructor wrappers and retained explicit CLR initialization timing" }));
        DirectClassConstructorGuardCases.Run();
    }

    internal static KlassLayout Layout() => KlassLayout.For(MetaVersion.V31_1, 8, new UnityVersion(2022, 3, 62, 'f', 2));
    internal static uint Branch(ulong from, ulong to, bool link = false) => (link ? 0x94000000U : 0x14000000U) |
        ((uint)(((long)to - (long)from) / 4) & 0x03FFFFFFU);
    internal static IEnumerable<HExpr> Expressions(HMethod h) => h.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression), HReturn { Value: { } e } => Walk(e),
        HBranch b => Walk(b.Condition), HThrow { Exception: { } e } => Walk(e), _ => []
    });
    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HCall c => (c.This == null ? [] : new[] { c.This }).Concat(c.Arguments),
            HTypeExpr { Operand: { } e } => [e], HOpaque o => o.Operands, HConv c => [c.Operand],
            HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}

internal sealed class ClassInitImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal readonly List<(ulong Start, ulong End)> ReadOnlyAfterLoadRanges = [];
    public override bool IsReadOnlyAfterLoad(ulong va) => ReadOnlyAfterLoadRanges.Any(r => r.Start <= va && va < r.End);
    internal ClassInitImage(JsonElement frozen)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = 0x1C5A000; Memory = new byte[0x320000];
        foreach (JsonElement f in frozen.GetProperty("functions").EnumerateArray())
        {
            ulong at = f.GetProperty("address").GetUInt64(); byte[] bytes = Convert.FromHexString(f.GetProperty("bytes").GetString()!);
            Program.Check(bytes.Length == f.GetProperty("length").GetInt32() &&
                Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == f.GetProperty("sha256").GetString(), "frozen complete native-body hash");
            bytes.CopyTo(Memory, checked((int)(at - MemoryBase)));
            FunctionTable.Add(new FunctionRange(at, at + (ulong)bytes.Length, 0));
            Sections.Add(new ImageSection("native", at, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
        }
        foreach (JsonProperty p in frozen.GetProperty("exports").EnumerateObject()) Exports[p.Name] = p.Value.GetUInt64();
    }
    internal void Word(ulong at, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4), word);
    internal void Extent(ulong at, int bytes)
    { int i = FunctionTable.FindIndex(f => f.Start == at); FunctionTable[i] = FunctionTable[i] with { End = at + (ulong)bytes }; }
    internal void Add(ulong at, uint[] words)
    {
        for (int i = 0; i < words.Length; i++) Word(at + (ulong)i * 4, words[i]);
        FunctionTable.Add(new FunctionRange(at, at + (ulong)words.Length * 4, 0));
        Sections.Add(new ImageSection("alias", at, (ulong)words.Length * 4, SectionFlags.Read | SectionFlags.Execute));
    }
}
