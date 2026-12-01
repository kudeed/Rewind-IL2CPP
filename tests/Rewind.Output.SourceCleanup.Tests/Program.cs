using System.Reflection;
using System.Text.Json;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Rewind.Output;

internal static class Program
{
    private static int assertions;
    private static int compilations;
    private static readonly List<string> Cases = [];

    private static void Check(bool condition, string name)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(name);
    }

    private static CSharpCompilation Compilation(string source)
    {
        var references = ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!)
            .Split(Path.PathSeparator).Select(path => MetadataReference.CreateFromFile(path));
        return CSharpCompilation.Create("FaithfulSource_" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(LanguageVersion.CSharp9))],
            references, new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
    }

    private static Assembly Compile(string source)
    {
        using var bytes = new MemoryStream();
        var result = Compilation(source).Emit(bytes);
        compilations++;
        Check(result.Success, string.Join(" | ", result.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error)));
        return Assembly.Load(bytes.ToArray());
    }

    private static void PreservationCases()
    {
        string[] shapes =
        [
            "int[] items = list._items; items[0] = value; return list._items;",
            "int version = list._version;\nlist._size = 0;\nlist._version = version + 1;\nArray.Clear(list._items, 0, count);",
            "list._version++; list._size--; return list._size + list._version;",
            "list.AddWithResize(value);",
            "enumerator._list = list; enumerator._index = count; enumerator._current = value;",
            "return (Exception)(object)(enumerator._list = ((List<T>)(object)error));",
            "return span._pointer._value; span._length = count;",
            "ref int value;\nref int alias = ref original;\nalias = ref other;\nreturn ref alias;",
            "value = ref Source(); ref BitConverter.Int32BitsToSingle(bits);",
            "private readonly object owner;\nprotected class Nested { }\npublic new int Value;",
            "new BigInteger { _sign = other._sign }; return other._bits; new BigInteger(sign, magnitude);",
            "stamp._dateData = (ulong)(long)value; return stamp._dateData;",
            "handle.value = pointer; return handle.value;",
            "shape.Min.value.X = value; shape.Min.value = other; return shape.Min.value;",
            "new Payload? { hasValue = Condition(), value = { X = Effect() } };",
            "value.HasValue = Condition(); enumerator.Current = Element();",
            "receiver..ctor(Effect()); base..ctor(); new Handler(null, (nint)__ldftn(Target));",
            "new ProfilerMarker { m_Ptr = Create() }; marker.m_Ptr = pointer;",
            "catch (object error) { throw error; }",
            "0 = Effect();",
            "GeometryUtility.CalculateFrustumPlanes(camera, planes);\nif (GeometryUtility.Internal_TestPlanesAABB(planes, in bounds)) Draw();",
            "ReadOnlySpan<int> values; Span<int> output;",
            "const string evidence = \"list._items; __Rewind.Effect(why)\"; // receiver..ctor(Effect());",
            "#if FEATURE\nSubscribe();\n#else\nFallback();\n#endif\n",
            "using System;\n#define FEATURE\n[CreateAssetMenu(fileName = \"original\")] class Asset { }",
            "public bool operator ==(Item a, Item b) { return a.Payload == b.Payload; }",
            "return (object[])__Rewind.Opaque<long>(\"unresolved result\");",
            "private void ITarget.set_Value(int incoming) { Store(incoming); }"
        ];
        foreach (string shape in shapes)
        {
            string result = Decompiler.CleanupForRegression(shape);
            Check(result == shape, "exact source preservation: " + shape);
            Check(Decompiler.CleanupForRegression(result) == result, "repeat-pass stability");
        }
        Cases.Add("all former value, effect, metadata and control-flow rewrite families remain exact");
    }

    private static void RuntimeCases()
    {
        const string source = """
            using System;
            public sealed class Buffer
            {
                public int[] _items = new int[4];
                public int _size;
                public int _version;
                public int Copies;
                public int Adds;
                public int Resizes;
                public int[] ToArray()
                {
                    Copies++;
                    int[] result = new int[_size];
                    Array.Copy(_items, result, _size);
                    return result;
                }
                public void Add(int value) { Adds++; AddWithResize(value); }
                public void AddWithResize(int value) { Resizes++; _items[_size++] = value; }
                public void Clear() { _version++; _size = 0; }
            }
            public struct Payload { public int X; }
            public struct Optional { public bool HasValue; public Payload value; }
            public static class GeometryUtility
            {
                public static int Calls;
                public static void CalculateFrustumPlanes(object camera, object planes) { Calls++; }
                public static bool Internal_TestPlanesAABB(object planes, in int bounds) { Calls++; return false; }
            }
            [AttributeUsage(AttributeTargets.Class)]
            public sealed class CreateAssetMenuAttribute : Attribute { public string fileName; }
            [CreateAssetMenu(fileName = "exact-name")]
            public sealed class Visibility { private readonly int value = 17; public int Read() => value; }
            public static class Fixture
            {
                public static string Run()
                {
                    var list = new Buffer();
                    list._size = 2;
                    list._items[0] = 9;
                    list._items[1] = 8;
                    int[] alias = list._items;
                    alias[3] = 7;
                    int oldCount = list._size;
                    int version = list._version;
                    list._size = 0;
                    list._version = version + 1;
                    Array.Clear(list._items, 0, oldCount);
                    if (!ReferenceEquals(alias, list._items) || list._items[0] != 0 || alias[3] != 7
                        || list._size != 0 || list._version != 1 || list.Copies != 0) return "backing/clear";

                    list.AddWithResize(6);
                    if (list.Resizes != 1 || list.Adds != 0 || list._items[0] != 6) return "append";

                    int first = 1, second = 2;
                    ref int current = ref first;
                    current = ref second;
                    current = 3;
                    if (first != 1 || second != 3) return "byref";

                    Optional Min = default;
                    Min.value.X = 4;
                    Min.HasValue = true;
                    if (Min.value.X != 4 || !Min.HasValue) return "payload";

                    object camera = new object(), planes = new object();
                    int bounds = 0;
                    GeometryUtility.CalculateFrustumPlanes(camera, planes);
                    if (GeometryUtility.Internal_TestPlanesAABB(planes, in bounds)) return "geometry";
                    if (GeometryUtility.Calls != 2) return "geometry-effects";
                    return "ok";
                }
            }
            """;
        string emitted = Decompiler.ExportForRegression(source);
        Check(emitted == source, "production postprocessing retains valid source exactly");
        var assembly = Compile(emitted);
        Check((string)assembly.GetType("Fixture")!.GetMethod("Run")!.Invoke(null, null)! == "ok",
            "backing alias, clear ordering, exact call, byref alias, payload writes and geometry effects");
        Type type = assembly.GetType("Visibility")!;
        FieldInfo field = type.GetField("value", BindingFlags.NonPublic | BindingFlags.Instance)!;
        Check(field.IsPrivate && field.IsInitOnly, "original private and readonly metadata");
        var attribute = type.GetCustomAttributes(false).Single();
        Check((string)attribute.GetType().GetField("fileName")!.GetValue(attribute)! == "exact-name",
            "attribute argument value is retained");
        Cases.Add("runtime counterexamples to snapshot/default/drop-store/geometry rewrites");
    }

    private static void BranchAndEventCases()
    {
        const string source = """
            using System;
            public sealed class BranchBuffer
            {
                public int[] _items = new int[3];
                public int _size;
                public int _version;
                public void AddWithResize(int value) { _items[_size++] = value; }
            }
            public static class Events { public static Action Callback; public static void Raise() => Callback?.Invoke(); }
            public sealed class Observer
            {
                public int Calls;
                private void OnEvent() { Calls++; }
                public void Start() { Events.Callback += OnEvent; }
                public void Stop() { Events.Callback -= OnEvent; }
            }
            public static class BranchCase
            {
                public static int Run()
                {
                    BranchBuffer list = new BranchBuffer();
                    int[] array = new int[0];
                    int count = 0;
                    int sideEffect = 0;
                    int value = 11;
                    if ((uint)array.Length > (uint)count)
                    {
                        list._size = count + 1;
                        array[count] = value;
                        sideEffect = 1;
                    }
                    else
                    {
                        list.AddWithResize(value);
                        sideEffect = 2;
                    }
                    Observer observer = new Observer();
                    observer.Start();
                    Events.Raise();
                    observer.Stop();
                    Events.Raise();
                    return sideEffect * 100 + observer.Calls * 10 + list._size;
                }
            }
            """;
        string emitted = Decompiler.ExportForRegression(source);
        Check(emitted == source, "distinct branch tails and event hooks are not rewritten");
        var assembly = Compile(emitted);
        Check((int)assembly.GetType("BranchCase")!.GetMethod("Run")!.Invoke(null, null)! == 211,
            "else-tail effect and subscription/unsubscription order");
        Cases.Add("branch-specific effects and event hooks stay active");
    }

    private static void RejectedSourceCases()
    {
        const string source = """
            using System.Collections.Generic;
            public static class Inaccessible
            {
                public static void Clear(List<object> list)
                {
                    int count = list._size;
                    list._size = 0;
                    list._version++;
                    System.Array.Clear(list._items, 0, count);
                }
            }
            """;
        string emitted = Decompiler.ExportForRegression(source);
        Check(emitted == source, "unresolved BCL stores remain visible");
        Check(Compilation(emitted).GetDiagnostics().Any(d => d.Severity == DiagnosticSeverity.Error),
            "inaccessible recovered storage is not disguised as compilable code");
        Check(Decompiler.DiagnosticsForRegression(emitted).Any(d => d.Code == "RWSRC003"),
            "retained low-level storage is explicitly reported");
        const string unknown = "return (object[])__Rewind.Opaque<long>(\"unknown\"); __Rewind.Effect(\"call\"); __Rewind.Note(\"gap\");";
        Check(Decompiler.CleanupForRegression(unknown) == unknown, "all unresolved marker types and arguments stay exact");
        var diagnostics = Decompiler.DiagnosticsForRegression(unknown);
        Check(diagnostics.Single(d => d.Code == "RWSRC001").Occurrences == 2, "opaque and effect diagnostics");
        Check(diagnostics.Single(d => d.Code == "RWSRC002").Occurrences == 1, "notes remain diagnostics");
        Cases.Add("unrepresentable source remains unrepresentable and diagnosed");
    }

    private static void DiagnosticCases()
    {
        const string nonCode = """"
            // __Rewind.Effect("comment");
            /* list._items */
            string a = "__Rewind.Opaque<int>(\"literal\")";
            string b = @"list._version";
            string c = """__frame _items __Rewind.Note("raw")""";
            """";
        Check(Decompiler.DiagnosticsForRegression(nonCode).Length == 0, "literal/comment text is not executable evidence");
        const string interpolation = "string s = $\"text __Rewind.Effect {__Rewind.Opaque<int>(\"actual\")} {list._items.Length}\";";
        var actual = Decompiler.DiagnosticsForRegression(interpolation);
        Check(actual.Single(d => d.Code == "RWSRC001").Occurrences == 1, "actual interpolation expression inspected");
        Check(actual.Single(d => d.Code == "RWSRC003").Occurrences == 1, "interpolation field access inspected");
        Check(Decompiler.CleanupForRegression(interpolation) == interpolation, "diagnostic scan never rewrites interpolation");
        string report = Decompiler.ReportForRegression(
            ("z.cs", "__Rewind.Effect(\"call\");"), ("a\tfile.cs", "list._items;"));
        Check(report.Contains("Zero rows do not certify"), "no empty-report completeness claim");
        Check(report.IndexOf("a\\tfile.cs", StringComparison.Ordinal) < report.IndexOf("z.cs", StringComparison.Ordinal),
            "source report is escaped and deterministically sorted");
        Check(report.Contains("RWSRC001") && report.Contains("RWSRC003"), "report includes unresolved and advisory categories");
        Cases.Add("source diagnostics distinguish executable text and preserve provenance");
    }

    private static void CapturedCases(string directory)
    {
        string[] files = Directory.GetFiles(directory, "*.sanitized.cs.txt").Order(StringComparer.Ordinal).ToArray();
        Check(files.Length != 0, "capture directory contains source");
        foreach (string path in files)
        {
            string original = File.ReadAllText(path);
            Check(Decompiler.CleanupForRegression(original) == original, "whole captured file preserved: " + Path.GetFileName(path));
        }
        Cases.Add("optional existing captures are read only");
    }

    public static int Main(string[] args)
    {
        try
        {
            if (args.Length != 0 && (args.Length != 2 || args[0] != "--captures"))
                throw new ArgumentException("Usage: SourceCleanupRegression [--captures directory]");
            PreservationCases();
            RuntimeCases();
            BranchAndEventCases();
            RejectedSourceCases();
            DiagnosticCases();
            if (args.Length == 2) CapturedCases(args[1]);
            Console.WriteLine(JsonSerializer.Serialize(new { passed = true, assertions, compilations, cases = Cases }));
            return 0;
        }
        catch (Exception error)
        {
            Console.Error.WriteLine(error);
            Console.WriteLine(JsonSerializer.Serialize(new { passed = false, assertions, compilations, error = error.Message }));
            return 1;
        }
    }
}

namespace Rewind.Output
{
    public static partial class Decompiler
    {
        internal static string CleanupForRegression(string source)
        {
            SourceCleanup(ref source);
            return source;
        }

        internal static string ExportForRegression(string source)
        {
            SanitizeIdentifiers(ref source);
            SourceCleanup(ref source);
            return source;
        }

        internal static (string Code, int Occurrences)[] DiagnosticsForRegression(string source) =>
            SourceCleanup(ref source).Select(d => (d.Code, d.Occurrences)).ToArray();

        internal static string ReportForRegression(params (string File, string Source)[] inputs) =>
            SourceDiagnosticReport(inputs.SelectMany(input =>
            {
                string source = input.Source;
                return SourceCleanup(ref source).Select(d => (input.File, d));
            }));
    }
}
