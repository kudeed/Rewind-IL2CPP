using System.Reflection;
using System.Text;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static readonly Type Proof = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings", true)!;
    private static int assertions;
    private static void Check(bool condition, string why)
    { assertions++; if (!condition) throw new InvalidOperationException(why); }
    private static object? Invoke(string name, params object?[] args) => Proof.GetMethod(name, All)!.Invoke(null, args);
    private sealed class Scene
    {
        public readonly ProgramAnalysis Analysis;
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly, Core;
        public readonly TypeDef Owner, Container, Int32, Int64;
        public readonly MethodDef Method;
        public Scene()
        {
            var image = new Fixture().Image;
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            Assembly = new AssemblyModel { Name = "Fixture", Version = new Version(1,2,3,4), PublicKeyToken = 0x0807060504030201 };
            Core = new AssemblyModel { Name = "mscorlib", Version = new Version(4,0,0,0) };
            TypeDef Define(int index, AssemblyModel assembly, string ns, string name)
            {
                var type = new TypeDef { Index = index, Assembly = assembly, Name = name, Namespace = ns };
                type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type); return type;
            }
            Container = Define(0, Assembly, "Fixture", "Container"); Owner = Define(1, Assembly, "", "Owner"); Owner.DeclaringType = Container;
            Int32 = Define(2, Core, "System", "Int32"); Int64 = Define(3, Core, "System", "Int64");
            Model.Types = [Container, Owner, Int32, Int64]; Model.Assemblies = [Assembly, Core];
            Method = new MethodDef { Name = "Invoke", DeclaringType = Owner, Flags = MethodDef.Static,
                ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [
                    new ParamDef { Position = 0, Name = "first", Type = Model.Sigs.ByRef(Model.Sigs.Primitive(Il2CppTypeEnum.I4)) },
                    new ParamDef { Position = 1, Name = "second", Type = Model.Sigs.Pointer(Model.Sigs.Primitive(Il2CppTypeEnum.I8)) }] };
            Owner.Methods = [Method]; Model.Methods = [Method];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        }
        public string? Signature() => (string?)Invoke("NativeRequestSignature", Analysis, Method);
        public string? TypeName(TypeSig type) => (string?)Invoke("NativeRequestType", Analysis, type);
    }
    private const string Expected = "Fixture.Container+Owner, Fixture, Version=1.2.3.4, Culture=neutral, PublicKeyToken=0102030405060708::Invoke(System.Int32&, mscorlib, Version=4.0.0.0, Culture=neutral, PublicKeyToken=null|System.Int64*, mscorlib, Version=4.0.0.0, Culture=neutral, PublicKeyToken=null)";
    private static void Signatures()
    {
        var s = new Scene(); Check(s.Signature() == Expected, "Exact assembly-qualified owner, nested type separator and ordered parameter identities");
        s.Method.Parameters[0].Name = "renamed"; s.Method.ReturnType = s.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        Check(s.Signature() == Expected, "Native request identity excludes parameter names and return type");
        s.Method.Parameters = s.Method.Parameters.Reverse().ToArray(); Check(s.Signature() != Expected, "Parameter order is significant");
        var token = new Scene(); token.Assembly.PublicKeyToken = 0x0100;
        Check(token.Signature()!.StartsWith("Fixture.Container+Owner, Fixture, Version=1.2.3.4, Culture=neutral, PublicKeyToken=null::"),
            "Native formatter tests token byte zero rather than the whole integer");
        var flags = new Scene(); flags.Assembly.Culture = "fr-FR"; flags.Assembly.Flags = 0x100;
        Check(flags.Signature()!.Contains("Culture=fr-FR, PublicKeyToken=0102030405060708, Retargetable=Yes::"), "Culture and retargetable assembly flags survive");
        flags.Assembly.Name = "WindowsRuntimeMetadata";
        Check(flags.Signature()!.Contains(", ContentType=WindowsRuntime::"), "Native Windows runtime assembly identity suffix");
        Action<Scene>[] invalid = [
            f => f.Method.Flags = 0,
            f => f.Method.Flags |= 0x40,
            f => f.Method.Flags |= 0x400,
            f => f.Method.Name += "$BurstManaged",
            f => f.Method.Name = "Bad|Name",
            f => f.Method.GenericParameters = [new GenericParam()],
            f => f.Owner.GenericParameters = [new GenericParam()],
            f => f.Container.GenericParameters = [new GenericParam()],
            f => f.Container.Name = "Bad,Name",
            f => f.Assembly.Name = "Bad(Name)",
            f => f.Assembly.Culture = "bad,culture",
            f => f.Assembly.Version = new Version(1, 2),
            f => f.Container.Namespace = "非ASCII",
            f => f.Owner.DeclaringType = f.Owner,
            f => f.Container.DeclaringType = f.Owner,
            f => f.Method.Parameters[0].Type = f.Model.Sigs.SzArray(f.Int32.Sig),
            f => f.Method.Parameters[0].Type = f.Model.Sigs.Pointer(f.Model.Sigs.Pointer(f.Int32.Sig)),
            f => f.Method.Parameters[0].Type = f.Model.Sigs.ByRef(f.Model.Sigs.ByRef(f.Int32.Sig)),
            f => f.Method.Parameters[0].Type = f.Model.Sigs.GenericParam(new GenericParam { Index = 0 }),
            f => f.Model.Types = [f.Owner, f.Container],
            f => f.Model.Types = [.. f.Model.Types, new TypeDef { Namespace = "System", Name = "Int32", Assembly = f.Core }],
            f => f.Method.Name = new string('x', 16384)
        ];
        foreach (Action<Scene> change in invalid)
        { var f = new Scene(); change(f); Check(f.Signature() == null, "Unsupported or ambiguous identity: " + change.Method.Name); }
        var shortName = new Scene(); shortName.Method.Parameters = []; Check(shortName.Signature() == null, "Unproved native short-hash path is refused");
        var direct = new Scene(); Check(direct.TypeName(direct.Owner.Sig) != null, "Closed metadata definition uses its own assembly identity");
    }
    private static void Hashes(string path)
    {
        int count = 0; bool signature = false;
        foreach (string line in File.ReadLines(path))
        {
            string[] columns = line.Split('\t');
            if (columns.Length != 2 || columns[1].Length != 32) throw new InvalidDataException("Malformed reference hash case at line " + (count + 1));
            string input = Encoding.UTF8.GetString(Convert.FromHexString(columns[0]));
            string actual = (string)Invoke("NativeRequestHash", input)!;
            Check(actual == columns[1], $"Reference hash mismatch at case {count}, bytes={Encoding.UTF8.GetByteCount(input)}: expected {columns[1]}, actual {actual}");
            signature |= input == Expected; count++;
        }
        Check(count == 1342 && signature, "Complete independently generated tail/block/maximum/UTF8/signature corpus");
        foreach (int length in new[] { 0, 191, 16385 })
        {
            bool rejected = false;
            try { _ = Invoke("NativeRequestHash", new string('x', length)); }
            catch (TargetInvocationException error) when (error.InnerException is ArgumentOutOfRangeException) { rejected = true; }
            Check(rejected, "Unsupported native hash length fails explicitly: " + length);
        }
        Console.WriteLine($"BURST_REQUEST_HASH_PASS reference_cases={count}");
    }
    private static void Main(string[] args)
    {
        if (args.Length != 1) throw new ArgumentException("Expected the C++ reference oracle case file.");
        Signatures(); Hashes(args[0]);
        Console.WriteLine($"BURST_REQUEST_IDENTITY_PASS assertions={assertions}");
    }
}
