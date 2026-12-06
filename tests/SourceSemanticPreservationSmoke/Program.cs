using System.Diagnostics;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Output;
using TA = Mono.Cecil.TypeAttributes;
using MA = Mono.Cecil.MethodAttributes;
using FA = Mono.Cecil.FieldAttributes;

static void Check(bool pass, string message) { if (!pass) throw new InvalidOperationException(message); }
if (args is ["--probe-legacy"])
{
    var cleanup = typeof(Decompiler).GetMethod("SourceCleanup", BindingFlags.NonPublic | BindingFlags.Static);
    var sanitize = typeof(Decompiler).GetMethods(BindingFlags.NonPublic | BindingFlags.Static)
        .SingleOrDefault(m => m.Name == "SanitizeIdentifiers" &&
            m.GetParameters().Length == 1 && m.GetParameters()[0].ParameterType == typeof(string).MakeByRefType());
    foreach (string input in new[] {
        "state._version = SideEffect();\n", "int n = state._version;\n",
        "int size = business._size;\n", "business.AddWithResize(value);\n",
        "alias = ref target;\n", "string s = \"state._version <Run>d__7 state._bits\";\n",
        "holder.<Amount>k__BackingField.X = SideEffect();\n",
        "int bits = business._bits.Length;\n" })
    {
        object?[] parameters = [input];
        sanitize?.Invoke(null, parameters); cleanup?.Invoke(null, parameters);
        Console.WriteLine(JsonSerializer.Serialize(new { input, output = (string)parameters[0]!,
            changed = input != (string)parameters[0]!, cleanup_present = cleanup != null }));
    }
    Console.WriteLine("IDENTIFIER_API " + string.Join(" | ", typeof(Identifier).GetMethods()
        .Where(m => m.Name == "Create" || m.Name == "set_Name").Select(m => m.ToString())));
    return;
}
string root = Path.Combine(Path.GetTempPath(), "rewind-source-semantics-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
try
{
    string input = Path.Combine(root, "Original.dll");
    using (var a = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("Original", new Version(1, 0)),
        "Original", ModuleKind.Dll))
    {
        var m = a.MainModule;
        TypeDefinition Type(string name)
        {
            var t = new TypeDefinition("Fixture", name, TA.Public | TA.Abstract | TA.Sealed, m.TypeSystem.Object);
            m.Types.Add(t); return t;
        }
        var host = Type("Host"); var business = Type("Business");
        FieldDefinition Field(TypeDefinition owner, string name, TypeReference type)
        {
            var f = new FieldDefinition(name, FA.Public | FA.Static, type); owner.Fields.Add(f); return f;
        }
        MethodDefinition Method(TypeDefinition owner, string name, TypeReference type)
        {
            var method = new MethodDefinition(name, MA.Public | MA.Static, type); owner.Methods.Add(method); return method;
        }
        var version = Field(business, "_version", m.TypeSystem.Int32);
        var size = Field(business, "_size", m.TypeSystem.Int32);
        var effects = Field(host, "Effects", m.TypeSystem.Int32);
        var backing = Field(business, "<Amount>k__BackingField", m.TypeSystem.Int32);
        var touch = Method(host, "Touch", m.TypeSystem.Int32); var il = touch.Body.GetILProcessor();
        il.Emit(OpCodes.Ldsfld, effects); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add);
        il.Emit(OpCodes.Stsfld, effects); il.Emit(OpCodes.Ldc_I4_7); il.Emit(OpCodes.Ret);
        var scenario = Method(host, "SideEffects", m.TypeSystem.Int32); il = scenario.Body.GetILProcessor();
        il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Stsfld, effects);
        il.Emit(OpCodes.Call, touch); il.Emit(OpCodes.Stsfld, version);
        il.Emit(OpCodes.Ldsfld, version); il.Emit(OpCodes.Ldc_I4, 100); il.Emit(OpCodes.Mul);
        il.Emit(OpCodes.Ldsfld, effects); il.Emit(OpCodes.Add); il.Emit(OpCodes.Ret);
        var count = Method(host, "BusinessSize", m.TypeSystem.Int32); il = count.Body.GetILProcessor();
        il.Emit(OpCodes.Ldc_I4, 19); il.Emit(OpCodes.Stsfld, size); il.Emit(OpCodes.Ldsfld, size); il.Emit(OpCodes.Ret);
        var stored = Method(host, "BackingField", m.TypeSystem.Int32); il = stored.Body.GetILProcessor();
        il.Emit(OpCodes.Ldc_I4, 11); il.Emit(OpCodes.Stsfld, backing); il.Emit(OpCodes.Ldsfld, backing); il.Emit(OpCodes.Ret);
        var literal = Method(host, "Literal", m.TypeSystem.String); il = literal.Body.GetILProcessor();
        il.Emit(OpCodes.Ldstr, "state._version <Run>d__7 state._bits holder.<Amount>k__BackingField");
        il.Emit(OpCodes.Ret);
        var custom = Method(business, "AddWithResize", m.TypeSystem.Int32); il = custom.Body.GetILProcessor();
        il.Emit(OpCodes.Ldc_I4, 23); il.Emit(OpCodes.Ret);
        var customCaller = Method(host, "CustomMethod", m.TypeSystem.Int32); il = customCaller.Body.GetILProcessor();
        il.Emit(OpCodes.Call, custom); il.Emit(OpCodes.Ret);
        var refMethod = Method(host, "ByRefAlias", m.TypeSystem.Int32);
        refMethod.Body.InitLocals = true;
        refMethod.Body.Variables.Add(new VariableDefinition(new ByReferenceType(m.TypeSystem.Int32)));
        il = refMethod.Body.GetILProcessor();
        il.Emit(OpCodes.Ldsflda, version); il.Emit(OpCodes.Stloc_0);
        il.Emit(OpCodes.Ldloc_0); il.Emit(OpCodes.Ldc_I4, 31); il.Emit(OpCodes.Stind_I4);
        il.Emit(OpCodes.Ldsfld, version); il.Emit(OpCodes.Ret);
        var values = new List<MethodDefinition>();
        int result = 41;
        foreach (string name in new[] { "<Run>d__1", "Run_d__1", "__RewindId_3C52756E3E645F5F31", "CS$<>8__locals1" })
        {
            var t = Type(name); var value = Method(t, "Value", m.TypeSystem.Int32);
            il = value.Body.GetILProcessor(); il.Emit(OpCodes.Ldc_I4, ++result); il.Emit(OpCodes.Ret); values.Add(value);
        }
        var names = Method(host, "DistinctNames", m.TypeSystem.Int32); il = names.Body.GetILProcessor();
        for (int i = 0; i < values.Count; i++) { il.Emit(OpCodes.Call, values[i]); if (i != 0) il.Emit(OpCodes.Add); }
        il.Emit(OpCodes.Ret);
        a.Write(input);
    }
    string hash = Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(input)));
    var referenceAssembly = System.Runtime.Loader.AssemblyLoadContext.Default.LoadFromAssemblyPath(input);
    var referenceOwner = referenceAssembly.GetType("Fixture.Host", throwOnError: true)!;
    string[] scenarios = ["SideEffects", "BusinessSize", "BackingField", "CustomMethod", "ByRefAlias", "DistinctNames", "Literal"];
    var referenceResults = scenarios.ToDictionary(name => name, name =>
        referenceOwner.GetMethod(name, BindingFlags.Public | BindingFlags.Static)!.Invoke(null, null));
    string output = Path.Combine(root, "source");
    var exported = Decompiler.ExportSource(input, output, new DecompileOptions {
        Threads = 1, StateMachines = true, RawClosures = true, PreserveFloatBoundaries = false,
        Language = ICSharpCode.Decompiler.CSharp.LanguageVersion.CSharp9_0
    });
    Check(exported.TypesWithErrors == 0, "source export reported a decompiler failure");
    Check(hash == Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(input))), "source export changed original PE");
    File.WriteAllText(Path.Combine(output, "Exported.csproj"), """
        <Project Sdk="Microsoft.NET.Sdk">
          <PropertyGroup><TargetFramework>net10.0</TargetFramework><AllowUnsafeBlocks>true</AllowUnsafeBlocks>
          <EnableDefaultCompileItems>true</EnableDefaultCompileItems><GenerateAssemblyInfo>false</GenerateAssemblyInfo>
          <GenerateTargetFrameworkAttribute>false</GenerateTargetFrameworkAttribute><AssemblyName>Exported</AssemblyName>
          <LangVersion>9.0</LangVersion>
          <UseSharedCompilation>false</UseSharedCompilation></PropertyGroup>
        </Project>
        """);
    var process = new ProcessStartInfo("/opt/dotnet10/dotnet") {
        WorkingDirectory = output, RedirectStandardOutput = true, RedirectStandardError = true
    };
    foreach (string argument in new[] { "build", "Exported.csproj", "-c", "Release", "--nologo", "-m:1",
        "--ignore-failed-sources" }) process.ArgumentList.Add(argument);
    using var compiler = Process.Start(process)!;
    Task<string> stdout = compiler.StandardOutput.ReadToEndAsync(), stderr = compiler.StandardError.ReadToEndAsync();
    Check(compiler.WaitForExit(90000), "exported-source compiler exceeded the test deadline");
    string compilerLog = stdout.GetAwaiter().GetResult() + stderr.GetAwaiter().GetResult();
    Check(compiler.ExitCode == 0, "exported source must compile without rewriting its meaning: " + compilerLog);
    var assembly = System.Runtime.Loader.AssemblyLoadContext.Default.LoadFromAssemblyPath(
        Path.Combine(output, "bin", "Release", "net10.0", "Exported.dll"));
    var owner = assembly.GetType("Fixture.Host", throwOnError: true)!;
    object? Run(string name) => owner.GetMethod(name, BindingFlags.Public | BindingFlags.Static)!.Invoke(null, null);
    foreach (var (name, expected) in new[] { ("SideEffects", 701), ("BusinessSize", 19),
        ("BackingField", 11), ("CustomMethod", 23), ("ByRefAlias", 31), ("DistinctNames", 174) })
    {
        Check((int)referenceResults[name]! == expected, name + ": original PE fixture behavior changed");
        Check(Equals(Run(name), referenceResults[name]), name + ": exported runtime behavior differs from original PE");
    }
    Check((string)referenceResults["Literal"]! ==
        "state._version <Run>d__7 state._bits holder.<Amount>k__BackingField", "original literal changed");
    Check(Equals(Run("Literal"), referenceResults["Literal"]), "literal text was rewritten as source code");
    Console.WriteLine("SOURCE_SEMANTIC_PRESERVATION_PASS runtime=7 source_compiled=1 original_pe_unchanged=1 " +
        "distinct_generated_names=4 side_effects=1 byref_alias=1 literals=1 original_pe_runtime=7 language=CSharp9");
}
finally { Directory.Delete(root, true); }
