using System.Reflection;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

public static class EhOracleHooks
{
    public static int Calls;
    public static void OriginalConditionalCall(bool shouldThrow)
    {
        Calls++;
        if (shouldThrow) throw new InvalidOperationException("original conditional throw");
    }
}

internal static class EhClrCases
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private static void Check(bool condition, string why)
    { if (!condition) throw new InvalidDataException(why); }

    internal static void Run(ElfImage image)
    {
        image.Exports.Add("fixture_next_function", 0x1040);
        // An external helper's body is unavailable to the caller. Keep an opaque native
        // transfer, then bind its declared bool->void contract to the independent CLR oracle.
        ulong basis = (ulong)typeof(NativeImage).GetField("MemoryBase", Hidden)!.GetValue(image)!;
        var memory = (byte[])typeof(NativeImage).GetField("Memory", Hidden)!.GetValue(image)!;
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan((int)(0x3020 - basis), 4), 0xd61f0200);
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Hidden, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Hidden, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
        var model = new Il2CppModel(image, metadata, binary);
        var assembly = new AssemblyModel { Name = "IslandExceptionClr" + Guid.NewGuid().ToString("N") };
        assembly.ImageName = assembly.Name + ".dll";
        var owner = new TypeDef { Index = 0, Token = 0x02000001, Assembly = assembly,
            Namespace = "Fixture", Name = "Program", Flags = 1 };
        var payload = new TypeDef { Index = 1, Token = 0x02000002, Assembly = assembly,
            Namespace = "Fixture", Name = "Payload", Flags = 1 | TypeDef.SequentialLayout,
            IsValueType = true, Sizes = new RawTypeSizes(24, 8, 0, 0) };
        owner.Sig = model.Sigs.TypeDef(owner); payload.Sig = model.Sigs.TypeDef(payload);
        var integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        payload.Fields = [new FieldDef { Index = 0, Token = 0x04000001, DeclaringType = payload, Name = "Input",
            Type = integer, Attrs = 6, Offset = 16 },
            new FieldDef { Index = 1, Token = 0x04000002, DeclaringType = payload, Name = "Observed",
                Type = integer, Attrs = 6, Offset = 20 }];
        var read = new MethodDef { Index = 0, Token = 0x06000001, DeclaringType = owner, Name = "Read",
            Address = 0x0ff0, ReturnType = integer, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
            Parameters = [new ParamDef { Position = 0, Name = "data", Type = model.Sigs.ByRef(payload.Sig) },
                new ParamDef { Position = 1, Name = "shouldThrow", Type = model.Sigs.Primitive(Il2CppTypeEnum.Boolean) }] };
        var called = new MethodDef { Index = 1, Token = 0x06000002, DeclaringType = owner, Name = "ConditionalCall",
            Address = 0x3020, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void), Flags = 6 | MethodDef.Static,
            Slot = MethodDef.InvalidSlot, Parameters = [new ParamDef { Position = 0, Name = "shouldThrow",
                Type = model.Sigs.Primitive(Il2CppTypeEnum.Boolean) }] };
        owner.Methods = [read, called]; assembly.Types.AddRange([owner, payload]);
        model.Assemblies = [assembly]; model.Types = [owner, payload]; model.Fields = payload.Fields; model.Methods = [read, called];
        model.MethodsByAddress[read.Address] = [read]; model.MethodsByAddress[called.Address] = [called];
        var emitter = new AssemblyEmitter(model);
        using var core = EmissionCoreLibrary.Attach(model, emitter);
        owner.BaseType = model.FindType("System.Object")!.Sig;
        payload.BaseType = model.FindType("System.ValueType")!.Sig;
        var analysis = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        var recovered = new MethodPipeline(analysis).Recover(read);
        Check(recovered.Problems.Count == 0, "Complete synthetic native caller has no HIR gaps: " + string.Join("; ", recovered.Problems));
        emitter.Build();
        string? refusal = new BodyEmitter(emitter, model).Emit(read, recovered);
        Check(refusal == null, "Recovered native caller emits complete CLR body: " + refusal);
        var helper = emitter[called]; helper.Body = new Mono.Cecil.Cil.MethodBody(helper);
        ILProcessor il = helper.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Call, helper.Module.ImportReference(typeof(EhOracleHooks).GetMethod(nameof(EhOracleHooks.OriginalConditionalCall))!));
        il.Emit(OpCodes.Ret);
        using var stream = new MemoryStream(); emitter.Assemblies[assembly].Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type dataType = loaded.GetType("Fixture.Payload", true)!;
        MethodInfo method = loaded.GetType("Fixture.Program", true)!.GetMethod("Read")!;
        int cases = 0;
        foreach (bool throws in new[] { false, true })
        foreach (int input in new[] { 0, 37, int.MinValue, int.MaxValue })
        {
            object value = Activator.CreateInstance(dataType)!;
            dataType.GetField("Input")!.SetValue(value, input);
            dataType.GetField("Observed")!.SetValue(value, 123);
            object[] args = [value, throws]; EhOracleHooks.Calls = 0;
            int result = (int)method.Invoke(null, args)!;
            Check(result == (throws ? 77 : 55) && EhOracleHooks.Calls == 1 &&
                (int)dataType.GetField("Observed")!.GetValue(args[0])! == input,
                "Original load/store and exactly-once call retain normal/caught behavior");
            cases++;
        }
        Console.WriteLine($"EH_RETURNING_LOAD_ISLAND_CLR_PASS cases={cases}");
    }
}
