using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using ModelType = Rewind.Model.TypeDef;
using MethodAttributes = Mono.Cecil.MethodAttributes;
using FieldAttributes = Mono.Cecil.FieldAttributes;
using TypeAttributes = Mono.Cecil.TypeAttributes;

internal static partial class EnumFlagCases
{
    private static void EmitAndRun()
    {
        Check(BitConverter.IsLittleEndian && Unsafe.SizeOf<NullableEnumProbe?>() == 8,
            "runtime oracle needs the same nullable enum byte extent");
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        using var own = AssemblyDefinition.ReadAssembly(typeof(NullableEnumProbe).Assembly.Location);
        foreach (VT width in new[] { VT.I32, VT.I64 })
        foreach (bool effectful in new[] { false, true })
        foreach (bool boolean in new[] { false, true })
        {
            var f = new EnumFixture();
            HMethod body = f.Build(width, effectful, boolean);
            HirCleanup.Run(body);
            string name = "EnumFlag_" + Guid.NewGuid().ToString("N");
            using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
            ModuleDefinition module = assembly.MainModule;
            var host = new TypeDefinition("", "EnumFlagHost", TypeAttributes.Public, module.TypeSystem.Object); module.Types.Add(host);
            TypeReference nullable = module.ImportReference(typeof(NullableEnumProbe?));
            FieldDefinition Field(string fieldName, TypeReference type)
            { var field = new FieldDefinition(fieldName, FieldAttributes.Public | FieldAttributes.Static, type); host.Fields.Add(field); return field; }
            FieldDefinition trace = Field("Trace", module.TypeSystem.Int32), calls = Field("Calls", module.TypeSystem.Int32);
            FieldDefinition failure = Field("Failure", module.ImportReference(typeof(Exception)));
            var produce = new MethodDefinition("Produce", MethodAttributes.Public | MethodAttributes.Static, nullable);
            produce.Parameters.Add(new ParameterDefinition(nullable)); host.Methods.Add(produce);
            var il = produce.Body.GetILProcessor();
            il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
            il.Emit(OpCodes.Ldsfld, trace); il.Emit(OpCodes.Ldc_I4_S, (sbyte)10); il.Emit(OpCodes.Mul);
            il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, trace);
            Instruction success = Instruction.Create(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldsfld, failure); il.Emit(OpCodes.Brfalse, success);
            il.Emit(OpCodes.Ldsfld, failure); il.Emit(OpCodes.Throw); il.Append(success); il.Emit(OpCodes.Ret);
            var mark = new MethodDefinition("Mark", MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Void);
            host.Methods.Add(mark); il = mark.Body.GetILProcessor();
            il.Emit(OpCodes.Ldsfld, trace); il.Emit(OpCodes.Ldc_I4_S, (sbyte)10); il.Emit(OpCodes.Mul);
            il.Emit(OpCodes.Ldc_I4_2); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, trace); il.Emit(OpCodes.Ret);
            var test = new MethodDefinition("Test", MethodAttributes.Public | MethodAttributes.Static,
                boolean ? module.TypeSystem.Boolean : module.TypeSystem.UInt64);
            test.Parameters.Add(new ParameterDefinition(nullable)); host.Methods.Add(test);
            var emitter = new AssemblyEmitter(f.Model);
            var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", hidden)!.GetValue(emitter)!;
            TypeDefinition nullableDefinition = core.MainModule.GetType("System.Nullable`1");
            types.Add(f.Owner, nullableDefinition); types.Add(f.EnumBase, core.MainModule.GetType("System.Enum"));
            types.Add(f.ValueType, core.MainModule.GetType("System.ValueType")); types.Add(f.Object, core.MainModule.GetType("System.Object"));
            types.Add(f.Payload, own.MainModule.GetType("NullableEnumProbe")); types.Add(f.Host, host);
            var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", hidden)!.GetValue(emitter)!;
            methods.Add(f.Getter, nullableDefinition.Methods.Single(m => m.Name == "get_HasValue"));
            methods.Add(f.Caller, test); methods.Add(f.Producer, produce); methods.Add(f.Marker, mark);
            var parameters = (Dictionary<Rewind.Model.GenericParam, GenericParameter>)typeof(AssemblyEmitter).GetField("_genericParams", hidden)!.GetValue(emitter)!;
            parameters.Add(f.Parameter, nullableDefinition.GenericParameters[0]);
            string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
            Check(error == null, "whole nullable enum body failed to emit: " + error);
            Check(test.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "get_HasValue") == 1,
                "keep one public byte getter on the actual enum");
            Check(test.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "Produce") == (effectful ? 1 : 0),
                "source producer executes once");
            Check(test.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "Mark") == 1,
                "observable effect remains");
            Check(test.Body.Instructions.All(i => i.OpCode.Code is not (Code.Box or Code.Unbox_Any)),
                "the byte projection does not invent boxing");
            using var bytes = new MemoryStream(); assembly.Write(bytes); bytes.Position = 0;
            var context = new AssemblyLoadContext(name, isCollectible: true);
            try
            {
                Type loaded = context.LoadFromStream(bytes).GetType("EnumFlagHost")!;
                MethodInfo entry = loaded.GetMethod("Test")!;
                var number = boolean ? null : entry.CreateDelegate<Func<NullableEnumProbe?, ulong>>();
                var truth = boolean ? entry.CreateDelegate<Func<NullableEnumProbe?, bool>>() : null;
                FieldInfo runtimeTrace = loaded.GetField("Trace")!, runtimeCalls = loaded.GetField("Calls")!, runtimeFailure = loaded.GetField("Failure")!;
                foreach (uint payload in new[] { 0u, 0x80000000u, 0xFFFFFFFFu })
                for (uint flag = 0; flag < 256; flag++)
                {
                    ulong raw = ((ulong)payload << 32) | ((payload ^ 0xA55AA500u) & 0xFFFFFF00u) | flag;
                    NullableEnumProbe? value = Unsafe.As<ulong, NullableEnumProbe?>(ref raw);
                    runtimeTrace.SetValue(null, 0); runtimeCalls.SetValue(null, 0);
                    if (boolean) Check(truth!(value) == (flag != 0), "whole bool result differs from original low-byte mask");
                    else Check(number!(value) == flag, "whole numeric result normalized a raw bool byte or inspected padding");
                    Check((int)runtimeTrace.GetValue(null)! == (effectful ? 12 : 2) &&
                        (int)runtimeCalls.GetValue(null)! == (effectful ? 1 : 0), "source/effect order or call count changed");
                    _runtime++;
                }
                if (effectful)
                {
                    var expected = new InvalidOperationException("source exception identity");
                    runtimeFailure.SetValue(null, expected); runtimeTrace.SetValue(null, 0); runtimeCalls.SetValue(null, 0);
                    Exception? caught = null;
                    try { if (boolean) _ = truth!(NullableEnumProbe.Zero); else _ = number!(NullableEnumProbe.Zero); }
                    catch (Exception e) { caught = e; }
                    Check(ReferenceEquals(caught, expected) && (int)runtimeTrace.GetValue(null)! == 1 &&
                        (int)runtimeCalls.GetValue(null)! == 1, "source exception must precede the marker and preserve identity");
                    _runtime++;
                }
            }
            finally { context.Unload(); }
        }
    }
}
