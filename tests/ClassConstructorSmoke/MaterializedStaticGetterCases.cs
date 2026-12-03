using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using MA = Mono.Cecil.MethodAttributes;
using TA = Mono.Cecil.TypeAttributes;

internal static partial class WiderGetterTypeCases
{
    private static (int Cases, int Emitted, int Runtime) MaterializedStaticConstructorCases()
    {
        string[] modes = ["single", "two-parameters", "missing-annotation", "aliased-node", "try-finally", "finally-extra-read",
            "address-taken", "extra-read", "extra-definition", "different-local", "annotation-conflict",
            "declaration-conflict", "nonadjacent", "cross-block", "wrapped-argument", "narrow-parameter",
            "unrelated-parameter", "foreign-parameter", "mutable-field", "nonpublic-getter", "hidden-cache-receiver"];
        int emitted = 0, runtime = 0;
        foreach (string mode in modes)
        {
            bool positive = mode is "single" or "two-parameters" or "missing-annotation" or "aliased-node" or "try-finally";
            var f = new Fixture("exact-return");
            TypeSig text = f.Model.Sigs.Primitive(Il2CppTypeEnum.String);
            TypeSig i4 = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            f.Concrete.BaseType = f.Owner.Sig;
            f.Concrete.DeclaringType = f.Owner; f.Concrete.Flags = 3;
            f.Owner.Interfaces = [f.Model.Sigs.GenericInst(f.Contract, [text])];
            f.Field.Attrs = 0x31;
            f.Getter.Flags = MethodDef.Static | 6; f.Getter.ReturnType = f.Owner.Sig;
            f.Read.Object = null; f.Read.Type = f.Concrete.Sig;
            var sink = new TypeDef { Index = 60, Namespace = "Fixture", Name = "Sink\u00601",
                Assembly = f.Host.Assembly, Flags = 1, BaseType = f.ObjectRoot.Sig };
            sink.Sig = f.Model.Sigs.TypeDef(sink);
            var parameter = new Rewind.Model.GenericParam { Index = 60, Name = "T", Position = 0, OwnerType = sink };
            sink.GenericParameters = [parameter];
            TypeSig declared = f.Model.Sigs.GenericInst(sink, [text]);
            TypeSig argument = f.Model.Sigs.GenericParam(mode == "foreign-parameter"
                ? new Rewind.Model.GenericParam { Index = 61, Name = "Foreign", Position = 0, OwnerType = f.Host }
                : parameter);
            TypeSig consumer = mode == "narrow-parameter" ? f.Concrete.Sig :
                mode == "unrelated-parameter" ? f.ExceptionType.Sig : f.Model.Sigs.GenericInst(f.Contract, [argument]);
            bool two = mode == "two-parameters";
            var ctor = new MethodDef { Index = 60, Name = ".ctor", DeclaringType = sink, Flags = 6,
                ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = two ? [new() { Position = 0, Type = i4 }, new() { Position = 1, Type = consumer }]
                    : [new() { Position = 0, Type = consumer }] };
            sink.Methods = [ctor];
            if (mode == "mutable-field") f.Field.Attrs = 0x11;
            if (mode == "nonpublic-getter") f.Getter.Flags = MethodDef.Static | 1;
            var body = new HMethod { Method = f.Caller };
            var block = new HBlock { Id = 0 }; body.Blocks.Add(block);
            HVar value = body.NewLocal(f.Concrete.Sig), result = body.NewLocal(declared);
            var target = new HLocal(value) { Type = f.Concrete.Sig };
            HLocal use = mode == "aliased-node" ? target : new HLocal(value) { Type = f.Concrete.Sig };
            if (mode == "missing-annotation") target.Type = use.Type = null;
            if (mode == "annotation-conflict") use.Type = f.Owner.Sig;
            if (mode == "declaration-conflict") value.Type = f.Owner.Sig;
            if (mode == "address-taken") value.AddressTaken = true;
            if (mode == "different-local") use = new HLocal(body.NewLocal(f.Concrete.Sig)) { Type = f.Concrete.Sig };
            HExpr supplied = mode == "wrapped-argument" ? new HTypeExpr(HTypeOp.CastClass, f.Concrete.Sig, use)
                { Type = f.Concrete.Sig } : use;
            var creation = new HNewObject { Constructor = ctor, DeclaringType = declared, Type = declared,
                Arguments = two ? [new HConst(7, i4), supplied] : [supplied] };
            var read = new HAssign(target, f.Read) { Address = 0x3104 };
            HCall Marker(MethodDef m) => new() { Method = m, Type = m.ReturnType, Arguments = [] };
            block.Statements.Add(new HEval(Marker(f.Before)) { Address = 0x3100 });
            if (mode == "extra-definition")
                block.Statements.Add(new HAssign(new HLocal(value) { Type = f.Concrete.Sig }, new HConst(null, f.Concrete.Sig)));
            block.Statements.Add(read);
            if (mode == "nonadjacent") block.Statements.Add(new HEval(Marker(f.After)));
            HBlock consumerBlock = block;
            if (mode == "cross-block")
            {
                consumerBlock = new HBlock { Id = 1 }; body.Blocks.Add(consumerBlock);
            }
            consumerBlock.Statements.Add(new HAssign(new HLocal(result) { Type = declared }, creation) { Address = 0x3108 });
            if (mode == "extra-read") consumerBlock.Statements.Add(new HEval(new HLocal(value) { Type = f.Concrete.Sig }));
            if (mode == "hidden-cache-receiver")
            {
                var cache = new HField { Field = f.Field, Object = new HLocal(value) { Type = f.Concrete.Sig },
                    Type = f.Concrete.Sig };
                var cachedCreation = new HNewObject { Constructor = ctor, DeclaringType = declared, Type = declared,
                    Arguments = [new HConst(null, consumer)] };
                consumerBlock.Statements.Add(new HEval(new HCachedDelegate(cache, cachedCreation) { Type = declared }));
            }
            consumerBlock.Statements.Add(new HEval(Marker(f.After)) { Address = 0x310C });
            consumerBlock.Statements.Add(new HReturn(new HLocal(result) { Type = declared }) { Address = 0x3110 });
            MethodDef? cleanup = null;
            if (mode is "try-finally" or "finally-extra-read")
            {
                block.Scope = 0;
                var entry = new HBlock { Id = 3 };
                entry.Statements.Add(new HJump(block));
                body.Blocks.Insert(0, entry);
                var handler = new HBlock { Id = 1, Scope = 1 };
                var exit = new HBlock { Id = 2 };
                var returned = block.Statements[^1]; block.Statements.RemoveAt(block.Statements.Count - 1);
                block.Statements.Add(new HJump(exit)); exit.Statements.Add(returned);
                cleanup = new MethodDef { Index = 62, Name = "Finally", DeclaringType = f.Host,
                    Flags = MethodDef.Static | 6, ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [] };
                handler.Statements.Add(new HEval(Marker(cleanup)));
                if (mode == "finally-extra-read") handler.Statements.Add(new HEval(new HLocal(value) { Type = f.Concrete.Sig }));
                handler.Statements.Add(new HEndFinally());
                body.Blocks.Add(handler); body.Blocks.Add(exit);
                body.TryRegions[0] = new HTryRegion { Index = 0, Outer = -1, Entry = block, HandlerEntry = handler, Finally = true };
            }
            int statementCount = body.Blocks.Sum(b => b.Statements.Count);
            AccessorFolding.Run(body, f.Analysis);
            Check(body.Blocks.Sum(b => b.Statements.Count) == statementCount && read.Address == 0x3104,
                mode + ": no expression, effect or exception boundary moves");
            if (positive)
            {
                Check(read.Value is HCall call && ReferenceEquals(call.Method, f.Getter) &&
                    ReferenceEquals(call.Type, f.Owner.Sig) && body.Problems.Count == 0,
                    mode + ": materialized read uses only the exact public getter");
                Check(ReferenceEquals(value.Type, f.Owner.Sig) && ReferenceEquals(target.Type, value.Type) &&
                    ReferenceEquals(use.Type, value.Type), mode + ": sole temporary and both annotations use the declared public return");
                Check(ReferenceEquals(creation.Arguments[two ? 1 : 0], use), mode + ": exact local identity and argument order retained");
                runtime += EmitMaterializedGetter(f, body, sink, ctor, two, cleanup); emitted++;
            }
            else
            {
                Check(read.Value is HOpaque { Text: "unproved_wider_getter_field_read" } && body.Problems.Count == 1,
                    mode + ": missing consumer/lifetime proof remains an explicit gap");
                Check(!body.Notes.Any(n => n.StartsWith("restored exact static getter through single-use", StringComparison.Ordinal)),
                    mode + ": rejection cannot record a materialized proof");
            }
        }
        return (modes.Length, emitted, runtime);
    }

    private static int EmitMaterializedGetter(Fixture f, HMethod body, TypeDef sink, MethodDef ctor, bool two, MethodDef? cleanup = null)
    {
        string name = "MaterializedGetter_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var own = AssemblyDefinition.ReadAssembly(typeof(MaterializedGetterOwner).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        var module = assembly.MainModule;
        var host = new TypeDefinition("Fixture", "ProbeHost", TA.Public, module.TypeSystem.Object); module.Types.Add(host);
        var probe = new MethodDefinition("Probe", MA.Public | MA.Static, module.TypeSystem.Object); host.Methods.Add(probe);
        var owner = own.MainModule.GetType(typeof(MaterializedGetterOwner).FullName!);
        var concrete = owner.NestedTypes.Single(t => t.Name == "Concrete");
        var contract = own.MainModule.GetType(typeof(MaterializedGetterContract<>).FullName!);
        var runtimeSink = own.MainModule.GetType(typeof(MaterializedGetterSink<>).FullName!);
        var effects = own.MainModule.GetType(typeof(MaterializedGetterRuntime).FullName!);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        types[f.Owner] = owner; types[f.Concrete] = concrete; types[f.Contract] = contract;
        types[f.Host] = host; types[sink] = runtimeSink; types[f.ObjectRoot] = core.MainModule.GetType("System.Object");
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        methods[f.Getter] = owner.Methods.Single(m => m.Name == "Get");
        methods[f.Caller] = probe;
        methods[f.Before] = effects.Methods.Single(m => m.Name == "Before");
        methods[f.After] = effects.Methods.Single(m => m.Name == "After");
        if (cleanup != null) methods[cleanup] = effects.Methods.Single(m => m.Name == "Finally");
        methods[ctor] = runtimeSink.Methods.Single(m => m.IsConstructor && m.Parameters.Count == (two ? 2 : 1));
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Program.Private)!.GetValue(emitter)!;
        fields[f.Field] = owner.Fields.Single(v => v.Name == "Value");
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Check(error == null, "production BodyEmitter accepts the complete public-local path: " + error);
        var instructions = probe.Body.Instructions.ToArray();
        string[] order = instructions.Where(i => i.OpCode.Code is Code.Call or Code.Callvirt or Code.Newobj)
            .Select(i => ((MethodReference)i.Operand).Name).ToArray();
        Check(order.SequenceEqual(cleanup == null ? new[] { "Before", "Get", ".ctor", "After" } : new[] { "Before", "Get", ".ctor", "After", "Finally" }),
            "emitted calls preserve the original read/constructor/effect order exactly once");
        Check(probe.Body.Variables.All(v => v.VariableType.FullName != concrete.FullName) &&
            !instructions.Any(i => i.OpCode.Code is Code.Castclass or Code.Ldsfld or Code.Ldfld),
            "emitted body has no private concrete temporary, private field read or narrowing cast");
        using var bytes = new MemoryStream(); assembly.Write(bytes);
        var loaded = Assembly.Load(bytes.ToArray()); var method = loaded.GetType(host.FullName, true)!.GetMethod("Probe")!;
        for (int i = 0; i < 3; i++)
        {
            MaterializedGetterRuntime.Trace = 0; MaterializedGetterRuntime.Seen = null; MaterializedGetterRuntime.Throw = i == 2;
            object? result = null; Exception? failure = null;
            try { result = method.Invoke(null, null); }
            catch (TargetInvocationException e) { failure = e.InnerException; }
            Check(MaterializedGetterRuntime.Trace == (cleanup == null ? (i == 2 ? 12 : 123) : (i == 2 ? 124 : 1234)),
                "whole emitted body preserves observable order including constructor throw");
            Check(ReferenceEquals(MaterializedGetterRuntime.Seen, MaterializedGetterOwner.Get()),
                "constructor receives the original identical object through its public interface");
            Check(i == 2 ? failure is ArgumentException : failure == null && result is MaterializedGetterSink<string>,
                "normal result and original constructor exception propagate directly");
        }
        MaterializedGetterRuntime.Throw = false;
        return 3;
    }
}

public interface MaterializedGetterContract<T> { }
public class MaterializedGetterOwner : MaterializedGetterContract<string>
{
    private sealed class Concrete : MaterializedGetterOwner { }
    private static readonly Concrete Value = new();
    public static MaterializedGetterOwner Get() => Value;
}
public sealed class MaterializedGetterSink<T>
{
    public MaterializedGetterSink(MaterializedGetterContract<T> value)
    {
        MaterializedGetterRuntime.Seen = value;
        MaterializedGetterRuntime.Trace = MaterializedGetterRuntime.Trace * 10 + 2;
        if (MaterializedGetterRuntime.Throw) throw new ArgumentException("constructor");
    }
    public MaterializedGetterSink(int ignored, MaterializedGetterContract<T> value) : this(value) { }
}
public static class MaterializedGetterRuntime
{
    public static int Trace;
    public static object? Seen;
    public static bool Throw;
    public static void Before() => Trace = Trace * 10 + 1;
    public static void After() => Trace = Trace * 10 + 3;
    public static void Finally() => Trace = Trace * 10 + 4;
}
