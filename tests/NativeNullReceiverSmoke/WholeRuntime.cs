using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class WholeRuntime
{
    internal static int Verify(Fixture f,HMethod caller,bool mismatchedIdentity)
    {
        HMethod target=f.Build(f.Target),leaf=f.Build(f.Leaf);
        Program.Check(target.Problems.Count==0 && leaf.Problems.Count==0,"complete generated callees have no recovery gaps");
        if(mismatchedIdentity)Fixture.Calls(caller).Single(c=>ReferenceEquals(c.Method,f.Target)).ReceiverIndependentTarget=f.Leaf;
        string name="NativeNullChain_"+Guid.NewGuid().ToString("N");
        using var output=AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name,new Version(1,0)),name,ModuleKind.Dll);
        using var fixtures=AssemblyDefinition.ReadAssembly(typeof(NativeNullReceiverRuntime.Probe).Assembly.Location);
        var module=output.MainModule;
        TypeDefinition CreateType(string n)
        {
            var t=new TypeDefinition("Generated",n,Mono.Cecil.TypeAttributes.Public|Mono.Cecil.TypeAttributes.Class,module.TypeSystem.Object);
            module.Types.Add(t);return t;
        }
        var host=CreateType("Host");var independent=CreateType("Independent");
        var ctor=new MethodDefinition(".ctor",Mono.Cecil.MethodAttributes.Public|Mono.Cecil.MethodAttributes.HideBySig|
            Mono.Cecil.MethodAttributes.SpecialName|Mono.Cecil.MethodAttributes.RTSpecialName,module.TypeSystem.Void);
        host.Methods.Add(ctor);var ci=ctor.Body.GetILProcessor();ci.Emit(OpCodes.Ldarg_0);
        ci.Emit(OpCodes.Call,module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));ci.Emit(OpCodes.Ret);
        MethodDefinition Method(MethodDef source,TypeDefinition owner)
        {
            var m=new MethodDefinition(source.Name,Mono.Cecil.MethodAttributes.Public|Mono.Cecil.MethodAttributes.HideBySig|
                (source.IsStatic?Mono.Cecil.MethodAttributes.Static:0),source.ReturnType.IsVoid?module.TypeSystem.Void:module.TypeSystem.Int32);
            m.HasThis=!source.IsStatic;
            foreach(var p in source.Parameters)m.Parameters.Add(new ParameterDefinition(p.Name,Mono.Cecil.ParameterAttributes.None,module.TypeSystem.Int32));
            owner.Methods.Add(m);return m;
        }
        var run=Method(f.Caller,host);var invoke=Method(f.Target,independent);var calculate=Method(f.Leaf,independent);
        var emitter=new AssemblyEmitter(f.Model);
        var types=(Dictionary<TypeDef,TypeDefinition>)typeof(AssemblyEmitter).GetField("_types",Fixture.Private)!.GetValue(emitter)!;
        var methods=(Dictionary<MethodDef,MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods",Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition probe=fixtures.MainModule.GetType("NativeNullReceiverRuntime.Probe");
        types.Add(f.Host,host);types.Add(f.TargetOwner,independent);types.Add(f.ProbeOwner,probe);
        methods.Add(f.Caller,run);methods.Add(f.Target,invoke);methods.Add(f.Leaf,calculate);
        foreach(var m in new[]{f.Before,f.After,f.Observe})methods.Add(m,probe.Methods.Single(x=>x.Name==m.Name));
        using var core=AssemblyDefinition.ReadAssembly(typeof(IndexOutOfRangeException).Assembly.Location);
        if(f.IndexException is { } indexException && f.IndexConstructor is { } indexConstructor)
        {
            TypeDefinition actual=core.MainModule.GetType("System.IndexOutOfRangeException");
            types.Add(indexException,actual);
            methods.Add(indexConstructor,actual.Methods.Single(m=>m.Name==".ctor"&&!m.HasParameters));
        }
        foreach(var (method,body) in new[]{(f.Leaf,leaf),(f.Target,target),(f.Caller,caller)})
            Program.Check(new BodyEmitter(emitter,f.Model).Emit(method,body)==null,"production emitter accepts complete "+method.Name);
        Instruction call=run.Body.Instructions.Single(i=>i.Operand is MethodReference m && m.Name=="Invoke");
        Program.Check(call.OpCode.Code==(mismatchedIdentity?Code.Callvirt:Code.Call),"native permission is tied to the exact managed target");
        if(f.Kind=="chain")
            Program.Check(invoke.Body.Instructions.Single(i=>i.Operand is MethodReference m&&m.Name=="Leaf").OpCode.Code==Code.Call,
                "nested unused-this call emits direct call");
        using var bytes=new MemoryStream();output.Write(bytes);
        var assembly=System.Reflection.Assembly.Load(bytes.ToArray());Type runtimeHost=assembly.GetType("Generated.Host",true)!;
        MethodInfo entry=runtimeHost.GetMethod("Run")!;object? instance=f.Caller.IsStatic?null:Activator.CreateInstance(runtimeHost);
        Exception Failure(int value)
        {
            try{entry.Invoke(instance,[value]);}
            catch(TargetInvocationException ex)when(ex.InnerException!=null){return ex.InnerException;}
            throw new Exception("Expected original exception");
        }
        var events=NativeNullReceiverRuntime.Probe.Events;
        if(mismatchedIdentity)
        {
            NativeNullReceiverRuntime.Probe.Reset();
            Program.Check(Failure(5) is NullReferenceException && events.SequenceEqual(new[]{"before"}),"a changed proof target keeps normal null checking");
            return 1;
        }
        int count=0;
        if(f.Kind=="index")
        {
            foreach(int input in new[]{-9,0,5,int.MaxValue})
            {
                NativeNullReceiverRuntime.Probe.Reset();
                Program.Check(Failure(input) is IndexOutOfRangeException && events.SequenceEqual(new[]{"before"}),
                    "original argumentless index exception occurs through null receiver without later effects");count++;
            }
            var prior=new InvalidOperationException("original before index");
            NativeNullReceiverRuntime.Probe.Reset();NativeNullReceiverRuntime.Probe.BeforeFailure=prior;
            Program.Check(ReferenceEquals(Failure(5),prior)&&events.SequenceEqual(new[]{"before"}),
                "original producer failure still precedes index throw");count++;
            NativeNullReceiverRuntime.Probe.Reset();NativeNullReceiverRuntime.Probe.AfterFailure=new InvalidOperationException("unreachable after index");
            Program.Check(Failure(5) is IndexOutOfRangeException&&events.SequenceEqual(new[]{"before"}),
                "index throw does not execute the later original effect");count++;
            NativeNullReceiverRuntime.Probe.Reset();return count;
        }
        foreach(int input in new[]{-9,0,5,int.MaxValue})
        {
            NativeNullReceiverRuntime.Probe.Reset();object? actual=entry.Invoke(instance,[input]);
            Program.Check(f.Kind=="void"?actual==null:actual is int value && value==unchecked(input+7),"complete chain preserves argument and exact return");
            string[] expected=f.Kind=="void"?["before","after"]:f.Tail?["before","observe:"+input]:["before","observe:"+input,"after"];
            Program.Check(events.SequenceEqual(expected),"each original effect remains in order exactly once");count++;
        }
        var before=new InvalidOperationException("original before");
        NativeNullReceiverRuntime.Probe.Reset();NativeNullReceiverRuntime.Probe.BeforeFailure=before;
        Program.Check(ReferenceEquals(Failure(5),before)&&events.SequenceEqual(new[]{"before"}),"producer exception prevents every later call");count++;
        if(f.Kind!="void")
        {
            var middle=new InvalidOperationException("original callee");
            NativeNullReceiverRuntime.Probe.Reset();NativeNullReceiverRuntime.Probe.ObserveFailure=middle;
            Program.Check(ReferenceEquals(Failure(5),middle)&&events.SequenceEqual(new[]{"before","observe:5"}),"callee exception propagates unchanged without later effects");count++;
        }
        if(!f.Tail)
        {
            var after=new InvalidOperationException("original after");
            NativeNullReceiverRuntime.Probe.Reset();NativeNullReceiverRuntime.Probe.AfterFailure=after;
            Program.Check(ReferenceEquals(Failure(5),after)&&events.SequenceEqual(f.Kind=="void"?new[]{"before","after"}:new[]{"before","observe:5","after"}),
                "later exception occurs after the original retained call");count++;
        }
        NativeNullReceiverRuntime.Probe.Reset();return count;
    }
}

namespace NativeNullReceiverRuntime
{
    public static class Probe
    {
        public static readonly List<string> Events=[];
        public static Exception? BeforeFailure,ObserveFailure,AfterFailure;
        public static void Reset(){Events.Clear();BeforeFailure=null;ObserveFailure=null;AfterFailure=null;}
        public static void Before(){Events.Add("before");if(BeforeFailure!=null)throw BeforeFailure;}
        public static int Observe(int value){Events.Add("observe:"+value);if(ObserveFailure!=null)throw ObserveFailure;return unchecked(value+7);}
        public static void After(){Events.Add("after");if(AfterFailure!=null)throw AfterFailure;}
    }
}
