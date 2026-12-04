using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;

internal static class IncomingReferenceStaticStoreRuntime
{
    internal static int Verify(IncomingReferenceStaticStoreGraph graph, HMethod body, Action<bool, string> check)
    {
        var f = graph.F.F; string name = "IncomingStatic_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(IncomingReferenceStoreFixtures.Recorder).Assembly.Location);
        ModuleDefinition module = generated.MainModule; var emitter = new AssemblyEmitter(f.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Program.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        var parameters = (Dictionary<Rewind.Model.GenericParam, GenericParameter>)typeof(AssemblyEmitter).GetField("_genericParams", Program.Private)!.GetValue(emitter)!;
        foreach (ModelType type in f.Data.Model.Types.Where(t => t.Namespace == "System" && t.GenericParameters.Length == 0))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));

        var owner = new TypeDefinition("IncomingStatic", "Cache`1", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        module.Types.Add(owner); types.Add(f.Data.Owner, owner);
        var generic = new GenericParameter("T", owner); owner.GenericParameters.Add(generic); parameters.Add(f.Data.Generic, generic);
        var self = new GenericInstanceType(owner); self.GenericArguments.Add(generic);
        generic.Constraints.Add(new GenericParameterConstraint(self));
        foreach (FieldDef field in f.Data.Owner.Fields)
        {
            TypeReference type = field.Type is GenericParamSig ? generic : field.Type is PrimitiveSig { Element: Il2CppTypeEnum.String }
                ? module.TypeSystem.String : module.TypeSystem.Object;
            var mapped = new FieldDefinition(field.Name, (Mono.Cecil.FieldAttributes)field.Attrs, type);
            owner.Fields.Add(mapped); fields.Add(field, mapped);
        }
        MethodDefinition Constructor(TypeDefinition type, MethodReference parent)
        {
            var ctor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.SpecialName |
                Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
            type.Methods.Add(ctor); ILProcessor il = ctor.Body.GetILProcessor();
            il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, parent); il.Emit(OpCodes.Ret); return ctor;
        }
        MethodDefinition ownerCtor = Constructor(owner, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
        TypeDefinition Derived(string typeName)
        {
            var type = new TypeDefinition("IncomingStatic", typeName, Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
            module.Types.Add(type); var closed = new GenericInstanceType(owner); closed.GenericArguments.Add(type); type.BaseType = closed;
            Constructor(type, new MethodReference(ownerCtor.Name, module.TypeSystem.Void, closed) { HasThis = true }); return type;
        }
        Derived("First"); Derived("Second");
        var put = new MethodDefinition("Set", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
        put.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, generic)); owner.Methods.Add(put);
        methods.Add(f.Caller, put);

        TypeDefinition monitor = core.MainModule.GetType("System.Threading.Monitor"); types.Add(graph.Monitor, monitor);
        methods.Add(graph.Enter, monitor.Methods.Single(m => m.Name == "Enter" && m.Parameters.Count == 2 &&
            m.Parameters[0].ParameterType.FullName == "System.Object" && m.Parameters[1].ParameterType.FullName == "System.Boolean&"));
        methods.Add(graph.Exit, monitor.Methods.Single(m => m.Name == "Exit" && m.Parameters.Count == 1 &&
            m.Parameters[0].ParameterType.FullName == "System.Object"));
        TypeDefinition recorder = fixtures.MainModule.GetType("IncomingReferenceStoreFixtures.Recorder"); types.Add(graph.Observer, recorder);
        methods.Add(graph.Stage, recorder.Methods.Single(m => m.Name == "Stage"));
        methods.Add(graph.Caught, recorder.Methods.Single(m => m.Name == "Caught"));
        string? error = new BodyEmitter(emitter, f.Data.Model).Emit(f.Caller, body);
        check(error == null, "the entire actual HirBuilder lock graph emits: " + error);
        Instruction[] instructions = put.Body.Instructions.ToArray();
        Instruction enterCall = instructions.Single(i => i.Operand is MethodReference m && m.DeclaringType.FullName == "System.Threading.Monitor" && m.Name == "Enter");
        Instruction exitCall = instructions.Single(i => i.Operand is MethodReference m && m.DeclaringType.FullName == "System.Threading.Monitor" && m.Name == "Exit");
        Instruction write = instructions.Single(i => i.OpCode.Code == Code.Stsfld && i.Operand is FieldReference field && field.Name == f.Target.Field.Name);
        ExceptionHandler clause = put.Body.ExceptionHandlers.Single();
        int begin = Array.IndexOf(instructions, clause.TryStart), end = Array.IndexOf(instructions, clause.TryEnd);
        check(clause.HandlerType == ExceptionHandlerType.Catch && clause.CatchType.FullName == "System.Exception" &&
            begin <= Array.IndexOf(instructions, enterCall) && Array.IndexOf(instructions, enterCall) < Array.IndexOf(instructions, write) &&
            Array.IndexOf(instructions, write) < end && Array.IndexOf(instructions, exitCall) >= end &&
            !instructions.Any(i => i.Operand is MethodReference method && method.DeclaringType.Name == "__Rewind"),
            "real emitted IL retains Monitor.Enter -> stsfld inside catch protection and Monitor.Exit in the original joined cleanup, with no marker");
        check(generic.Attributes == Mono.Cecil.GenericParameterAttributes.NonVariant && generic.Constraints.Count == 1 &&
            generic.Constraints[0].ConstraintType.FullName == self.FullName,
            "the runtime oracle preserves the actual self-class constraint, without widening it to class or substituting object");

        using var stream = new MemoryStream(); generated.Write(stream);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type first = loaded.GetType("IncomingStatic.First", true)!, second = loaded.GetType("IncomingStatic.Second", true)!;
        Type firstOwner = first.BaseType!, secondOwner = second.BaseType!;
        const BindingFlags access = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
        FieldInfo target1 = firstOwner.GetField(f.Target.Field.Name, access)!, target2 = secondOwner.GetField(f.Target.Field.Name, access)!;
        FieldInfo lock1 = firstOwner.GetField(graph.F.Lock.Name, access)!, lock2 = secondOwner.GetField(graph.F.Lock.Name, access)!;
        MethodInfo set1 = firstOwner.GetMethod("Set")!, set2 = secondOwner.GetMethod("Set")!;
        object firstValue = Activator.CreateInstance(first)!, secondValue = Activator.CreateInstance(second)!;
        void Reset(FieldInfo target, FieldInfo syncField, object? sync, object? before, object? value, int failure = -1)
        {
            target.SetValue(null, before); syncField.SetValue(null, sync);
            IncomingReferenceStoreFixtures.Recorder.Reset(target, sync, value, failure);
        }
        void EventSequence(params string[] expected) => check(IncomingReferenceStoreFixtures.Recorder.Events.SequenceEqual(expected),
            "observable call/assignment/cleanup order: " + string.Join(",", expected));
        object sync1 = new(), sync2 = new();
        Reset(target1, lock1, sync1, null, firstValue); set1.Invoke(null, [firstValue]);
        check(ReferenceEquals(target1.GetValue(null), firstValue) && target2.GetValue(null) == null && !System.Threading.Monitor.IsEntered(sync1),
            "first closed self-constrained static slot is assigned and its actual monitor is released");
        EventSequence("before", "inside", "stored", "released");
        Reset(target2, lock2, sync2, null, secondValue); set2.Invoke(null, [secondValue]);
        check(ReferenceEquals(target1.GetValue(null), firstValue) && ReferenceEquals(target2.GetValue(null), secondValue) &&
            !System.Threading.Monitor.IsEntered(sync2), "two legitimate derived instantiations keep distinct generic static storage");
        EventSequence("before", "inside", "stored", "released");
        Reset(target1, lock1, sync1, firstValue, null); set1.Invoke(null, [null]);
        check(target1.GetValue(null) == null && ReferenceEquals(target2.GetValue(null), secondValue) && !System.Threading.Monitor.IsEntered(sync1),
            "a null reference update preserves the other instantiation and cleanup");
        EventSequence("before", "inside", "stored", "released");

        void Failure(int at, object? sync, bool assigned, bool caught, Type expectedType, params string[] events)
        {
            object before = Activator.CreateInstance(first)!;
            Reset(target1, lock1, sync, before, firstValue, at);
            Exception? observed = null;
            try { set1.Invoke(null, [firstValue]); }
            catch (TargetInvocationException ex) when (ex.InnerException != null) { observed = ex.InnerException; }
            check(observed != null && expectedType.IsInstanceOfType(observed) &&
                (at < 0 || ReferenceEquals(observed, IncomingReferenceStoreFixtures.Recorder.Failure)) &&
                (caught ? ReferenceEquals(observed, IncomingReferenceStoreFixtures.Recorder.CaughtError) :
                    IncomingReferenceStoreFixtures.Recorder.CaughtError == null) &&
                ReferenceEquals(target1.GetValue(null), assigned ? firstValue : before) &&
                (sync == null || !System.Threading.Monitor.IsEntered(sync)),
                "the whole emitted body preserves assignment visibility, catch reachability, exception identity and monitor cleanup at " + at);
            EventSequence(events);
        }
        Failure(0, sync1, false, false, typeof(InvalidOperationException), "before");
        Failure(-1, null, false, true, typeof(ArgumentNullException), "before", "catch");
        Failure(1, sync1, false, true, typeof(InvalidOperationException), "before", "inside", "catch", "released");
        Failure(2, sync1, true, true, typeof(InvalidOperationException), "before", "inside", "stored", "catch", "released");
        return 7;
    }
}

namespace IncomingReferenceStoreFixtures
{
    public static class Recorder
    {
        public static readonly List<string> Events = [];
        public static Exception? CaughtError;
        public static Exception Failure = null!;
        private static FieldInfo _target = null!;
        private static object? _sync, _value;
        private static int _failure;
        internal static void Reset(FieldInfo target, object? sync, object? value, int failure)
        {
            Events.Clear(); CaughtError = null; Failure = new InvalidOperationException("original identity");
            (_target, _sync, _value, _failure) = (target, sync, value, failure);
        }
        public static void Stage(int stage)
        {
            Events.Add(new[] { "before", "inside", "stored", "released" }[stage]);
            if (stage is 1 or 2 && (_sync == null || !System.Threading.Monitor.IsEntered(_sync)))
                throw new ApplicationException("original monitor is not held");
            if (stage == 2 && !ReferenceEquals(_target.GetValue(null), _value))
                throw new ApplicationException("original assignment did not happen at its position");
            if (stage == 3 && _sync != null && System.Threading.Monitor.IsEntered(_sync))
                throw new ApplicationException("original monitor was not released");
            if (_failure == stage) throw Failure;
        }
        public static void Caught(Exception error) { Events.Add("catch"); CaughtError = error; }
    }
}
