using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using ModelType = Rewind.Model.TypeDef;

internal static partial class FrameReferenceCopyCases
{
    private static (int Graphs, int Runtime) RunGraphs(Action<bool, string> check)
    {
        int graphs = 0, runtime = 0;
        foreach (var test in new[]
        {
            (Name: "complete original frame copy", Proved: true, Effect: false, WrongOwner: false, Unsigned: false, Split: false, Elide: true),
            (Name: "independent split destination cells", Proved: true, Effect: false, WrongOwner: false, Unsigned: false, Split: true, Elide: true),
            (Name: "helper without mark-only proof", Proved: false, Effect: false, WrongOwner: false, Unsigned: false, Split: false, Elide: false),
            (Name: "unknown call after copy", Proved: true, Effect: true, WrongOwner: false, Unsigned: false, Split: false, Elide: false),
            (Name: "competing numeric second owner", Proved: true, Effect: false, WrongOwner: true, Unsigned: false, Split: false, Elide: false),
            (Name: "unsigned source tail", Proved: true, Effect: false, WrongOwner: false, Unsigned: true, Split: false, Elide: false)
        })
        {
            var fixture = new CopyGraph(test.Proved, test.Effect, test.WrongOwner, test.Unsigned, test.Split);
            HMethod body = fixture.Build();
            string text = HirPrinter.Canonical(body);
            Console.WriteLine("C12_GRAPH " + test.Name + "\n" + text);
            check(text.Contains("WriteBarrier", StringComparison.Ordinal) != test.Elide, test.Name + ": exact marker policy");
            check(fixture.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Store)
                .Count() == 6, test.Name + ": original source and destination stores retained in IR");
            check(fixture.Function.Blocks.SelectMany(b => b.Nodes).Count(n => n.Op == Op.Call &&
                n.Aux is CallInfo c && c.Target == fixture.Observe.Address) == 1, test.Name + ": original observing call retained");
            if (test.Elide) runtime += EmitCopyAndRun(fixture, body, check);
            graphs++;
        }
        return (graphs, runtime);
    }

    private sealed class CopyGraph
    {
        internal readonly ClosedAggregateCopyMetadata Data = new(true);
        internal readonly MethodDef Caller, Observe;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        private readonly ProgramAnalysis _program;
        private readonly Dictionary<int, TypeSig> _hints;
        internal CopyGraph(bool proved, bool effect, bool wrongOwner, bool unsigned, bool split)
        {
            var sigs = Data.Model.Sigs;
            TypeSig obj = sigs.Primitive(Il2CppTypeEnum.Object), i2 = sigs.Primitive(Il2CppTypeEnum.I2);
            if (unsigned) Data.Task.Fields[2].Type = sigs.Primitive(Il2CppTypeEnum.U2);
            Caller = new MethodDef { Index = 0, Name = "CopyAndObserve", DeclaringType = Data.State,
                Address = 0x1000, Flags = MethodDef.Static | 6, ReturnType = obj,
                Parameters = [new ParamDef { Index = 0, Position = 0, Name = "value", Type = sigs.ByRef(Data.TaskType) }] };
            Observe = new MethodDef { Index = 1, Name = "Observe", DeclaringType = Data.State,
                Address = 0x2000, Flags = MethodDef.Static | 6, ReturnType = obj,
                Parameters = new[] { obj, obj, obj, i2, i2 }.Select((t, i) =>
                    new ParamDef { Index = i, Position = i, Name = "arg" + i, Type = t }).ToArray() };
            Data.State.Methods = [Caller, Observe]; Data.Model.Methods = [Caller, Observe];
            Data.Model.MethodsByAddress.Add(Observe.Address, [Observe]);
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            _program = new(Data.Model, helpers);
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1100 }; Function.Blocks.Add(block);
            Node Parameter(int register)
            {
                Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n;
            }
            Node stack = Parameter(31), input = Parameter(0); Parameter(1);
            Node Constant(long value) { Node n = Function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
            Node Add(Op op, VT type, ulong pc, params Node[] inputs)
            {
                Node n = Function.NewNode(op, type, block, inputs); n.Addr = pc; block.Nodes.Add(n); return n;
            }
            Node Address(Node root, int offset, ulong pc) => offset == 0 ? root : Add(Op.Add, VT.I64, pc, root, Constant(offset));
            Node[] incoming = Enumerable.Range(0, 3).Select(i => Add(Op.Load, VT.I64,
                i == 2 ? 0x1004UL : 0x1000UL, Address(input, i * 8, 0x1000))).ToArray();
            for (int i = 0; i < 3; i++)
                Add(Op.Store, VT.None, i == 2 ? 0x100CUL : 0x1008UL, Address(stack, -64 + i * 8, 0x1008), incoming[i]);
            Node[] source = Enumerable.Range(0, 3).Select(i => Add(Op.Load, VT.I64,
                i == 2 ? 0x1024UL : 0x1020UL, Address(stack, -64 + i * 8, 0x1020))).ToArray();
            int[] offsets = split ? [-512, -768, -1024] : [-112, -104, -96];
            var destinations = new Node[3];
            for (int i = 0; i < 3; i++)
                destinations[i] = Add(Op.Store, VT.None, i == 2 ? 0x102CUL : 0x1028UL,
                    Address(stack, offsets[i], 0x1028), source[i]);
            if (effect)
            {
                Node unknown = Add(Op.Call, VT.None, 0x1030);
                unknown.Aux = new CallInfo { Target = 0x8888 };
            }
            Node mark = Add(Op.Call, VT.None, 0x1034, destinations[0].In[0]);
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node a = Add(Op.Load, VT.I64, 0x1038, Address(stack, offsets[0], 0x1038));
            Node b = Add(Op.Load, VT.I64, 0x1038, Address(stack, offsets[1], 0x1038));
            Node token = Add(Op.Load, VT.I16, 0x103C, Address(stack, offsets[2], 0x103C));
            Node tokenArg = Add(Op.SExt, VT.I32, 0x1040, token);
            Node originalToken = Add(Op.Trunc, VT.I16, 0x1040, source[2]);
            Node originalTokenArg = Add(Op.SExt, VT.I32, 0x1040, originalToken);
            Node observe = Add(Op.Call, VT.None, 0x1044, a, b, source[1], tokenArg, originalTokenArg, Constant(0));
            observe.Aux = new CallInfo { Target = Observe.Address,
                Slots = Enumerable.Range(0, 6).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            Node result = Add(Op.Proj, VT.I64, 0x1044, observe); result.Imm = CallResult.IntReturn;
            Add(Op.Return, VT.None, 0x1048, result);
            _hints = new() { [-64] = Data.TaskType, [offsets[0]] = obj,
                [offsets[1]] = wrongOwner ? sigs.Primitive(Il2CppTypeEnum.I8) : obj };
        }
        internal HMethod Build()
        {
            var builder = new HirBuilder(_program, new LiftedMethod { Method = Caller,
                Abi = _program.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
                knownFrameTypes: _hints);
            return builder.Build();
        }
    }

    private static int EmitCopyAndRun(CopyGraph fixture, HMethod body, Action<bool, string> check)
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        string name = "FrameReferenceCopy_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", flags)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", flags)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", flags)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in fixture.Data.Model.Types.Where(t => t.Assembly.Name == "mscorlib"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));
        var host = new TypeDefinition("FrameCopyFixture", "Host", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        var task = new TypeDefinition("FrameCopyFixture", "Task\u00601", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout, module.ImportReference(typeof(ValueType)));
        var t = new GenericParameter("T", task); task.GenericParameters.Add(t);
        module.Types.Add(host); module.Types.Add(task); types.Add(fixture.Data.State, host); types.Add(fixture.Data.Task, task);
        var source = new FieldDefinition("Source", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Object);
        var result = new FieldDefinition("Result", Mono.Cecil.FieldAttributes.Public, t);
        var token = new FieldDefinition("Token", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int16);
        task.Fields.Add(source); task.Fields.Add(result); task.Fields.Add(token);
        fields.Add(fixture.Data.Task.Fields[0], source); fields.Add(fixture.Data.Task.Fields[1], result); fields.Add(fixture.Data.Task.Fields[2], token);
        var actualTask = new GenericInstanceType(task); actualTask.GenericArguments.Add(module.TypeSystem.Object);
        var observed = new[] {
            new FieldDefinition("Source", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Object),
            new FieldDefinition("Result", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Object),
            new FieldDefinition("OriginalResult", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Object),
            new FieldDefinition("Token", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int16),
            new FieldDefinition("OriginalToken", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int16) };
        foreach (FieldDefinition field in observed) host.Fields.Add(field);
        var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
        var fail = new FieldDefinition("Fail", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Boolean);
        host.Fields.Add(calls); host.Fields.Add(fail);
        var observe = new MethodDefinition("Observe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Object);
        foreach (FieldDefinition field in observed) observe.Parameters.Add(new ParameterDefinition(field.FieldType));
        host.Methods.Add(observe); methods.Add(fixture.Observe, observe);
        var il = observe.Body.GetILProcessor();
        il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
        for (int i = 0; i < observed.Length; i++) { il.Emit(OpCodes.Ldarg, observe.Parameters[i]); il.Emit(OpCodes.Stsfld, observed[i]); }
        Instruction success = Instruction.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldsfld, fail); il.Emit(OpCodes.Brfalse, success);
        il.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!)); il.Emit(OpCodes.Throw);
        il.Append(success); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ret);
        var run = new MethodDefinition("CopyAndObserve", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Object);
        run.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, new ByReferenceType(actualTask)));
        host.Methods.Add(run); methods.Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Caller, body);
        check(error == null, "complete original frame-copy body emits: " + error);
        check(run.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "Observe") == 1,
            "original observation emitted once");
        check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "generated body has no barrier substitute");
        using var stream = new MemoryStream(); assembly.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type hostType = loaded.GetType("FrameCopyFixture.Host", true)!;
        Type taskType = loaded.GetType("FrameCopyFixture.Task\u00601", true)!.MakeGenericType(typeof(object));
        MethodInfo method = hostType.GetMethod("CopyAndObserve")!;
        object left = new(), right = new();
        var cases = new[] {
            (Source: (object?)left, Result: (object?)right, Token: (short)-7, Fail: false),
            (Source: (object?)null, Result: (object?)right, Token: short.MinValue, Fail: false),
            (Source: (object?)left, Result: (object?)null, Token: short.MaxValue, Fail: false),
            (Source: (object?)null, Result: (object?)null, Token: (short)0, Fail: false),
            (Source: (object?)left, Result: (object?)left, Token: (short)-1, Fail: false),
            (Source: (object?)left, Result: (object?)right, Token: (short)123, Fail: true) };
        foreach (var item in cases)
        {
            object value = Activator.CreateInstance(taskType)!;
            taskType.GetField("Source")!.SetValue(value, item.Source);
            taskType.GetField("Result")!.SetValue(value, item.Result);
            taskType.GetField("Token")!.SetValue(value, item.Token);
            hostType.GetField("Calls")!.SetValue(null, 0); hostType.GetField("Fail")!.SetValue(null, item.Fail);
            object?[] arguments = [value]; object? returned = null; bool threw = false;
            try { returned = method.Invoke(null, arguments); }
            catch (TargetInvocationException exception) when (exception.InnerException is InvalidOperationException) { threw = true; }
            check(threw == item.Fail, "original observation exception is retained");
            check(item.Fail || ReferenceEquals(returned, item.Result), "copied reference identity is retained");
            check((int)hostType.GetField("Calls")!.GetValue(null)! == 1, "original observation evaluates once");
            check(ReferenceEquals(hostType.GetField("Source")!.GetValue(null), item.Source) &&
                ReferenceEquals(hostType.GetField("Result")!.GetValue(null), item.Result) &&
                ReferenceEquals(hostType.GetField("OriginalResult")!.GetValue(null), item.Result), "both GC lanes preserve original identities");
            check((short)hostType.GetField("Token")!.GetValue(null)! == item.Token &&
                (short)hostType.GetField("OriginalToken")!.GetValue(null)! == item.Token, "nonzero and signed token survives both reads");
            object after = arguments[0]!;
            check(ReferenceEquals(taskType.GetField("Source")!.GetValue(after), item.Source) &&
                ReferenceEquals(taskType.GetField("Result")!.GetValue(after), item.Result) &&
                (short)taskType.GetField("Token")!.GetValue(after)! == item.Token, "original byref source is unchanged");
        }
        return cases.Length;
    }
}
