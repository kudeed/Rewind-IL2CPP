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
using ModelType = Rewind.Model.TypeDef;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static partial class FrameCallTailCases
{
    private static (int Graphs, int Runtime) RunGraphs(Action<bool, string> check)
    {
        int graphs = 0, runtime = 0;
        foreach (var test in new[]
        {
            (Name: "ordinary pair with observed signed token", Proved: true, Effect: false, WrongOwner: false, Unsigned: false, Split: false, DifferentPc: false, Elide: true),
            (Name: "independent split pair cells", Proved: true, Effect: false, WrongOwner: false, Unsigned: false, Split: true, DifferentPc: false, Elide: true),
            (Name: "unproved helper", Proved: false, Effect: false, WrongOwner: false, Unsigned: false, Split: false, DifferentPc: false, Elide: false),
            (Name: "unknown effect after stores", Proved: true, Effect: true, WrongOwner: false, Unsigned: false, Split: false, DifferentPc: false, Elide: false),
            (Name: "competing GC slot owner", Proved: true, Effect: false, WrongOwner: true, Unsigned: false, Split: false, DifferentPc: false, Elide: false),
            (Name: "unsigned token outside source contract", Proved: true, Effect: false, WrongOwner: false, Unsigned: true, Split: false, DifferentPc: false, Elide: false),
            (Name: "stores belong to different native instructions", Proved: true, Effect: false, WrongOwner: false, Unsigned: false, Split: false, DifferentPc: true, Elide: false)
        })
        {
            var fixture = new CallTailGraph(test.Proved, test.Effect, test.WrongOwner, test.Unsigned, test.Split, test.DifferentPc);
            HMethod body = fixture.Build(); string text = HirPrinter.Canonical(body);
            Console.WriteLine("C13_GRAPH " + test.Name + "\n" + text);
            check(text.Contains("WriteBarrier", StringComparison.Ordinal) != test.Elide, test.Name + ": exact marker policy");
            check(fixture.Function.Blocks.SelectMany(b => b.Nodes).Count(n => n.Op == Op.Store) == 2,
                test.Name + ": both original return-word stores retained");
            check(fixture.Function.Blocks.SelectMany(b => b.Nodes).Count(n => n.Op == Op.Call &&
                n.Aux is CallInfo info && info.Target == fixture.Observe.Address) == 1, test.Name + ": original observing call retained");
            if (test.Elide)
            {
                check(text.Contains("Token", StringComparison.Ordinal), test.Name + ": copied token is actually observed");
                runtime += EmitCallTailAndRun(fixture, body, check);
            }
            graphs++;
        }
        return (graphs, runtime);
    }

    private sealed class CallTailGraph
    {
        internal readonly Metadata Data = new();
        internal readonly MethodDef Observe;
        internal readonly Function Function = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        private readonly ProgramAnalysis _program;
        private readonly Dictionary<int, TypeSig> _hints;
        internal CallTailGraph(bool proved, bool effect, bool wrongOwner, bool unsigned, bool split, bool differentPc)
        {
            var sigs = Data.Model.Sigs; TypeSig obj = sigs.Primitive(Il2CppTypeEnum.Object);
            TypeSig i2 = sigs.Primitive(Il2CppTypeEnum.I2), boolean = sigs.Primitive(Il2CppTypeEnum.Boolean);
            ParamDef[] Parameters(params TypeSig[] types) => types.Select((t, i) =>
                new ParamDef { Index = i, Position = i, Name = "arg" + i, Type = t }).ToArray();
            if (unsigned) Data.TokenField.Type = sigs.Primitive(Il2CppTypeEnum.U2);
            Data.Producer.Parameters = Parameters(obj, i2, boolean);
            Data.Caller.Parameters = Parameters(obj, i2, boolean, boolean);
            Observe = new MethodDef { Index = 2, Name = "Observe", DeclaringType = Data.Base.State,
                Address = 0x3000, Flags = MethodDef.Static | 6, ReturnType = obj,
                Parameters = Parameters(obj, i2, i2, boolean) };
            Data.Base.State.Methods = [Data.Producer, Data.Caller, Observe]; Data.Model.Methods = Data.Base.State.Methods;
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
            Node stack = Parameter(31), input = Parameter(0), token = Parameter(1), failProduce = Parameter(2), failObserve = Parameter(3);
            Parameter(4);
            Node Constant(long value) { Node n = Function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
            Node Add(Op op, VT type, ulong pc, params Node[] inputs)
            {
                Node n = Function.NewNode(op, type, block, inputs); n.Addr = pc; block.Nodes.Add(n); return n;
            }
            Node At(int offset, ulong pc) => Add(Op.Add, VT.I64, pc, stack, Constant(offset));
            Node call = Add(Op.Call, VT.None, 0x1000, input, token, failProduce, Constant(0));
            call.Aux = new CallInfo { Target = Data.Producer.Address,
                Slots = Enumerable.Range(0, 4).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            Node low = Add(Op.Proj, VT.I64, 0x1000, call); low.Imm = CallResult.IntReturn;
            Node high = Add(Op.Proj, VT.I64, 0x1000, call); high.Imm = CallResult.IntReturn2;
            int first = split ? -512 : -32, tail = split ? -1024 : -24;
            Node firstStore = Add(Op.Store, VT.None, 0x1008, At(first, 0x1008), low);
            Add(Op.Store, VT.None, differentPc ? 0x100CUL : 0x1008UL, At(tail, 0x1008), high);
            if (effect) Add(Op.Call, VT.None, 0x100C).Aux = new CallInfo { Target = 0x8888 };
            Node mark = Add(Op.Call, VT.None, 0x1010, firstStore.In[0]);
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node copiedReference = Add(Op.Load, VT.I64, 0x1014, At(first, 0x1014));
            Node copiedToken = Add(Op.Load, VT.I16, 0x1018, At(tail, 0x1018));
            Node signedToken = Add(Op.SExt, VT.I32, 0x1018, copiedToken);
            Node observe = Add(Op.Call, VT.None, 0x101C, copiedReference, signedToken, token, failObserve, Constant(0));
            observe.Aux = new CallInfo { Target = Observe.Address,
                Slots = Enumerable.Range(0, 5).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            Node result = Add(Op.Proj, VT.I64, 0x101C, observe); result.Imm = CallResult.IntReturn;
            Add(Op.Return, VT.None, 0x1020, result);
            _hints = new() { [first] = wrongOwner ? sigs.Primitive(Il2CppTypeEnum.I8) : obj };
        }
        internal HMethod Build()
        {
            var builder = new HirBuilder(_program, new LiftedMethod { Method = Data.Caller,
                Abi = _program.Abi.For(Data.Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
                knownFrameTypes: _hints);
            return builder.Build();
        }
    }

    private static int EmitCallTailAndRun(CallTailGraph fixture, HMethod body, Action<bool, string> check)
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        string name = "FrameCallTail_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", flags)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", flags)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", flags)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));
        var host = new TypeDefinition("CallTailFixture", "Host", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        var pair = new TypeDefinition("CallTailFixture", "ReferencePair", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout, module.ImportReference(typeof(ValueType)));
        module.Types.Add(host); module.Types.Add(pair); types.Add(fixture.Data.Base.State, host); types.Add(fixture.Data.Pair, pair);
        var source = new FieldDefinition("Source", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Object);
        var token = new FieldDefinition("Token", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int16);
        pair.Fields.Add(source); pair.Fields.Add(token); fields.Add(fixture.Data.SourceField, source); fields.Add(fixture.Data.TokenField, token);
        FieldDefinition Static(string fieldName, TypeReference type)
        {
            var field = new FieldDefinition(fieldName, Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, type);
            host.Fields.Add(field); return field;
        }
        var calls = Static("Calls", module.TypeSystem.Int32); var observations = Static("Observations", module.TypeSystem.Int32);
        var seen = Static("Seen", module.TypeSystem.Object); var copied = Static("Copied", module.TypeSystem.Int16);
        var original = Static("Original", module.TypeSystem.Int16);
        MethodDefinition Method(string methodName, TypeReference result, params TypeReference[] arguments)
        {
            var method = new MethodDefinition(methodName, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, result);
            foreach (TypeReference argument in arguments) method.Parameters.Add(new ParameterDefinition(argument));
            host.Methods.Add(method); return method;
        }
        var produce = Method("Produce", pair, module.TypeSystem.Object, module.TypeSystem.Int16, module.TypeSystem.Boolean);
        methods.Add(fixture.Data.Producer, produce);
        var value = new VariableDefinition(pair); produce.Body.Variables.Add(value); produce.Body.InitLocals = true;
        var il = produce.Body.GetILProcessor(); Instruction produced = Instruction.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
        il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Brfalse, produced);
        il.Emit(OpCodes.Ldstr, "producer"); il.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor([typeof(string)])!)); il.Emit(OpCodes.Throw);
        il.Append(produced); il.Emit(OpCodes.Ldloca, value); il.Emit(OpCodes.Initobj, pair);
        il.Emit(OpCodes.Ldloca, value); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Stfld, source);
        il.Emit(OpCodes.Ldloca, value); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Stfld, token);
        il.Emit(OpCodes.Ldloc, value); il.Emit(OpCodes.Ret);
        var observe = Method("Observe", module.TypeSystem.Object, module.TypeSystem.Object, module.TypeSystem.Int16, module.TypeSystem.Int16, module.TypeSystem.Boolean);
        methods.Add(fixture.Observe, observe); il = observe.Body.GetILProcessor(); Instruction observed = Instruction.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldsfld, observations); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, observations);
        il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Stsfld, seen); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Stsfld, copied);
        il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Stsfld, original);
        il.Emit(OpCodes.Ldarg_3); il.Emit(OpCodes.Brfalse, observed);
        il.Emit(OpCodes.Ldstr, "observer"); il.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor([typeof(string)])!)); il.Emit(OpCodes.Throw);
        il.Append(observed); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ret);
        var run = Method("CopyCallTail", module.TypeSystem.Object, module.TypeSystem.Object, module.TypeSystem.Int16, module.TypeSystem.Boolean, module.TypeSystem.Boolean);
        methods.Add(fixture.Data.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Data.Caller, body);
        check(error == null, "whole call-tail body emits: " + error);
        check(run.Body.Instructions.Count(i => i.Operand is MethodReference method && method.Name == "Produce") == 1,
            "original aggregate producer emitted once");
        check(!run.Body.Instructions.Any(i => i.Operand is MethodReference method && method.DeclaringType.Name == "__Rewind"),
            "generated caller has no marker substitute");
        using var stream = new MemoryStream(); assembly.Write(stream);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type generated = loaded.GetType("CallTailFixture.Host", true)!;
        var cases = new (object? Value, short Token, bool Producer, bool Observer)[]
        {
            (new object(), -7, false, false), (null, short.MinValue, false, false),
            (new object(), short.MaxValue, false, false), (new object(), 0, false, false),
            (null, -1, false, false), (new object(), 123, true, false), (new object(), -123, false, true)
        };
        foreach (var test in cases)
        {
            generated.GetField("Calls")!.SetValue(null, 0); generated.GetField("Observations")!.SetValue(null, 0);
            generated.GetField("Seen")!.SetValue(null, null); generated.GetField("Copied")!.SetValue(null, (short)0);
            generated.GetField("Original")!.SetValue(null, (short)0);
            object? returned = null; string? thrown = null;
            try { returned = generated.GetMethod("CopyCallTail")!.Invoke(null, [test.Value, test.Token, test.Producer, test.Observer]); }
            catch (TargetInvocationException e) when (e.InnerException is InvalidOperationException cause) { thrown = cause.Message; }
            check(thrown == (test.Producer ? "producer" : test.Observer ? "observer" : null), "CLR original exception position retained");
            check((int)generated.GetField("Calls")!.GetValue(null)! == 1, "CLR producer evaluates exactly once");
            check((int)generated.GetField("Observations")!.GetValue(null)! == (test.Producer ? 0 : 1), "CLR observation order preserved");
            if (!test.Producer)
            {
                check(ReferenceEquals(generated.GetField("Seen")!.GetValue(null), test.Value), "CLR copied GC identity retained");
                check((short)generated.GetField("Copied")!.GetValue(null)! == test.Token &&
                    (short)generated.GetField("Original")!.GetValue(null)! == test.Token, "CLR copied and original signed token retained");
            }
            if (!test.Producer && !test.Observer) check(ReferenceEquals(returned, test.Value), "CLR return identity retained");
        }
        return cases.Length;
    }
}
