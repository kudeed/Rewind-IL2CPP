using System.Reflection;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ArrayInteriorAddressCases
{
    private static int _checks, _runtime;
    private static void Check(bool value, string message)
    {
        if (!value) throw new Exception(message);
        _checks++;
    }

    internal static void Run(bool sharedProducerOnly = false)
    {
        using JsonDocument data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        var image = new FixtureImage(data.RootElement);
        Helpers helpers = Program.Identify(image);
        helpers.Add(0x5000, new HelperInfo(HelperKind.ArrayGetAddressAt, 2, false, true, "existing checked array accessor fixture"));

        string[] modes = sharedProducerOnly ? ["UnguardedSharedAddress", "ConstantSharedAddress"] :
            ["RawNativeOffset", "GuardedElement", "WrongOffset", "WrongArray", "WrongIndex", "WrongScale",
             "AddressBeforeGuard", "ArgumentArray", "MemoryOnly", "KnownAddressHelper"];
        foreach (string mode in modes)
        {
            InteriorAddressProbe probe = FnFixture.InteriorAddress(image, helpers, mode);
            var lifted = new LiftedMethod { Method = probe.Fixture.Caller,
                Abi = probe.Fixture.Analysis.Abi.For(probe.Fixture.Caller, [], []),
                Function = probe.Fixture.Function, Normalization = new NormalizeResult() };
            var builder = new HirBuilder(probe.Fixture.Analysis, lifted);
            HMethod body = builder.Build();
            HExpr[] expressions = Walk(body).ToArray();
            Check(expressions.OfType<HNewArray>().Any(), mode + ": actual range-backed newarr remains");
            Check((bool)typeof(HirBuilder).GetField("_rangeLengthArrayAccepted", Program.Private)!.GetValue(builder)! == (mode != "ConstantSharedAddress"),
                mode + ": actual production allocation, rather than a test flag, enables the address obligation");
            bool acceptedAddress = mode is "GuardedElement" or "KnownAddressHelper";
            bool rejectedAddress = mode is not ("GuardedElement" or "KnownAddressHelper" or "MemoryOnly" or "UnguardedSharedAddress" or "ConstantSharedAddress");
            Check(expressions.OfType<HAddressOf>().Any(a => a.Target is HElement) == acceptedAddress,
                mode + ": checked managed element-address is only retained with the complete existing contract");
            if (rejectedAddress)
                Check(expressions.OfType<HOpaque>().Any(o => o.Problem?.Contains("array element address lacks a prior exact bounds guard", StringComparison.Ordinal) == true),
                    mode + ": refusal preserves the raw-address marker instead of deleting the value");
            if (mode is "MemoryOnly" or "UnguardedSharedAddress" or "ConstantSharedAddress")
            {
                Check(!expressions.OfType<HOpaque>().Any(), "pure native load/store addresses do not gain a raw marker");
                Check(expressions.OfType<HElement>().Count() >= 2, "actual typed element store and read are retained");
            }

            // ResolvePlace can also synthesize an address under a conditional dereference. Such a
            // location cannot bypass the direct-element proof merely because HElement is nested.
            if (mode == "GuardedElement")
            {
                HElement element = expressions.OfType<HElement>().First();
                var byRef = probe.Fixture.Model.Sigs.ByRef(element.Type!);
                var nested = new HDeref(new HSelect(new HConst(true, probe.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)),
                    new HAddressOf(element) { Type = byRef }, new HAddressOf(element) { Type = byRef }) { Type = byRef })
                    { Type = element.Type };
                object parts = typeof(HirBuilder).GetMethod("Decompose", Program.Private)!.Invoke(builder, [probe.Address!])!;
                Check(!(bool)typeof(HirBuilder).GetMethod("RangeLengthArrayAddressIsSafe", Program.Private)!
                    .Invoke(builder, [probe.Address!, parts, nested])!, "conditional nested array address is conservatively refused");
            }

            using var runtime = new AddressRuntime(probe.Fixture, body, mode, acceptedAddress);
            switch (mode)
            {
                case "RawNativeOffset":
                    for (long length = 3; length <= 9; length++) runtime.ExpectMarker(length, 0);
                    break;
                case "GuardedElement":
                    runtime.ExpectMarker(3, 0);
                    runtime.ExpectMarker(3, 2);
                    runtime.ExpectReturn(3, 3, 0L);
                    runtime.ExpectReturn(3, -1, 0L);
                    runtime.ExpectReturn(0, 0, 0L);
                    break;
                case "ArgumentArray":
                    runtime.ExpectMarker(3, 0, new float[3]);
                    runtime.ExpectMarker(3, 0, null);
                    break;
                case "MemoryOnly":
                case "UnguardedSharedAddress":
                case "ConstantSharedAddress":
                    runtime.ExpectReturn(3, 0, 1.25f);
                    runtime.ExpectReturn(3, 2, 1.25f);
                    break;
                case "KnownAddressHelper":
                    runtime.ExpectMarker(3, 0);
                    runtime.ExpectMarker(3, 2);
                    break;
                default:
                    runtime.ExpectMarker(3, 0);
                    break;
            }
        }
        Console.WriteLine($"ARRAY_INTERIOR_ADDRESS_SMOKE_PASS scope={(sharedProducerOnly ? "b15-shared-array-producer" : "b14-array-address")} checks={_checks} runtime_cases={_runtime}");
    }

    private static IEnumerable<HExpr> Walk(HMethod method) =>
        method.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
        {
            HAssign a => Walk(a.Target).Concat(Walk(a.Value)),
            HEval e => Walk(e.Expression), HReturn { Value: { } e } => Walk(e),
            HBranch b => Walk(b.Condition), HThrow { Exception: { } e } => Walk(e), _ => []
        });

    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HAddressOf a => [a.Target], HDeref d => [d.Pointer],
            HElement e => [e.Array, e.Index], HArrayLength a => [a.Array],
            HField { Object: { } o } => [o], HSelect s => [s.Condition, s.WhenTrue, s.WhenFalse],
            HUnary u => [u.Operand], HConv c => [c.Operand], HBinary b => [b.Left, b.Right],
            HCompare c => [c.Left, c.Right], HNewArray a => [a.Length], HOpaque o => o.Operands,
            HTypeExpr { Operand: { } o } => [o], HCall c => c.This is { } receiver ? new[] { receiver }.Concat(c.Arguments) : c.Arguments,
            _ => []
        };
        foreach (HExpr child in children)
            foreach (HExpr nested in Walk(child)) yield return nested;
    }

    private sealed class AddressRuntime : IDisposable
    {
        private readonly AssemblyDefinition _assembly, _core;
        private readonly MethodInfo _method;
        private readonly string _mode;

        internal AddressRuntime(FnFixture fixture, HMethod body, string mode, bool checkedAddress)
        {
            _mode = mode;
            string name = "ArrayInterior_" + mode + "_" + Guid.NewGuid().ToString("N");
            _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
            ModuleDefinition module = _assembly.MainModule;
            var host = new TypeDefinition("Fixture", "Host",
                Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed,
                module.TypeSystem.Object);
            module.Types.Add(host);
            var target = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
                mode is "MemoryOnly" or "UnguardedSharedAddress" or "ConstantSharedAddress" ? module.TypeSystem.Single : module.TypeSystem.Int64);
            target.Parameters.Add(new ParameterDefinition("length", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
            target.Parameters.Add(new ParameterDefinition("index", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
            if (mode == "ArgumentArray")
                target.Parameters.Add(new ParameterDefinition("array", Mono.Cecil.ParameterAttributes.None, new ArrayType(module.TypeSystem.Single)));
            host.Methods.Add(target);

            var emitter = new AssemblyEmitter(fixture.Model);
            var types = Field<Dictionary<TypeDef, TypeDefinition>>(emitter, "_types");
            var methods = Field<Dictionary<MethodDef, MethodDefinition>>(emitter, "_methods");
            methods.Add(fixture.Caller, target);
            types.Add(fixture.Caller.DeclaringType, host);
            _core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
            var coreModel = new AssemblyModel { Name = "mscorlib" };
            var objectType = new TypeDef { Index = 0, Namespace = "System", Name = "Object", Assembly = coreModel, Flags = 1 };
            objectType.Sig = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.Object, objectType);
            var exception = new TypeDef { Index = 2, Namespace = "System", Name = "NotSupportedException",
                Assembly = coreModel, Flags = 1, BaseType = objectType.Sig };
            exception.Sig = fixture.Model.Sigs.TypeDef(exception);
            var ctor = new MethodDef { Index = 2, Name = ".ctor", DeclaringType = exception,
                Flags = 6, Slot = MethodDef.InvalidSlot, ReturnType = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Position = 0, Name = "message", Type = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.String) }] };
            exception.Methods = [ctor];
            fixture.Model.Types = [objectType, fixture.Caller.DeclaringType, exception];
            Dictionary<string, TypeDef> names = Field<Dictionary<string, TypeDef>>(fixture.Model, "_typesByName");
            foreach (TypeDef type in fixture.Model.Types) names[type.ReflectionName] = type;
            types.Add(objectType, _core.MainModule.GetType("System.Object"));
            TypeDefinition realException = _core.MainModule.GetType("System.NotSupportedException");
            types.Add(exception, realException);
            methods.Add(ctor, realException.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 &&
                m.Parameters[0].ParameterType.MetadataType == Mono.Cecil.MetadataType.String));
            Check(fixture.Model.Types.Select(t => t.Index).Distinct().Count() == fixture.Model.Types.Length &&
                ReferenceEquals(fixture.Model.FindType("System.NotSupportedException"), exception),
                mode + ": unique fixture identities and real marker class-library mapping");
            string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
            Check(error == null, mode + ": production emitter accepts complete fixture: " + error);
            Check(target.Body.Instructions.Count(i => i.OpCode.Code == Code.Newarr) == (mode == "WrongArray" ? 2 : 1),
                mode + ": each native allocation is emitted exactly once");
            Check(target.Body.Instructions.Any(i => i.OpCode.Code == Code.Ldelema) == checkedAddress,
                mode + ": emitted ldelema obeys the address proof");
            if (mode is "MemoryOnly" or "UnguardedSharedAddress" or "ConstantSharedAddress")
                Check(target.Body.Instructions.Any(i => i.OpCode.Code is Code.Stelem_R4 or Code.Stelem_Any) &&
                    target.Body.Instructions.Any(i => i.OpCode.Code is Code.Ldelem_R4 or Code.Ldelem_Any),
                    "unchanged native load/store path emits typed element accesses");
            using var bytes = new MemoryStream(); _assembly.Write(bytes);
            _method = System.Reflection.Assembly.Load(bytes.ToArray()).GetType("Fixture.Host", true)!.GetMethod("Probe")!;
        }

        private static T Field<T>(object instance, string name) =>
            (T)instance.GetType().GetField(name, Program.Private)!.GetValue(instance)!;

        private object?[] Arguments(long length, long index, object? array) =>
            _mode == "ArgumentArray" ? [length, index, array] : [length, index];

        internal void ExpectMarker(long length, long index, object? array = null)
        {
            try
            {
                _method.Invoke(null, Arguments(length, index, array));
                throw new Exception(_mode + ": unresolved native consumer must retain its explicit marker");
            }
            catch (TargetInvocationException ex) when (ex.InnerException is NotSupportedException)
            {
                Check(true, _mode + ": reaches original unresolved boundary without an introduced null/bounds exception");
                _runtime++;
            }
        }

        internal void ExpectReturn(long length, long index, object expected)
        {
            object? actual = _method.Invoke(null, Arguments(length, index, null));
            Check(Equals(actual, expected), _mode + ": guard failure or typed memory operation has the expected result");
            _runtime++;
        }

        public void Dispose() { _assembly.Dispose(); _core.Dispose(); }
    }
}

internal sealed record InteriorAddressProbe(FnFixture Fixture, Node? Address);

internal sealed partial class FnFixture
{
    internal static InteriorAddressProbe InteriorAddress(FixtureImage image, Helpers helpers, string mode)
    {
        ArrayRangeProbe original = GuardedArray(image, helpers, "SignedGeZero");
        FnFixture fixture = original.Fixture;
        Function function = fixture.Function;
        if (mode is "RawNativeOffset" or "ArgumentArray")
        {
            // The observed native main path is n > 2, followed by base + 4 * (n - 2).
            original.Guard.In[0].Op = Op.CmpLeS;
            original.Guard.In[0].In[1].Imm = 2;
        }
        TypeSig single = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.R4);
        TypeSig arrayType = fixture.Model.Sigs.SzArray(single);
        fixture.Cache(new MetadataUsage(UsageKind.TypeInfo, 0) { Type = arrayType });
        fixture.Caller.ReturnType = mode is "MemoryOnly" or "UnguardedSharedAddress" or "ConstantSharedAddress" ? single : fixture._long;
        fixture.Caller.Parameters = mode == "ArgumentArray"
            ? [fixture.Caller.Parameters[0], new ParamDef { Position = 1, Name = "index", Type = fixture._long },
                new ParamDef { Position = 2, Name = "array", Type = arrayType }]
            : [fixture.Caller.Parameters[0], new ParamDef { Position = 1, Name = "index", Type = fixture._long }];
        Node indexInput = function.NewNode(Op.Param, VT.I64, null); indexInput.Imm = 1; function.Params[1] = indexInput;
        Block allocation = original.Allocation;
        allocation.Nodes.RemoveAt(allocation.Nodes.Count - 1);
        allocation.End = 0x1300;
        function.End = 0x2000;
        original.Reject.Start = 0x1f00; original.Reject.End = 0x2000;
        for (int i = 0; i < original.Reject.Nodes.Count; i++) original.Reject.Nodes[i].Addr = 0x1f00 + (ulong)i * 4;
        Node At(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = function.NewNode(op, type, block, inputs);
            node.Addr = block.Start + (ulong)block.Nodes.Count * 4; block.Nodes.Add(node); return node;
        }
        Node Constant(Block block, long value, VT type = VT.I64)
        {
            Node node = At(block, Op.Const, type); node.Imm = value; return node;
        }
        Node array = allocation.Nodes.Single(n => n.Op == Op.Proj && ReferenceEquals(n.In[0], original.Call));
        if (mode == "ArgumentArray")
        {
            Node input = function.NewNode(Op.Param, VT.I64, null); input.Imm = 2; function.Params[2] = input; array = input;
        }
        Node index32 = At(allocation, Op.Trunc, VT.I32, indexInput);
        Node index64 = At(allocation, Op.SExt, VT.I64, index32);
        // Preserve the B14 guarded target fixture. The B15 cases separately restore
        // the original unguarded shared-address graph, with range-proved and literal
        // lengths, so an array producer cannot be reallocated for its load/store users.
        if (mode == "ConstantSharedAddress")
        {
            Node literal = original.Call.In[1];
            literal.Op = Op.Const; literal.Type = VT.I64; literal.In = []; literal.Imm = 3;
        }
        bool guarded = mode is "GuardedElement" or "WrongOffset" or "WrongArray" or "WrongIndex" or "WrongScale" or "AddressBeforeGuard" or "MemoryOnly";
        Node MakeAddress(Block block)
        {
            Node index = index64;
            long offset = mode == "WrongOffset" ? 28 : 32;
            if (mode is "RawNativeOffset" or "ArgumentArray")
            {
                Node word = original.Length.In[0];
                index = At(block, Op.Sub, VT.I64, At(block, Op.SExt, VT.I64, word), Constant(block, 2));
                offset = 0;
            }
            Node scaled = At(block, Op.Shl, VT.I64, index, Constant(block, mode == "WrongScale" ? 3 : 2));
            Node address = At(block, Op.Add, VT.I64, array, scaled);
            return offset == 0 ? address : At(block, Op.Add, VT.I64, address, Constant(block, offset));
        }
        Node? address = mode == "AddressBeforeGuard" ? MakeAddress(allocation) : null;
        Block consumer = allocation;
        if (guarded)
        {
            Node guardedArray = array;
            if (mode == "WrongArray")
            {
                Node klass = allocation.Nodes.Single(n => n.Op == Op.SlotValue);
                Node otherCall = At(allocation, Op.Call, VT.None, klass, Constant(allocation, 3));
                otherCall.Aux = new CallInfo { Target = 0x1f2d83c,
                    Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
                guardedArray = At(allocation, Op.Proj, VT.I64, otherCall); guardedArray.Imm = CallResult.IntReturn;
            }
            Node length = At(allocation, Op.Load, VT.I32, At(allocation, Op.Add, VT.I64, guardedArray, Constant(allocation, 24)));
            Node compared = mode == "WrongIndex" ? At(allocation, Op.Add, VT.I32, index32, Constant(allocation, 1, VT.I32)) : index32;
            Node outOfRange = At(allocation, Op.CmpLeU, VT.I1, length, compared);
            At(allocation, Op.Branch, VT.None, outOfRange);
            consumer = new Block { Id = 3, Start = 0x1400, End = 0x1500 };
            function.Blocks.Add(consumer);
            allocation.Succs.AddRange([original.Reject, consumer]);
            original.Reject.Preds.Add(allocation); consumer.Preds.Add(allocation);
        }

        if (mode == "KnownAddressHelper")
        {
            Node helper = At(consumer, Op.Call, VT.None, array, index32);
            helper.Aux = new CallInfo { Target = 0x5000,
                Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
            address = At(consumer, Op.Proj, VT.I64, helper); address.Imm = CallResult.IntReturn;
        }
        else address ??= MakeAddress(consumer);
        if (mode is "MemoryOnly" or "UnguardedSharedAddress" or "ConstantSharedAddress")
        {
            Node value = Constant(consumer, BitConverter.SingleToInt32Bits(1.25f), VT.F32);
            At(consumer, Op.Store, VT.None, address, value);
            Node read = At(consumer, Op.Load, VT.F32, address);
            At(consumer, Op.Return, VT.None, read);
        }
        else
        {
            Node effect = At(consumer, Op.Call, VT.None, address);
            effect.Aux = new CallInfo { Target = 0x700000000,
                Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
            At(consumer, Op.Return, VT.None, Constant(consumer, 777));
        }
        return new InteriorAddressProbe(fixture, address);
    }
}
