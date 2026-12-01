using System.Reflection;
using System.Runtime.Loader;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using FieldAttributes = Mono.Cecil.FieldAttributes;
using MethodAttributes = Mono.Cecil.MethodAttributes;
using TypeAttributes = Mono.Cecil.TypeAttributes;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Exercises the consumer-local exact-array and ManagedClassIsInst emission entries with
// an explicit native CFG. Only the already resolved metadata slot is supplied;
// the header and element_class loads go through production address decomposition.
internal static partial class ExactArrayKlassCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _negative, _runtime;
    private static T Field<T>(object value, string name) =>
        (T)value.GetType().GetField(name, Private)!.GetValue(value)!;
    private static void Set(object value, string name, object? data) =>
        value.GetType().GetField(name, Private)!.SetValue(value, data);
    private static object? Invoke(object value, string name, params object?[] args) =>
        value.GetType().GetMethod(name, Private)!.Invoke(value, args);
    private static void Check(bool value, string message)
    {
        _checks++;
        if (!value) throw new InvalidOperationException(message);
    }

    internal static void Run()
    {
        using var f = new Fixture();
        var positive = new Probe(f, f.ObjectType);
        Check(positive.Resolve() is { } element && element.Key == f.ObjectType.Key,
            "fresh native object[] resolves the actual element class");
        Check(positive.Complete(), "exact array-only Object IsInst is emitted");
        Check(ManagedClassIsInstProof.Create(f.ObjectType, new HArg(0) { Type = f.ObjectType },
            positive.Caller, f.ObjectRoot, f.Model.Sigs, f.Model) == null,
            "general Object target boundary remains unchanged");
        Check(!ManagedClassIsInstProof.ClosedClass(f.ObjectType, f.ObjectRoot),
            "receiver proof does not inherit an Object exception");
        var concrete = new Probe(f, f.Target.Sig);
        Check(concrete.Resolve() != null && concrete.Complete(), "closed class array target");
        var iface = new Probe(f, f.Interface.Sig);
        Check(iface.Resolve() != null && !iface.Complete(),
            "Object-valued source does not prove absence of interface COM effects");

        void Reject(string why, Action<Probe> change)
        {
            var p = new Probe(f, f.ObjectType);
            change(p);
            string native = p.NativeSnapshot();
            int statements = p.Hir.Blocks.Sum(b => b.Statements.Count);
            Check(p.Resolve() == null, why);
            Check(native == p.NativeSnapshot() &&
                statements == p.Hir.Blocks.Sum(b => b.Statements.Count),
                why + " leaves native CFG and HIR effects intact");
            _negative++;
        }
        Reject("array parameter is not a fresh allocation", p => p.Array.Op = Op.Param);
        Reject("second native return lane is not the allocation", p => p.Array.Imm = CallResult.IntReturn2);
        Reject("dead allocation result", p => p.Array.Dead = true);
        Reject("allocation has no return", p => p.AllocationInfo.NoReturn = true);
        Reject("indirect allocator is not an anchored helper", p => p.AllocationInfo.Indirect = true);
        Reject("intrinsic alias is not the allocator", p => p.AllocationInfo.Intrinsic = "unknown");
        Reject("wrong allocator argument slot", p => p.AllocationInfo.Slots[0] = new(ArgSlotKind.IntReg, 2));
        Reject("extra allocator argument is outside the exact contract", p => p.AllocationInfo.Slots.Add(new(ArgSlotKind.IntReg, 2)));
        Reject("another known helper is not SzArrayNew", p => p.AllocationInfo.Target = Fixture.OtherHelper);
        Reject("managed allocator collision is rejected", p => p.AllocationInfo.Target = Fixture.ManagedAddress);
        Reject("narrow class header", p => p.Header.Type = VT.I32);
        Reject("narrow element pointer", p => p.Element.Type = VT.I32);
        Reject("effect-qualified class header", p => p.Header.Aux = new object());
        Reject("effect-qualified element load", p => p.Element.Aux = new object());
        Reject("different class field offset", p => p.Offset.Imm += 8);
        Reject("dynamic class field offset", p => p.Offset.Op = Op.Param);
        Reject("uncombined index terms cannot hide behind a null index", p =>
        {
            Node first = p.Function.NewNode(Op.Param, VT.I32, null);
            Node second = p.Function.NewNode(Op.Param, VT.I32, null);
            Node plusFirst = p.Function.NewNode(Op.Add, VT.I64, null, p.Element.In[0], first);
            p.Element.In[0] = p.Function.NewNode(Op.Add, VT.I64, null, plusFirst, second);
        });
        Reject("class header from another object", p => p.Header.In[0] = p.Source);
        Reject("annotation cannot hide a different declared array type",
            p => p.ArrayVariable.Type = f.Model.Sigs.SzArray(f.Target.Sig));
        Reject("local annotation must match exact array metadata", p => p.ArrayLocal.Type = f.Model.Sigs.SzArray(f.Target.Sig));
        Reject("address-taken array local is not stable", p => p.ArrayVariable.AddressTaken = true);
        Reject("missing retained allocation", p => p.Allocated.Statements.Remove(p.AllocationStatement));
        Reject("allocation recorded at a different native address", p => p.AllocationStatement.Address += 4);
        Reject("duplicate retained producer", p => p.Allocated.Statements.Insert(0, p.AllocationStatement));
        Reject("second assignment cannot overwrite the exact array", p =>
            p.Allocated.Statements.Insert(1, new HAssign(p.ArrayLocal, new HConst(null, p.ArrayLocal.Type))));
        Reject("open generic element metadata", p =>
            p.Sem[p.TypeArgument] = new SKlass(f.Model.Sigs.SzArray(f.Generic.Sig)));
        Reject("allocation does not dominate the use", p =>
        {
            var entry = new Block { Id = 10, Start = 0x900, End = 0x910,
                Succs = [p.NativeAllocation, p.NativeCheck] };
            p.Function.Blocks.Insert(0, entry);
            p.NativeAllocation.Preds.Add(entry); p.NativeCheck.Preds.Add(entry);
        });
        Reject("unreachable allocation and load cannot prove a value", p =>
        {
            var entry = new Block { Id = 11, Start = 0x900, End = 0x904 };
            p.Function.Blocks.Insert(0, entry);
        });

        var emitted = new List<(string Name, bool ObjectTarget, bool Producer)>();
        foreach (bool objectTarget in new[] { true, false })
        foreach (bool producer in new[] { false, true })
        {
            string name = "Case" + emitted.Count;
            var p = new Probe(f, objectTarget ? f.ObjectType : f.Target.Sig, name, producer);
            Check(p.Resolve() != null && p.Complete(), "runtime fixture reaches production consumer");
            f.Emit(p);
            emitted.Add((name, objectTarget, producer));
        }
        List<string> consumerCases = AddConsumerCases(f);

        using var bytes = new MemoryStream();
        f.Assembly.Write(bytes); bytes.Position = 0;
        var context = new AssemblyLoadContext("exact-array-klass", isCollectible: true);
        try
        {
            Assembly loaded = context.LoadFromStream(bytes);
            Type host = loaded.GetType("ExactArrayFixture.Host", true)!;
            object target = Activator.CreateInstance(loaded.GetType("ExactArrayFixture.Target", true)!)!;
            object derived = Activator.CreateInstance(loaded.GetType("ExactArrayFixture.Derived", true)!)!;
            var produced = host.GetField("Produced")!;
            var failure = host.GetField("Failure")!;
            var calls = host.GetField("Calls")!;
            var trace = host.GetField("Trace")!;
            foreach (var item in emitted)
            {
                MethodInfo method = host.GetMethod(item.Name)!;
                foreach (object? input in new object?[] { target, derived, "other", null })
                {
                    produced.SetValue(null, input); failure.SetValue(null, null);
                    calls.SetValue(null, 0); trace.SetValue(null, 0);
                    object? actual = method.Invoke(null, [input, 1]);
                    bool match = item.ObjectTarget || ReferenceEquals(input, target) || ReferenceEquals(input, derived);
                    Check(ReferenceEquals(actual, match ? input : null), "native failure guard and result identity");
                    Check((int)calls.GetValue(null)! == (item.Producer ? 1 : 0), "source producer runs once");
                    Check((int)trace.GetValue(null)! == (input == null ? item.Producer ? 1 : 0 : item.Producer ? 12 : 2),
                        "type check capture precedes retained intervening effect; null bypass is preserved");
                    _runtime++;
                }
                // Even when class metadata is the only array consumer, newarr must
                // remain effectful and fail before a later class test/Mark.
                produced.SetValue(null, target); failure.SetValue(null, null);
                calls.SetValue(null, 0); trace.SetValue(null, 0);
                try { method.Invoke(null, [target, -1]); throw new Exception("array failure erased"); }
                catch (TargetInvocationException ex) when (ex.InnerException is OverflowException)
                {
                    Check((int)trace.GetValue(null)! == (item.Producer ? 1 : 0),
                        "allocation failure occurs before later effect"); _runtime++;
                }
                if (!item.Producer) continue;
                var sentinel = new InvalidOperationException("original source failure");
                failure.SetValue(null, sentinel); trace.SetValue(null, 0); calls.SetValue(null, 0);
                try { method.Invoke(null, [target, 1]); throw new Exception("producer failure erased"); }
                catch (TargetInvocationException ex) when (ReferenceEquals(ex.InnerException, sentinel))
                {
                    Check((int)calls.GetValue(null)! == 1 && (int)trace.GetValue(null)! == 1,
                        "same producer exception precedes allocation and type check"); _runtime++;
                }
                finally { failure.SetValue(null, null); }
            }
            CheckConsumerRuntime(host, target, consumerCases);
        }
        finally { context.Unload(); }
        Console.WriteLine($"EXACT_ARRAY_KLASS_SMOKE_PASS checks={_checks} runtime_cases={_runtime} proof_negative={_negative} hir_cases={emitted.Count + consumerCases.Count}");
    }

    private sealed class Probe
    {
        internal readonly Fixture Data;
        internal readonly MethodDef Caller;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1400 };
        internal readonly Block NativeAllocation = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        internal readonly Block NativeCheck = new() { Id = 1, Start = 0x1100, End = 0x1200 };
        internal readonly Node TypeArgument, Allocation, Array, Source, Header, Offset, Element, Test, Result, Guard;
        internal readonly Node? OtherTest, OtherResult, SecondarySource;
        internal readonly CallInfo AllocationInfo;
        internal readonly HMethod Hir;
        internal readonly HBlock Allocated = new() { Id = 0 }, Checked = new() { Id = 1 },
            Success = new() { Id = 2 }, Failure = new() { Id = 3 };
        internal readonly HVar ArrayVariable;
        internal readonly HLocal ArrayLocal;
        internal readonly HAssign AllocationStatement;
        internal readonly HirBuilder Builder;
        internal readonly Dictionary<Node, Sem> Sem;
        private readonly HExpr _source;
        private readonly TypeSig _elementType;
        private bool _completed;

        internal Probe(Fixture f, TypeSig elementType, string name = "Proof", bool producer = false,
            bool sharedConsumers = false, bool rejectFirst = false, bool sameSource = false)
        {
            Data = f; _elementType = elementType;
            Caller = f.Caller(name);
            var success = new Block { Id = 2, Start = 0x1200, End = 0x1300 };
            var failure = new Block { Id = 3, Start = 0x1300, End = 0x1400 };
            Function.Blocks = [NativeAllocation, NativeCheck, success, failure];
            NativeAllocation.Succs = [success, NativeCheck];
            NativeCheck.Preds = [NativeAllocation]; NativeCheck.Succs = [failure, success];
            success.Preds = [NativeAllocation, NativeCheck]; failure.Preds = [NativeCheck];
            Node input = Function.NewNode(Op.Param, VT.I64, null); Function.Params[0] = input;
            Source = input;
            if (producer)
            {
                Node produce = Add(NativeAllocation, Op.Call, VT.None);
                produce.Aux = new CallInfo { Target = Fixture.ManagedAddress };
                Source = Add(NativeAllocation, Op.Proj, VT.I64, produce);
            }
            TypeArgument = Add(NativeAllocation, Op.SlotValue, VT.I64);
            Node one = Function.NewNode(Op.Param, VT.I64, null); one.Imm = 1; Function.Params[1] = one;
            Allocation = Add(NativeAllocation, Op.Call, VT.None, TypeArgument, one);
            AllocationInfo = new CallInfo { Target = Fixture.Allocator,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            Allocation.Aux = AllocationInfo;
            Array = Add(NativeAllocation, Op.Proj, VT.I64, Allocation);
            Node zero = Add(NativeAllocation, Op.Const, VT.I64);
            Node sourceNull = Add(NativeAllocation, Op.CmpEq, VT.I1, Source, zero);
            Add(NativeAllocation, Op.Branch, VT.None, sourceNull);
            Header = Add(NativeCheck, Op.Load, VT.I64, Array);
            Offset = Add(NativeCheck, Op.Const, VT.I64); Offset.Imm = f.Analysis.Klass.ElementClass;
            Node address = Add(NativeCheck, Op.Add, VT.I64, Header, Offset);
            Element = Add(NativeCheck, Op.Load, VT.I64, address);
            if (sharedConsumers)
            {
                SecondarySource = sameSource ? Source : Add(NativeCheck, Op.Const, VT.I64);
                if (!sameSource) SecondarySource.Imm = 1;
            }
            Test = Add(NativeCheck, Op.Call, VT.None, rejectFirst ? SecondarySource! : Source, Element);
            Test.Aux = new CallInfo { Target = Fixture.IsInst,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            Result = Add(NativeCheck, Op.Proj, VT.I64, Test);
            Node result = Result;
            Node noMatch = Add(NativeCheck, Op.CmpEq, VT.I1, result, zero);
            if (sharedConsumers)
            {
                OtherTest = Add(NativeCheck, Op.Call, VT.None, rejectFirst ? Source : SecondarySource!, Element);
                OtherTest.Aux = new CallInfo { Target = Fixture.IsInst,
                    Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
                OtherResult = Add(NativeCheck, Op.Proj, VT.I64, OtherTest);
                Node otherNoMatch = Add(NativeCheck, Op.CmpEq, VT.I1, OtherResult, zero);
                noMatch = Add(NativeCheck, Op.Or, VT.I1, noMatch, otherNoMatch);
            }
            Guard = Add(NativeCheck, Op.Branch, VT.None, noMatch);
            Add(success, Op.Return, VT.None, Source);
            Add(failure, Op.Return, VT.None, zero);
            Builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = Caller, Function = Function,
                Abi = f.Analysis.Abi.For(Caller, [], []), Normalization = new NormalizeResult() });
            Hir = Field<HMethod>(Builder, "_h"); Hir.Blocks = [Allocated, Checked, Success, Failure];
            // Mirror Build's block registration before entering private emission.
            // The complete Call/Proj/guard graph already existed when _uses was built.
            var positions = Field<Dictionary<Node, int>>(Builder, "_position");
            foreach (Block nativeBlock in Function.Blocks)
                for (int i = 0; i < nativeBlock.Nodes.Count; i++) positions.Add(nativeBlock.Nodes[i], i);
            var uses = Field<Dictionary<Node, List<Node>>>(Builder, "_uses");
            Check(positions[Test] == NativeCheck.Nodes.IndexOf(Test) &&
                uses.TryGetValue(Test, out List<Node>? testUsers) && testUsers.Contains(result) &&
                uses.TryGetValue(result, out List<Node>? resultUsers) && resultUsers.Any(n => n.Op == Op.CmpEq),
                "complete call/result/guard topology is registered before emission");
            var blocks = Field<Dictionary<Block, HBlock>>(Builder, "_hblock");
            blocks[NativeAllocation] = Allocated; blocks[NativeCheck] = Checked;
            blocks[success] = Success; blocks[failure] = Failure;
            Set(Builder, "_block", NativeCheck); Set(Builder, "_cur", Checked);
            Set(Builder, "_cfg", new Cfg(Function));
            Sem = Field<Dictionary<Node, Sem>>(Builder, "_sem");
            TypeSig arrayType = f.Model.Sigs.SzArray(elementType);
            ArrayVariable = Hir.NewLocal(arrayType, "array");
            ArrayLocal = new HLocal(ArrayVariable) { Type = arrayType };
            AllocationStatement = new HAssign(ArrayLocal,
                new HNewArray(elementType, new HArg(1) { Type = f.IntType }) { Type = arrayType })
                { Address = Allocation.Addr };
            _source = new HArg(0) { Type = f.ObjectType };
            if (producer)
            {
                HVar local = Hir.NewLocal(f.ObjectType, "source");
                _source = new HLocal(local) { Type = f.ObjectType };
                Allocated.Statements.Add(new HAssign(_source,
                    new HCall { Method = f.Producer, Type = f.ObjectType }) { Address = Source.In[0].Addr });
            }
            Allocated.Statements.Add(AllocationStatement);
            Allocated.Statements.Add(new HBranch(
                new HCompare(HCompareOp.Eq, _source, new HConst(null, f.ObjectType)) { Type = f.BoolType },
                Success, Checked) { Address = NativeAllocation.Terminator!.Addr });
            Sem[TypeArgument] = new SKlass(arrayType); Sem[Array] = new SVal(ArrayLocal);
            Sem[Source] = new SVal(_source);
            if (SecondarySource != null && !ReferenceEquals(SecondarySource, Source))
                Sem[SecondarySource] = new SVal(new HConst(1L, f.Model.Sigs.Primitive(Il2CppTypeEnum.I8)));
        }
        private Node Add(Block block, Op op, VT type, params Node[] inputs)
        {
            Node n = Function.NewNode(op, type, block, inputs);
            n.Addr = block.Start + (ulong)block.Nodes.Count * 4; block.Nodes.Add(n); return n;
        }
        internal TypeSig? Resolve() => (TypeSig?)Invoke(Builder, "ExactArrayElementType", Element);
        internal bool Complete()
        {
            if (_completed) throw new InvalidOperationException("one emission per probe");
            if (Resolve() == null) return false;
            Check(!Sem.TryGetValue(Element, out Sem? resolved) || resolved is not SKlass,
                "candidate type is not cached on the original native class load");
            string native = NativeSnapshot();
            bool ok = (bool)Invoke(Builder, "TryManagedClassIsInst", Test, Source, Element, false, false)!;
            Check(native == NativeSnapshot(), "type recovery does not alter original native guard/CFG");
            if (!ok) return false;
            _completed = true;
            HAssign capture = Checked.Statements.OfType<HAssign>().Single(s => s.Value is HTypeExpr);
            Check(capture.Address == Test.Addr && capture.Value is HTypeExpr { Op: HTypeOp.IsInst } &&
                capture.Target.Type?.Key == _elementType.Key, "capture uses exact target at original native call");
            Checked.Statements.Add(new HEval(new HCall { Method = Data.Mark, Type = Data.VoidType })
                { Address = Test.Addr + 4 });
            Checked.Statements.Add(new HBranch(new HCompare(HCompareOp.Eq, capture.Target,
                new HConst(null, _elementType)) { Type = Data.BoolType }, Failure, Success) { Address = Guard.Addr });
            Success.Statements.Add(new HReturn(_source));
            Failure.Statements.Add(new HReturn(new HConst(null, Data.ObjectType)));
            return true;
        }
        internal string NativeSnapshot() => string.Join("|", Function.Blocks.Select(b =>
            $"{b.Id}:{string.Join(",", b.Succs.Select(s => s.Id))}:" +
            string.Join(";", b.Nodes.Select(n => $"{n.Id}/{n.Op}/{n.Type}/{n.Imm}/{n.Addr}/" +
                string.Join(",", n.In.Select(x => x.Id))))));
    }

    private sealed class Fixture : IDisposable
    {
        internal const ulong Allocator = 0x1f2d83c, IsInst = 0x1f2d8d0,
            OtherHelper = 0x8000, ManagedAddress = 0x9000;
        internal readonly Il2CppModel Model;
        internal readonly ProgramAnalysis Analysis;
        internal readonly TypeDef ObjectRoot, Target, Derived, Interface, Generic, Host;
        internal readonly TypeSig ObjectType, IntType, BoolType, VoidType;
        internal readonly MethodDef Producer, Mark;
        internal readonly AssemblyDefinition Assembly;
        private readonly TypeDefinition _host;
        private readonly AssemblyDefinition _core;
        private readonly Dictionary<TypeDef, TypeDefinition> _types = [];
        private readonly Dictionary<MethodDef, MethodDefinition> _methods = [];
        private readonly BodyEmitter _writer;
        private int _nextType = 1;
        private readonly AssemblyModel _modelAssembly;

        internal Fixture()
        {
            Model = EmptyModel();
            ObjectRoot = new TypeDef { Index = 0, Namespace = "System", Name = "Object",
                Assembly = new AssemblyModel { Name = "mscorlib" } };
            ObjectType = Model.Sigs.Primitive(Il2CppTypeEnum.Object, ObjectRoot); ObjectRoot.Sig = ObjectType;
            IntType = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            BoolType = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
            VoidType = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            string name = "ExactArrayKlass_" + Guid.NewGuid().ToString("N");
            _modelAssembly = new AssemblyModel { Name = name };
            Target = Define("Target", ObjectType); Derived = Define("Derived", Target.Sig);
            Interface = Define("IQuery", null, TypeDef.Interface | TypeDef.Abstract);
            Generic = Define("Open" + (char)96 + "1", ObjectType);
            Generic.GenericParameters = [new GenericParam { OwnerType = Generic, Index = 0, Name = "T" }];
            Host = Define("Host", ObjectType, TypeDef.Abstract | TypeDef.Sealed);
            Model.Types = [ObjectRoot, Target, Derived, Interface, Generic, Host];
            var names = Field<Dictionary<string, TypeDef>>(Model, "_typesByName");
            foreach (TypeDef type in Model.Types) names[type.ReflectionName] = type;
            Producer = new MethodDef { DeclaringType = Host, Name = "Produce",
                Flags = MethodDef.Static | 6, ReturnType = ObjectType };
            Mark = new MethodDef { DeclaringType = Host, Name = "Mark",
                Flags = MethodDef.Static | 6, ReturnType = VoidType };
            Model.MethodsByAddress[ManagedAddress] = [Producer];
            var helpers = new Helpers();
            helpers.Add(Allocator, new HelperInfo(HelperKind.SzArrayNew, 2, false, true, "existing anchored allocation"));
            helpers.Add(IsInst, new HelperInfo(HelperKind.ManagedClassIsInst, 2, false, true, "existing complete IsInst contract"));
            helpers.Add(OtherHelper, new HelperInfo(HelperKind.ObjectNew, 1, false, true, "other helper"));
            Analysis = new ProgramAnalysis(Model, helpers);
            Assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
            ModuleDefinition module = Assembly.MainModule;
            _core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
            AddMarkerLibrary();
            var targetCtor = AddClass(Target, module.TypeSystem.Object,
                module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
            AddClass(Derived, _types[Target], targetCtor);
            _host = new TypeDefinition("ExactArrayFixture", "Host",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, module.TypeSystem.Object);
            module.Types.Add(_host); _types[Host] = _host;
            var calls = new FieldDefinition("Calls", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Int32);
            var trace = new FieldDefinition("Trace", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Int32);
            var produced = new FieldDefinition("Produced", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Object);
            var failure = new FieldDefinition("Failure", FieldAttributes.Public | FieldAttributes.Static, module.ImportReference(typeof(Exception)));
            foreach (FieldDefinition field in new[] { calls, trace, produced, failure }) _host.Fields.Add(field);
            MethodDefinition producer = Method("Produce", module.TypeSystem.Object);
            var il = producer.Body.GetILProcessor();
            il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
            Trace(il, trace, 1); il.Emit(OpCodes.Ldsfld, failure); il.Emit(OpCodes.Dup);
            var good = Instruction.Create(OpCodes.Pop); il.Emit(OpCodes.Brfalse, good); il.Emit(OpCodes.Throw); il.Append(good);
            il.Emit(OpCodes.Ldsfld, produced); il.Emit(OpCodes.Ret); _methods[Producer] = producer;
            MethodDefinition mark = Method("Mark", module.TypeSystem.Void);
            il = mark.Body.GetILProcessor(); Trace(il, trace, 2); il.Emit(OpCodes.Ldnull);
            il.Emit(OpCodes.Stsfld, produced); il.Emit(OpCodes.Ret); _methods[Mark] = mark;
            var emitter = new AssemblyEmitter(Model);
            Set(emitter, "_types", _types); Set(emitter, "_methods", _methods);
            _writer = new BodyEmitter(emitter, Model);
        }
        private void AddMarkerLibrary()
        {
            _types[ObjectRoot] = _core.MainModule.GetType("System.Object");
            var exception = new TypeDef { Index = _nextType++, Namespace = "System",
                Name = "NotSupportedException", Assembly = ObjectRoot.Assembly,
                Flags = 1, BaseType = ObjectType };
            exception.Sig = Model.Sigs.TypeDef(exception);
            var ctor = new MethodDef { Index = 100, Name = ".ctor", DeclaringType = exception,
                Flags = 6, Slot = MethodDef.InvalidSlot, ReturnType = VoidType,
                Parameters = [new ParamDef { Position = 0, Name = "message",
                    Type = Model.Sigs.Primitive(Il2CppTypeEnum.String) }] };
            exception.Methods = [ctor];
            Model.Types = [.. Model.Types, exception];
            Field<Dictionary<string, TypeDef>>(Model, "_typesByName").Add(exception.ReflectionName, exception);
            TypeDefinition definition = _core.MainModule.GetType("System.NotSupportedException");
            _types[exception] = definition;
            _methods[ctor] = definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 &&
                m.Parameters[0].ParameterType.MetadataType == Mono.Cecil.MetadataType.String);
            Check(Model.Types.Select(t => t.Index).Distinct().Count() == Model.Types.Length &&
                ReferenceEquals(Model.FindType("System.NotSupportedException"), exception),
                "marker library has a unique model identity and resolves the real string exception constructor");
        }
        private TypeDef Define(string name, TypeSig? parent, uint flags = 0)
        {
            var type = new TypeDef { Index = _nextType++, Namespace = "ExactArrayFixture", Name = name,
                Assembly = _modelAssembly, BaseType = parent, Flags = flags | 1 };
            type.Sig = Model.Sigs.TypeDef(type); return type;
        }
        private MethodDefinition AddClass(TypeDef model, TypeReference parent, MethodReference parentCtor)
        {
            var type = new TypeDefinition("ExactArrayFixture", model.Name, TypeAttributes.Public, parent);
            Assembly.MainModule.Types.Add(type); _types[model] = type;
            var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName |
                MethodAttributes.RTSpecialName | MethodAttributes.HideBySig, Assembly.MainModule.TypeSystem.Void);
            type.Methods.Add(ctor); var il = ctor.Body.GetILProcessor();
            il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, parentCtor); il.Emit(OpCodes.Ret); return ctor;
        }
        private MethodDefinition Method(string name, TypeReference result)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, result);
            _host.Methods.Add(method); return method;
        }
        private static void Trace(ILProcessor il, FieldDefinition field, int digit)
        {
            il.Emit(OpCodes.Ldsfld, field); il.Emit(OpCodes.Ldc_I4, 10); il.Emit(OpCodes.Mul);
            il.Emit(OpCodes.Ldc_I4, digit); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, field);
        }
        internal MethodDef Caller(string name) => new() { DeclaringType = Host, Name = name,
            Flags = MethodDef.Static | 6, ReturnType = ObjectType,
            Parameters = [new ParamDef { Position = 0, Name = "input", Type = ObjectType },
                new ParamDef { Position = 1, Name = "length", Type = IntType }] };
        internal void Emit(Probe probe)
        {
            ModuleDefinition module = Assembly.MainModule;
            MethodDefinition method = Method(probe.Caller.Name, module.TypeSystem.Object);
            method.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
            method.Parameters.Add(new ParameterDefinition("length", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
            _methods[probe.Caller] = method;
            string? error = _writer.Emit(probe.Caller, probe.Hir);
            Check(error == null, "production emitter accepts exact array type check: " + error);
            Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Newarr) == 1,
                "metadata recovery retains exactly one actual newarr");
            Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Isinst) == 1,
                "exactly one actual isinst survives");
            Check(method.Body.Instructions.All(i => i.OpCode.Code is not (Code.Box or Code.Unbox_Any)),
                "class return remains a managed reference");
        }
        private static Il2CppModel EmptyModel()
        {
            var image = new FixtureImage();
            var metadata = typeof(MetadataFile).GetConstructor(Private, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!;
            var binary = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
            return new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
                (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        }
        private sealed class FixtureImage : NativeImage
        {
            public override ImageFormat Format => ImageFormat.Elf;
            internal FixtureImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
        }
        public void Dispose()
        {
            Assembly.Dispose();
            _core.Dispose();
        }
    }
}
