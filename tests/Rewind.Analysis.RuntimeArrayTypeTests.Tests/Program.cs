using System.Collections;
using System.Reflection;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private static readonly HelperInfo IsInstance = new(HelperKind.IsInst, 2, false, true, "fixture instance test");
    private static readonly List<string> cases = [];
    private static int assertions;
    private static object Get(object target, string field) => target.GetType().GetField(field, Instance)!.GetValue(target)!;
    private static void Set(object target, string field, object value) => target.GetType().GetField(field, Instance)!.SetValue(target, value);
    private static MethodInfo BuilderMethod(string name, params Type[] parameters) =>
        typeof(HirBuilder).GetMethod(name, Instance, null, parameters, null) ??
        throw new MissingMethodException(typeof(HirBuilder).FullName, name);
    private static readonly MethodInfo MaterializeValue = BuilderMethod("Materialize", typeof(Node),
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.Sem", true)!, typeof(bool), typeof(bool));
    private static readonly MethodInfo ReadClassData = BuilderMethod("ClassDataLoad", typeof(Node));
    private static readonly MethodInfo EmitRuntimeHelper = BuilderMethod("EmitHelperCall",
        typeof(Node), typeof(HelperInfo), typeof(bool));
    private static readonly MethodInfo TestRuntimeArrayInstance = BuilderMethod("RuntimeArrayInstanceTest",
        typeof(Node), typeof(Node), typeof(Node));
    private static object? Invoke(object target, MethodInfo method, params object?[] values) =>
        method.Invoke(target, values);
    private static object Meaning(string name, params object?[] args) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!, Instance, null, args, null)!;
    private static void Check(bool condition, string why) { assertions++; if (!condition) throw new InvalidOperationException(why); }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Instruction(ulong address, uint word) => BitConverter.GetBytes(word).CopyTo(Memory, (int)(address - MemoryBase));
    }

    // This is a recognizer/BodyEmitter boundary fixture, not another native recovery implementation.
    // Only the captured loads and surrounding native guards are supplied as boundary inputs. The
    // dynamic class interpretation and complete type-test expression come from production HirBuilder.
    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly AssemblyModel Assembly, Core;
        public readonly TypeDef Owner, ObjectType, TypeType;
        public readonly TypeSig Object, Boolean, Int32;
        public readonly SzArraySig ArrayType;
        public readonly MethodDef Method, GetTypeMethod, GetElementMethod, IsInstanceMethod;
        public readonly MethodDef NullConstructor, MismatchConstructor, BoundsConstructor;
        private readonly List<MethodDef> methods = [];
        public readonly Function Function = new() { Address = 0x1000, End = 0x1800, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        public readonly Block ValueBlock = new() { Id = 1, Start = 0x1100, End = 0x1200 };
        public readonly Block TypeBlock = new() { Id = 2, Start = 0x1200, End = 0x1300 };
        public readonly Block BoundsBlock = new() { Id = 3, Start = 0x1300, End = 0x1400 };
        public readonly Block StoreBlock = new() { Id = 4, Start = 0x1400, End = 0x1500 };
        public readonly Block NullBlock = new() { Id = 5, Start = 0x1500, End = 0x1600 };
        public readonly Block MismatchBlock = new() { Id = 6, Start = 0x1600, End = 0x1700 };
        public readonly Block BadBoundsBlock = new() { Id = 7, Start = 0x1700, End = 0x1800 };
        public readonly Node Array, Subject, ArrayGuard, ValueGuard, ClassRead, ElementRead, CastCall, CastResult;
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        public readonly HBlock[] Output = Enumerable.Range(0, 8).Select(i => new HBlock { Id = i }).ToArray();
        public readonly IDictionary Meanings, Positions;
        public readonly HArg ArrayOrigin, SubjectOrigin;
        public readonly HLocal SavedArray, SavedSubject;

        public Fixture(bool callSubject = false)
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            AssemblyName coreIdentity = typeof(object).Assembly.GetName();
            Core = new AssemblyModel { Name = coreIdentity.Name!, ImageName = coreIdentity.Name + ".dll",
                Version = coreIdentity.Version!, PublicKeyToken = BitConverter.ToUInt64(coreIdentity.GetPublicKeyToken()!, 0) };
            string name = "RuntimeArrayTypeFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
            Assembly.References.Add(Core); Model.Assemblies = [Core, Assembly];
            ObjectType = Define(Core, "System", "Object");
            // The in-memory core model must include every primitive used by these signatures.
            // AssemblyEmitter marks their built-in element types before defining any members;
            // Cecil cannot read a missing primitive from a newly created core module's image.
            TypeDef valueType = Define(Core, "System", "ValueType");
            valueType.BaseType = ObjectType.Sig; valueType.Flags |= TypeDef.Abstract;
            foreach (string primitive in new[] { "Void", "Boolean", "Int32" })
            {
                TypeDef type = Define(Core, "System", primitive);
                type.BaseType = valueType.Sig; type.IsValueType = true;
                type.Flags |= TypeDef.Sealed | TypeDef.SequentialLayout;
            }
            TypeType = Define(Core, "System", "Type"); TypeType.BaseType = ObjectType.Sig;
            Owner = Define(Assembly, "Fixture", "ArrayStore"); Owner.BaseType = ObjectType.Sig;
            Object = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            Boolean = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
            Int32 = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            TypeSig empty = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            ArrayType = Model.Sigs.SzArray(Object);
            GetTypeMethod = DefineMethod(ObjectType, "GetType", TypeType.Sig, [], 6);
            GetElementMethod = DefineMethod(TypeType, "GetElementType", TypeType.Sig, [], 6 | MethodDef.Virtual);
            IsInstanceMethod = DefineMethod(TypeType, "IsInstanceOfType", Boolean, [Object], 6 | MethodDef.Virtual);
            MethodDef ExceptionConstructor(string exception)
            {
                TypeDef type = Define(Core, "System", exception); type.BaseType = ObjectType.Sig;
                return DefineMethod(type, ".ctor", empty, [], 6 | MethodDef.SpecialName | MethodDef.RtSpecialName);
            }
            NullConstructor = ExceptionConstructor("NullReferenceException");
            MismatchConstructor = ExceptionConstructor("ArrayTypeMismatchException");
            BoundsConstructor = ExceptionConstructor("IndexOutOfRangeException");
            Method = DefineMethod(Owner, "Store", Object, [ArrayType, Object, Int32, ArrayType, Object], 6 | MethodDef.Static);
            Method.Address = Function.Address;
            var helpers = new Rewind.Analysis.Runtime.RuntimeHelpers(); helpers.Add(0x1810, IsInstance);
            Analysis = new ProgramAnalysis(Model, helpers);
            Function.Blocks.AddRange([Entry, ValueBlock, TypeBlock, BoundsBlock, StoreBlock, NullBlock, MismatchBlock, BadBoundsBlock]);
            Link(Entry, ValueBlock, NullBlock);
            Link(ValueBlock, BoundsBlock, TypeBlock);
            Link(TypeBlock, BoundsBlock, MismatchBlock);
            Link(BoundsBlock, StoreBlock, BadBoundsBlock);
            Node location = Node(Entry, Op.Param, VT.I64);
            Array = Node(Entry, Op.Load, VT.I64, location);
            ArrayGuard = Node(Entry, Op.Branch, VT.None, Node(Entry, Op.CmpNe, VT.I1, Array, Constant(0)));
            Node? subjectProducer = null;
            MethodDef? factory = null;
            if (callSubject)
            {
                factory = DefineMethod(Owner, "Factory", Object, [], 6 | MethodDef.Static);
                factory.Address = 0x1900;
                subjectProducer = Node(ValueBlock, Op.Call, VT.None);
                subjectProducer.Aux = new CallInfo { Target = factory.Address, Slots = [] };
                Subject = Node(ValueBlock, Op.Proj, VT.I64, subjectProducer);
                Subject.Imm = CallResult.IntReturn;
            }
            else Subject = Node(ValueBlock, Op.Load, VT.I64, location);
            ValueGuard = Node(ValueBlock, Op.Branch, VT.None, Node(ValueBlock, Op.CmpEq, VT.I1, Subject, Constant(0)));
            ClassRead = Node(TypeBlock, Op.Load, VT.I64, Array);
            Node elementAddress = Node(TypeBlock, Op.Add, VT.I64, ClassRead, Constant(Analysis.Klass.ElementClass));
            ElementRead = Node(TypeBlock, Op.Load, VT.I64, elementAddress);
            CastCall = Node(TypeBlock, Op.Call, VT.None, Subject, ElementRead);
            CastCall.Aux = new CallInfo { Target = 0x1810,
                Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
            CastResult = Node(TypeBlock, Op.Proj, VT.I64, CastCall); CastResult.Imm = CallResult.IntReturn;
            Node(TypeBlock, Op.Branch, VT.None, Node(TypeBlock, Op.CmpNe, VT.I1, CastResult, Constant(0)));
            Node length = Node(BoundsBlock, Op.Load, VT.I32, Array);
            Node index = Node(BoundsBlock, Op.Param, VT.I32);
            Node(BoundsBlock, Op.Branch, VT.None, Node(BoundsBlock, Op.CmpLtU, VT.I1, index, length));
            Node(StoreBlock, Op.Store, VT.None, Array, Subject); Node(StoreBlock, Op.Return, VT.None, Subject);
            Node(NullBlock, Op.Return, VT.None, Constant(0));
            Node(MismatchBlock, Op.Return, VT.None, Constant(0));
            Node(BadBoundsBlock, Op.Return, VT.None, Constant(0));

            Builder = new HirBuilder(Analysis, new LiftedMethod { Function = Function, Method = Method,
                ClassArguments = [], MethodArguments = [], Normalization = new NormalizeResult(),
                Abi = Analysis.Abi.For(Method, [], []) });
            Hir = (HMethod)Get(Builder, "_h"); Hir.Blocks.AddRange(Output);
            Set(Builder, "_cfg", new Cfg(Function));
            Meanings = (IDictionary)Get(Builder, "_sem"); Positions = (IDictionary)Get(Builder, "_position");
            Reindex();
            ((ISet<Node>)Get(Builder, "_materialize")).Add(CastResult);
            ArrayOrigin = new HArg(0) { Type = ArrayType }; SubjectOrigin = new HArg(1) { Type = Object };
            Select(Entry);
            Invoke(Builder, MaterializeValue, Array, Meaning("SVal", ArrayOrigin), false, true);
            SavedArray = (HLocal)Output[0].Statements.OfType<HAssign>().Single().Target;
            Select(ValueBlock);
            if (subjectProducer != null)
            {
                ((ISet<Node>)Get(Builder, "_materialize")).Add(Subject);
                Invoke(Builder, BuilderMethod("FinishCall", typeof(Node), typeof(HExpr), typeof(Rewind.Analysis.Abi.ReturnKind), typeof(TypeSig), typeof(bool)),
                    subjectProducer, new HCall { Method = factory!, Arguments = [], Type = Object },
                    Rewind.Analysis.Abi.ReturnKind.Integer, Object, false);
            }
            else Invoke(Builder, MaterializeValue, Subject, Meaning("SVal", SubjectOrigin), false, true);
            SavedSubject = (HLocal)Output[1].Statements.OfType<HAssign>().Single().Target;
            Select(TypeBlock); Meanings[ClassRead] = Meaning("SObjKlass", Array);
        }

        private TypeDef Define(AssemblyModel assembly, string ns, string name)
        {
            int index = Model.Types.Length;
            var type = new TypeDef { Index = index, Token = 0x02000001U + (uint)assembly.Types.Count,
                Assembly = assembly, Namespace = ns, Name = name, Flags = 1 };
            type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type); Model.Types = Model.Types.Append(type).ToArray();
            ((Dictionary<string, TypeDef>)Get(Model, "_typesByName"))[type.ReflectionName] = type;
            return type;
        }
        private MethodDef DefineMethod(TypeDef owner, string name, TypeSig result, TypeSig[] parameters, ushort flags)
        {
            int index = methods.Count;
            var method = new MethodDef { Index = index, Token = 0x06000001U + (uint)index,
                DeclaringType = owner, Name = name, ReturnType = result, Flags = flags,
                Slot = (flags & MethodDef.Virtual) != 0 ? (ushort)index : MethodDef.InvalidSlot,
                Parameters = parameters.Select((type, i) => new ParamDef { Index = i, Position = i, Name = "arg" + i, Type = type }).ToArray() };
            methods.Add(method); owner.Methods = owner.Methods.Append(method).ToArray(); Model.Methods = methods.ToArray();
            return method;
        }
        private static void Link(Block source, params Block[] targets)
        {
            source.Succs.AddRange(targets); foreach (Block target in targets) target.Preds.Add(source);
        }
        public Node Constant(long value) { Node node = Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node; }
        public Node Node(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
        }
        public void Reindex()
        {
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++)
                {
                    Node node = block.Nodes[i]; Positions[node] = i; node.Addr = block.Start + (ulong)i * 4;
                    if (node.Op == Op.Load && node.Type == VT.I64) Image.Instruction(node.Addr, 0xF9400000);
                }
        }
        public void Select(Block block) { Set(Builder, "_cur", Output[block.Id]); Set(Builder, "_block", block); }
        public object? ElementClass() => Invoke(Builder, ReadClassData, ElementRead);
        public HExpr TranslateIsInst()
        {
            object meaning = ElementClass() ?? throw new InvalidOperationException("runtime element class was not proved");
            Check(meaning.GetType().Name == "SRuntimeArrayElementClass", "a dynamic element descriptor must never become a fixed SKlass");
            Meanings[ElementRead] = meaning;
            Invoke(Builder, EmitRuntimeHelper, CastCall, IsInstance, false);
            return Output[2].Statements.OfType<HAssign>().Single().Value;
        }
        public string NativeShape() => string.Join("|", Function.Blocks.Select(block =>
            block.Id + ">" + string.Join(",", block.Succs.Select(b => b.Id)) + ":" + string.Join(";", block.Nodes.Select(node =>
                $"{node.Id}/{node.Op}/{node.Type}/{node.Dead}/{node.Addr}/{node.Imm}/" + string.Join(",", node.In.Select(n => n.Id))))));
        public void ReplaceArrayType(TypeSig type)
        {
            ArrayOrigin.Type = type; SavedArray.Type = type; SavedArray.Variable.Type = type;
            ((HLocal)Get(Meanings[Array]!, "Expr")).Type = type;
        }
        public void Between(Op op)
        {
            Node node = Node(TypeBlock, op, VT.None);
            TypeBlock.Nodes.Remove(node); TypeBlock.Nodes.Insert(TypeBlock.Nodes.IndexOf(CastCall), node); Reindex();
        }
        public MethodInfo EmitStore()
        {
            HExpr array = SavedArray, subject = SavedSubject;
            HConst zero = new(null, Object);
            HCompare Compare(HCompareOp op, HExpr left, HExpr right) => new(op, left, right) { Type = Boolean };
            Output[0].Statements.Add(new HBranch(Compare(HCompareOp.Ne, array, new HConst(null, ArrayType)), Output[1], Output[5]));
            // Reassign the inputs after both native loads. A correct translation uses the saved values;
            // it cannot reconstruct either expression from these now different arguments.
            Output[1].Statements.Add(new HAssign(new HArg(0) { Type = ArrayType }, new HArg(3) { Type = ArrayType }));
            Output[1].Statements.Add(new HAssign(new HArg(1) { Type = Object }, new HArg(4) { Type = Object }));
            Output[1].Statements.Add(new HBranch(Compare(HCompareOp.Eq, subject, zero), Output[3], Output[2]));
            HExpr cast = Output[2].Statements.OfType<HAssign>().Single().Target;
            Output[2].Statements.Add(new HBranch(Compare(HCompareOp.Ne, cast, zero), Output[3], Output[6]));
            HExpr index = new HArg(2) { Type = Int32 };
            Output[3].Statements.Add(new HBranch(Compare(HCompareOp.LtUn, index, new HArrayLength(array) { Type = Int32 }), Output[4], Output[7]));
            Output[4].Statements.Add(new HAssign(new HElement { Array = array, Index = index, Type = Object }, subject));
            Output[4].Statements.Add(new HReturn(subject));
            static HThrow Throw(MethodDef ctor) => new(new HNewObject { Constructor = ctor, Type = ctor.DeclaringType.Sig });
            Output[5].Statements.Add(Throw(NullConstructor));
            Output[6].Statements.Add(Throw(MismatchConstructor));
            Output[7].Statements.Add(Throw(BoundsConstructor));

            var emitter = new AssemblyEmitter(Model); emitter.Build();
            // The framework model supplies real API identities; only the fixture assembly is written.
            // Its references resolve to this process's real runtime, not to placeholder framework bodies.
            AssemblyName runtimeCore = typeof(object).Assembly.GetName();
            emitter.Assemblies[Core].Name.PublicKeyToken = runtimeCore.GetPublicKeyToken();
            ModuleDefinition module = emitter.Assemblies[Assembly].MainModule;
            // Build may already have imported a scope from the unsigned in-memory core model.
            // Bind those existing scope objects too, before BodyEmitter imports further members.
            foreach (AssemblyNameReference reference in module.AssemblyReferences.Where(r => r.Name == Core.Name))
                reference.PublicKeyToken = runtimeCore.GetPublicKeyToken();
            (TypeSig Type, MetadataType Metadata)[] primitives =
            [
                (Model.Sigs.Primitive(Il2CppTypeEnum.Void), MetadataType.Void),
                (Boolean, MetadataType.Boolean), (Int32, MetadataType.Int32), (Object, MetadataType.Object)
            ];
            foreach (var primitive in primitives)
            {
                TypeReference imported = emitter.Import(module, primitive.Type);
                Check(imported.MetadataType == primitive.Metadata &&
                    imported.Scope is AssemblyNameReference scope && scope.FullName == runtimeCore.FullName,
                    "fixture primitive signatures retain built-in element types and the real runtime core identity");
            }
            using var coreLibrary = EmissionCoreLibrary.Attach(Model, emitter);
            string? emissionIssue = new BodyEmitter(emitter, Model).Emit(Method, Hir);
            Check(emissionIssue == null, "production BodyEmitter must support the recovered expression: " + emissionIssue);
            var instructions = emitter[Method].Body.Instructions;
            string[] calls = instructions.Where(i => i.OpCode.Code is Code.Call or Code.Callvirt)
                .Select(i => ((MethodReference)i.Operand).DeclaringType.FullName + "::" + ((MethodReference)i.Operand).Name).ToArray();
            Check(calls.SequenceEqual(new[] { "System.Object::GetType", "System.Type::GetElementType", "System.Type::IsInstanceOfType" }),
                "the type test emits only the three actual runtime APIs, once each");
            Check(instructions.Count(i => i.OpCode.Code == Code.Callvirt && i.Operand is MethodReference { Name: "GetElementType" or "IsInstanceOfType" }) == 2,
                "runtime Type methods must dispatch virtually");
            Check(instructions.Count(i => i.OpCode.Code is Code.Stelem_Any or Code.Stelem_Ref) == 1,
                "there is one original array store, no compatibility probe store");
            Check(instructions.Where(i => i.OpCode.Code is Code.Call or Code.Callvirt or Code.Newobj)
                .Select(i => (MethodReference)i.Operand).All(member =>
                    member.DeclaringType.Scope is AssemblyNameReference scope && scope.FullName == runtimeCore.FullName),
                "all runtime APIs and exception constructors bind to the real core assembly");
            using var stream = new MemoryStream(); emitter.Assemblies[Assembly].Write(stream);
            return System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.ArrayStore", true)!.GetMethod("Store")!;
        }
    }

    private static void ShapeAndRuntime()
    {
        var f = new Fixture(); string before = f.NativeShape();
        HExpr result = f.TranslateIsInst();
        Check(result is HSelect { Condition: HCall { Method.Name: "IsInstanceOfType", Virtual: true, This: HCall
                { Method.Name: "GetElementType", Virtual: true, This: HCall { Method.Name: "GetType" } } },
                WhenTrue: HLocal selected, WhenFalse: HConst { Value: null } } &&
            ReferenceEquals(selected.Variable, f.SavedSubject.Variable),
            "the production expression keeps the exact subject or returns null");
        Check(before == f.NativeShape(), "classification and helper emission preserve all native nodes, guards and edges");
        Check(f.Hir.Problems.Count == 0 && f.Hir.SiteProblems.Count == 0, "proved dynamic type test needs no diagnostic marker");
        Check(f.Output[2].Statements.Count == 1 && f.Output[2].Statements[0].Address == f.CastCall.Addr,
            "the dynamic test is emitted at the original IsInst position");
        cases.Add("original_dynamic_IsInst_native_shape");
        MethodInfo store = f.EmitStore();
        object? Run(object[]? array, object? value, int index, object[]? replacement = null, object? replacementValue = null)
        {
            try { return store.Invoke(null, [array, value, index, replacement ?? new object[1], replacementValue]); }
            catch (TargetInvocationException exception) when (exception.InnerException != null) { throw exception.InnerException; }
        }
        void Accept(string name, object[] array, object? value)
        {
            Check(ReferenceEquals(Run(array, value, 0), value) && ReferenceEquals(array[0], value), name + " preserves identity and writes the saved value");
            cases.Add(name);
        }
        void Throws<T>(string name, object[]? array, object? value, int index) where T : Exception
        {
            object?[]? snapshot = array?.ToArray();
            Exception? failure = null;
            try { Run(array, value, index); } catch (Exception exception) { failure = exception; }
            Check(failure?.GetType() == typeof(T), name + " has the original first exception: " + failure?.GetType().Name);
            Check(array == null || array.Select((value, i) => ReferenceEquals(value, snapshot![i])).All(v => v),
                name + " does not mutate the array before failure");
            cases.Add(name);
        }
        Accept("object_array", new object[1], new object());
        Accept("covariant_string_array", new string[1], "saved");
        Accept("interface_array", new IComparable[1], "comparable");
        Accept("boxed_value_in_interface_array", new IComparable[1], 7);
        Accept("null_value_bypasses_type_check", new string[1], null);
        Throws<ArrayTypeMismatchException>("covariant_incompatible", new string[1], new object(), 0);
        Throws<ArrayTypeMismatchException>("interface_incompatible", new IComparable[1], new object(), 0);
        Throws<ArrayTypeMismatchException>("type_error_before_positive_bounds", new string[1], new object(), 4);
        Throws<ArrayTypeMismatchException>("type_error_before_negative_bounds", new string[1], new object(), -1);
        Throws<IndexOutOfRangeException>("compatible_value_out_of_bounds", new string[1], "ok", 4);
        Throws<IndexOutOfRangeException>("null_value_out_of_bounds", new string[1], null, 4);
        Throws<NullReferenceException>("null_array_before_type_and_bounds", null, new object(), -1);
        object[] original = new string[1], replacement = new object[1];
        object saved = "saved", replaced = new object();
        Check(ReferenceEquals(Run(original, saved, 0, replacement, replaced), saved) &&
            ReferenceEquals(original[0], saved) && replacement[0] == null, "array and value snapshots survive input reassignment");
        cases.Add("saved_receiver_and_subject_not_reevaluated");
    }

    private static void RejectDescriptor(string name, Action<Fixture> change)
    {
        var f = new Fixture(); change(f);
        string before = f.NativeShape();
        Check(f.ElementClass() == null, name + " must not interpret an unproved descriptor");
        Check(before == f.NativeShape() && f.Output[2].Statements.Count == 0, name + " must leave native evidence intact");
        cases.Add(name);
    }
    private static void RejectUse(string name, Action<Fixture> change)
    {
        var f = new Fixture();
        f.Meanings[f.ElementRead] = f.ElementClass() ?? throw new InvalidOperationException("fixture descriptor must initially be valid");
        change(f); string before = f.NativeShape();
        Check(Invoke(f.Builder, TestRuntimeArrayInstance, f.CastCall, f.Subject, f.ElementRead) == null,
            name + " must retain unsupported semantics instead of moving or re-reading a value");
        Check(before == f.NativeShape() && f.Output[2].Statements.Count == 0, name + " must not emit partial replacement code");
        cases.Add(name);
    }

    private static void CheckFieldOwnerClr(Fixture f, HVar phi, HField first, HField second, HField selected)
    {
        f.Method.ReturnType = f.Int32;
        f.Method.Parameters = new[]
        {
            new ParamDef { Index = 0, Position = 0, Name = "first", Type = f.Owner.Sig },
            new ParamDef { Index = 1, Position = 1, Name = "second", Type = f.Owner.Sig },
            new ParamDef { Index = 2, Position = 2, Name = "chooseFirst", Type = f.Boolean }
        };
        var entry = new HBlock { Id = 20 };
        var left = new HBlock { Id = 21 };
        var right = new HBlock { Id = 22 };
        var end = new HBlock { Id = 23 };
        entry.Statements.Add(new HBranch(new HArg(2) { Type = f.Boolean }, left, right));
        void Edge(HBlock block, HBlock original, HField anchor, int argument, int replacement)
        {
            HLocal source = (HLocal)anchor.Object!;
            f.Hir.Locals.Add(source.Variable);
            block.Statements.Add(new HAssign(source, new HArg(argument) { Type = f.Owner.Sig }));
            block.Statements.AddRange(original.Statements.OfType<HAssign>().Where(assign =>
                assign.Target is HLocal local && (ReferenceEquals(local.Variable, phi) ||
                    local.Variable.Name.StartsWith("fieldOwner", StringComparison.Ordinal))));
            block.Statements.Add(new HAssign(source, new HArg(replacement) { Type = f.Owner.Sig }));
            block.Statements.Add(new HJump(end));
        }
        Edge(left, f.Output[f.ValueBlock.Id], first, 0, 1);
        Edge(right, f.Output[f.TypeBlock.Id], second, 1, 0);
        end.Statements.Add(new HAssign(selected, new HConst(123, f.Int32)));
        end.Statements.Add(new HReturn(new HConst(123, f.Int32)));
        f.Hir.Locals.Add(phi);
        f.Hir.Blocks.Clear();
        f.Hir.Blocks.AddRange(new[] { entry, left, right, end });
        var emitter = new AssemblyEmitter(f.Model);
        emitter.Build();
        AssemblyName runtime = typeof(object).Assembly.GetName();
        emitter.Assemblies[f.Core].Name.PublicKeyToken = runtime.GetPublicKeyToken();
        ModuleDefinition module = emitter.Assemblies[f.Assembly].MainModule;
        foreach (AssemblyNameReference scope in module.AssemblyReferences.Where(scope => scope.Name == f.Core.Name))
            scope.PublicKeyToken = runtime.GetPublicKeyToken();
        using var core = EmissionCoreLibrary.Attach(f.Model, emitter);
        string? refusal = new BodyEmitter(emitter, f.Model).Emit(f.Method, f.Hir);
        Check(refusal == null, "captured owner field access must emit: " + refusal);
        var instructions = emitter[f.Method].Body.Instructions;
        Check(instructions.Count(i => i.OpCode.Code == Code.Stfld &&
            i.Operand is FieldReference { Name: "state" }) == 1 &&
            instructions.All(i => i.OpCode.Code is not (Code.Add or Code.Sub)),
            "AutoLayout state access uses exact stfld, with no native object byte arithmetic");
        using var stream = new MemoryStream();
        emitter.Assemblies[f.Assembly].Write(stream);
        Type type = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.ArrayStore", true)!;
        Check(type.IsAutoLayout, "the executed owner fixture must actually have AutoLayout");
        MethodInfo method = type.GetMethod("Store")!;
        FieldInfo state = type.GetField("state", Instance)!;
        FieldInfo current = type.GetField("current", Instance)!;
        object New(int value, object marker)
        {
            object owner = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
            state.SetValue(owner, value);
            current.SetValue(owner, marker);
            return owner;
        }
        foreach (bool chooseFirst in new[] { true, false })
        {
            object marker = new();
            object firstOwner = New(10, marker), secondOwner = New(20, marker);
            method.Invoke(null, new[] { firstOwner, secondOwner, (object)chooseFirst });
            Check((int)state.GetValue(firstOwner)! == (chooseFirst ? 123 : 10) &&
                (int)state.GetValue(secondOwner)! == (chooseFirst ? 20 : 123),
                "each branch writes only its captured original owner after the source local changes");
            Check(ReferenceEquals(current.GetValue(firstOwner), marker) &&
                ReferenceEquals(current.GetValue(secondOwner), marker),
                "neighboring managed reference fields remain unchanged");
            object live = New(7, marker);
            method.Invoke(null, chooseFirst ? new object?[] { live, null, true } : new object?[] { null, live, false });
            Check((int)state.GetValue(live)! == 123, "the unselected null path is never evaluated");
            bool threw = false;
            try { method.Invoke(null, chooseFirst ? new object?[] { null, live, true } : new object?[] { live, null, false }); }
            catch (TargetInvocationException ex) when (ex.InnerException is NullReferenceException) { threw = true; }
            Check(threw, "a selected null owner retains the original null failure");
        }
    }

    private static void EnclosingFieldCases()
    {
        object? Place(long offset, int size = 4, bool indexed = false, bool overlap = false,
            bool wrongOwner = false, bool partialOrigin = false, bool ordinary = true, bool wrapped = false)
        {
            var f = new Fixture();
            var state = new FieldDef { Name = "state", DeclaringType = f.Owner, Type = f.Int32, Offset = 16 };
            var current = new FieldDef { Name = "current", DeclaringType = f.Owner, Type = f.Object, Offset = 24 };
            f.Owner.Fields = overlap
                ? [state, current, new FieldDef { Name = "overlap", DeclaringType = f.Owner, Type = f.Int32, Offset = 16 }]
                : [state, current];
            HExpr owner = new HLocal(new HVar { Name = "savedOwner", Type = wrongOwner ? f.TypeType.Sig : f.Owner.Sig })
                { Type = wrongOwner ? f.TypeType.Sig : f.Owner.Sig };
            var field = new HField { Object = owner, Field = current, DeclaringType = f.Owner.Sig,
                Type = partialOrigin ? f.Int32 : f.Object };
            HExpr pointer = new HAddressOf(field) { Type = f.Model.Sigs.ByRef(f.Object) };
            if (wrapped)
            {
                var bytes = new HBinary(HBinaryOp.Add, pointer, new HConst(offset, f.Model.Sigs.Primitive(Il2CppTypeEnum.I)))
                    { Type = pointer.Type };
                pointer = new HAddressOf(new HDeref(bytes) { Type = f.Object }) { Type = pointer.Type };
                offset = 0;
            }
            Type addressParts = typeof(HirBuilder).GetNestedType("AddressParts", BindingFlags.NonPublic)!;
            object parts = Activator.CreateInstance(addressParts,
                [null, null, offset, indexed ? f.Constant(1) : null, indexed ? 4L : 0L])!;
            Node value = f.Constant(3); value.Type = VT.I32;
            Node operation = f.Node(f.StoreBlock, ordinary ? Op.Store : Op.Call, VT.None, f.Array, value);
            operation.Addr = 0x1400; f.Image.Instruction(operation.Addr, 0xB9000000);
            return Invoke(f.Builder, BuilderMethod("EnclosingReferenceFieldPlace", addressParts,
                typeof(HExpr), typeof(TypeSig), typeof(int), typeof(Node)),
                parts, pointer, f.Object, size, operation);
        }
        object? exact = Place(-8);
        Check(Place(-8, wrapped: true)?.GetType().Name == "PLocation", "the original &*(field-address plus offset) retains containing-object provenance");
        Check(Place(-7, wrapped: true) == null, "wrapping cannot authorize a partial field");
        Check(exact?.GetType().Name == "PLocation", "exact original containing-object field must resolve");
        HExpr selected = (HExpr)exact!.GetType().GetProperty("Location")!.GetValue(exact)!;
        Check(selected is HField { Field.Name: "state", Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } },
            "the selected target is the original whole state field, never a reference byte view");
        Check(Place(-7) == null, "partial neighboring field must remain unsupported");
        Check(Place(-8, size: 8) == null, "a widened write may not cross the exact field");
        Check(Place(-16) == null, "object header is not field storage");
        Check(Place(64) == null, "outside known object extent must reject");
        Check(Place(-8, indexed: true) == null, "dynamic index cannot borrow neighboring storage");
        Check(Place(-8, overlap: true) == null, "overlapping field ambiguity must reject");
        Check(Place(-8, wrongOwner: true) == null, "unrelated owner cannot supply this layout");
        Check(Place(-8, partialOrigin: true) == null, "origin field type identity must match");
        Check(Place(-8, ordinary: false) == null, "non-memory operation cannot prove a native access");
        object? Merged(string mode = "")
        {
            var f = new Fixture();
            var state = new FieldDef { Name = "state", DeclaringType = f.Owner, Type = f.Int32, Offset = 16 };
            var currentField = new FieldDef { Name = "current", DeclaringType = f.Owner, Type = f.Object, Offset = 24 };
            f.Owner.Fields = [state, currentField];
            TypeSig reference = f.Model.Sigs.ByRef(f.Object);
            var variable = new HVar { Name = "selectedAddress", Type = reference, AddressTaken = mode == "address-taken" };
            var pointer = new HLocal(variable) { Type = reference };
            var phi = f.Function.NewNode(Op.Phi, VT.I64, f.BoundsBlock, f.Array, f.Subject);
            f.BoundsBlock.Phis.Add(phi);
            ((IDictionary)Get(f.Builder, "_phiOfVar"))[variable] = phi;
            ((IDictionary)Get(f.Builder, "_phiVar"))[phi] = variable;
            ((IDictionary)Get(f.Builder, "_scalarMemoryPhis"))[phi] = f.Object;
            f.Meanings[phi] = Meaning("SVal", pointer);
            HField Incoming(string name) => new() { Object = new HLocal(new HVar { Name = name, Type = f.Owner.Sig }) { Type = f.Owner.Sig },
                Field = currentField, DeclaringType = f.Owner.Sig, Type = f.Object };
            f.Meanings[f.Array] = Meaning("SRef", Incoming("firstOwner"), f.Object);
            f.Meanings[f.Subject] = Meaning("SRef", Incoming("secondOwner"), f.Object);
            foreach (Block pred in f.BoundsBlock.Preds)
                ((IDictionary)Get(f.Builder, "_hblock"))[pred] = f.Output[pred.Id];
            var firstField = Incoming("firstOwner");
            var secondField = Incoming("secondOwner");
            f.Meanings[f.Array] = Meaning("SRef", firstField, f.Object);
            f.Meanings[f.Subject] = Meaning("SRef", secondField, f.Object);
            f.Output[f.ValueBlock.Id].Statements.Add(new HAssign(pointer, new HAddressOf(firstField) { Type = reference }));
            f.Output[f.TypeBlock.Id].Statements.Add(new HAssign(pointer, new HAddressOf(secondField) { Type = reference }));
            if (mode == "missing-definition") f.Output[f.TypeBlock.Id].Statements.RemoveAt(f.Output[f.TypeBlock.Id].Statements.Count - 1);

            if (mode == "ordinary") ((IDictionary)Get(f.Builder, "_scalarMemoryPhis")).Remove(phi);
            if (mode == "missing") f.Meanings.Remove(f.Subject);
            if (mode == "self") phi.In[1] = phi;
            if (mode == "unowned") ((IDictionary)Get(f.Builder, "_phiOfVar")).Remove(variable);
            if (mode == "shape") f.BoundsBlock.Preds.RemoveAt(0);
            if (mode == "overlap") f.Owner.Fields = [state, currentField,
                new FieldDef { Name = "overlap", DeclaringType = f.Owner, Type = f.Int32, Offset = 16 }];
            if (mode == "wrong-branch")
                f.Meanings[f.Subject] = Meaning("SRef", new HField { Object = new HArg(0) { Type = f.TypeType.Sig },
                    Field = currentField, DeclaringType = f.Owner.Sig, Type = f.Object }, f.Object);
            if (mode == "extra-definition") f.Output[0].Statements.Add(new HAssign(pointer, new HAddressOf(firstField) { Type = reference }));
            if (mode == "query") Set(f.Builder, "_peeking", 1);
            Node operation = f.Node(f.StoreBlock, Op.Store, VT.None, f.Array, f.Constant(3));
            operation.In[1].Type = VT.I32; operation.Addr = 0x1400; f.Image.Instruction(operation.Addr, 0xB9000000);
            object? result = Invoke(f.Builder, BuilderMethod("MergedInstanceFieldReferencePlace",
                typeof(HLocal), typeof(long), typeof(TypeSig), typeof(int), typeof(Node)),
                pointer, -8L, f.Object, 4, operation);
            if (mode.StartsWith("cache-", StringComparison.Ordinal) && result != null)
            {
                var capturedCopies = f.Output.SelectMany(block => block.Statements).OfType<HAssign>().Where(assign =>
                    assign.Target is HLocal local && local.Variable.Name.StartsWith("fieldOwner", StringComparison.Ordinal)).ToArray();
                HLocal heldOwner = (HLocal)capturedCopies[0].Target;
                if (mode == "cache-removed")
                {
                    f.Output[f.ValueBlock.Id].Statements.Remove(capturedCopies[0]);
                    f.Output[f.ValueBlock.Id].Statements.RemoveAll(stmt =>
                        stmt is not HAssign { Target: HLocal targetLocal } ||
                        !ReferenceEquals(targetLocal.Variable, variable));
                }
                if (mode == "cache-extra") f.Output[0].Statements.Add(new HAssign(heldOwner, new HConst(null, f.Owner.Sig)));
                if (mode == "cache-alias") heldOwner.Variable.AddressTaken = true;
                if (mode == "cache-value") capturedCopies[0].Value = new HConst(null, f.Owner.Sig);
                int beforeCopies = f.Output.Sum(block => block.Statements.Count);
                result = Invoke(f.Builder, BuilderMethod("MergedInstanceFieldReferencePlace",
                    typeof(HLocal), typeof(long), typeof(TypeSig), typeof(int), typeof(Node)),
                    pointer, -8L, f.Object, 4, operation);
                Check(f.Output.Sum(block => block.Statements.Count) == beforeCopies,
                    "cached validation never inserts more statements, even when the cache was invalidated");
                if (mode == "cache-repeat") Check(result?.GetType().Name == "PLocation", "unchanged cached owner can be reused exactly once per edge");
            }
            if (mode.Length == 0 && result != null)
            {
                HExpr location = (HExpr)result.GetType().GetProperty("Location")!.GetValue(result)!;
                Check(location is HField { Field.Name: "state", Object: HLocal captured } &&
                    !ReferenceEquals(captured.Variable, variable) && captured.Type?.Key == f.Owner.Sig.Key,
                    "AutoLayout objects must use a captured owner and the exact target field, never native byref arithmetic");
                Check(f.Output.SelectMany(block => block.Statements).OfType<HAssign>().Count(assign =>
                    assign.Target is HLocal local && local.Variable.Name.StartsWith("fieldOwner", StringComparison.Ordinal)) == 2,
                    "both original edges capture only their original object reference");
                CheckFieldOwnerClr(f, variable, firstField, secondField, (HField)location);

            }
            return result;
        }
        Check(Merged()?.GetType().Name == "PLocation", "all original incoming field addresses prove the exact displaced field");
        Check(Merged("cache-repeat")?.GetType().Name == "PLocation", "cached owner reuses exact saved branches");
        Check(Merged("ordinary")?.GetType().Name == "PLocation", "ordinary owned phi retains exact all-edge field provenance without specialized planner membership");
        foreach (string rejected in new[] { "query", "cache-removed", "cache-extra", "cache-alias", "cache-value", "extra-definition", "missing-definition", "missing", "self", "address-taken", "unowned", "shape", "overlap", "wrong-branch" })
            Check(Merged(rejected) == null, "merged field proof rejects " + rejected);
        Console.WriteLine(JsonSerializer.Serialize(new { group = "enclosing-fields", assertions,
            scope = "exact containing-object field proof and rejection boundaries; no game/native runtime executed" }));
    }

    private static void Main(string[] args)
    {
        if (args is ["--group", "enclosing-fields"]) { EnclosingFieldCases(); return; }
        if (args.Length != 0) throw new ArgumentException("Expected no arguments or --group enclosing-fields");
        ShapeAndRuntime();
        var callSubject = new Fixture(callSubject: true);
        HExpr selectedCall = callSubject.TranslateIsInst();
        Check(selectedCall is HSelect { WhenTrue: HLocal selected } &&
            ReferenceEquals(selected.Variable, callSubject.SavedSubject.Variable),
            "runtime type test reuses the exact production FinishCall reference capture");
        Check(callSubject.Output[1].Statements.OfType<HAssign>().Count(a => a.Value is HCall) == 1,
            "the original factory executes once before the type test");
        cases.Add("saved_call_subject_identity");
        var changedCall = new Fixture(callSubject: true);
        changedCall.Meanings[changedCall.ElementRead] = changedCall.ElementClass()!;
        ((HAssign)changedCall.Output[1].Statements[0]).Value = changedCall.SubjectOrigin;
        Check(Invoke(changedCall.Builder, TestRuntimeArrayInstance, changedCall.CastCall, changedCall.Subject, changedCall.ElementRead) == null,
            "a call-result capture whose producer expression changed must be rejected");
        var repeatedCall = new Fixture(callSubject: true);
        repeatedCall.Meanings[repeatedCall.ElementRead] = repeatedCall.ElementClass()!;
        repeatedCall.Output[1].Statements.Add(new HAssign(repeatedCall.SavedSubject, repeatedCall.SubjectOrigin));
        Check(Invoke(repeatedCall.Builder, TestRuntimeArrayInstance, repeatedCall.CastCall, repeatedCall.Subject, repeatedCall.ElementRead) == null,
            "a call-result capture written again must be rejected");
        var missingCall = new Fixture(callSubject: true);
        missingCall.Meanings[missingCall.ElementRead] = missingCall.ElementClass()!;
        ((IDictionary)Get(missingCall.Builder, "_capturedValues")).Remove(missingCall.Subject);
        Check(Invoke(missingCall.Builder, TestRuntimeArrayInstance, missingCall.CastCall, missingCall.Subject, missingCall.ElementRead) == null,
            "a call-result local without exact capture provenance must be rejected");
        RejectDescriptor("no_native_array_null_guard", f => f.ArrayGuard.In = [f.Constant(1)]);
        RejectDescriptor("wrong_header_owner", f => f.ClassRead.In = [f.Subject]);
        RejectDescriptor("nonzero_header_offset", f => f.ClassRead.In =
            [f.Function.NewNode(Op.Add, VT.I64, f.TypeBlock, f.Array, f.Constant(8))]);
        RejectDescriptor("wrong_element_field_offset", f => f.ElementRead.In =
            [f.Function.NewNode(Op.Add, VT.I64, f.TypeBlock, f.ClassRead, f.Constant(f.Analysis.Klass.ElementClass + 8))]);
        RejectDescriptor("partial_element_pointer", f => f.ElementRead.Type = VT.I32);
        RejectDescriptor("acquire_element_read", f => f.Image.Instruction(f.ElementRead.Addr, 0xC8DFFC00));
        RejectDescriptor("acquire_header_read", f => f.Image.Instruction(f.ClassRead.Addr, 0xC8DFFC00));
        RejectDescriptor("acquire_array_read", f => f.Image.Instruction(f.Array.Addr, 0xC8DFFC00));
        RejectDescriptor("dead_array_read", f => f.Array.Dead = true);
        RejectDescriptor("dead_header_read", f => f.ClassRead.Dead = true);
        RejectDescriptor("array_not_captured", f => ((IDictionary)Get(f.Builder, "_capturedValues")).Remove(f.Array));
        RejectDescriptor("array_capture_address_taken", f => f.SavedArray.Variable.AddressTaken = true);
        RejectDescriptor("array_capture_written_again", f => f.Output[1].Statements.Add(new HAssign(f.SavedArray, f.ArrayOrigin)));
        RejectDescriptor("array_capture_origin_changed", f => ((HAssign)f.Output[0].Statements[0]).Value =
            new HArg(3) { Type = f.ArrayType });
        RejectDescriptor("array_semantic_cache_replaced", f => f.Meanings[f.Array] = Meaning("SVal", f.ArrayOrigin));
        RejectDescriptor("held_array", f => ((IDictionary)Get(f.Builder, "_heldProblems"))[f.Array] = new List<string> { "unresolved array" });
        RejectDescriptor("value_element_array", f => f.ReplaceArrayType(f.Model.Sigs.SzArray(f.Int32)));
        RejectDescriptor("multidimensional_array", f => f.ReplaceArrayType(new ArraySig(f.Object, 2)));
        RejectDescriptor("open_generic_element", f => f.ReplaceArrayType(f.Model.Sigs.SzArray(
            new GenericParamSig(new GenericParam { Index = 0, Name = "T", Flags = GenericParam.ReferenceTypeConstraint }))));
        RejectDescriptor("missing_runtime_api", f => f.TypeType.Methods = [f.GetElementMethod]);
        RejectDescriptor("ambiguous_runtime_api", f => f.TypeType.Methods = [f.GetElementMethod, f.IsInstanceMethod, f.IsInstanceMethod]);
        RejectDescriptor("static_instance_test", f => f.IsInstanceMethod.Flags |= MethodDef.Static);
        RejectDescriptor("nonvirtual_element_type", f => f.GetElementMethod.Flags &= unchecked((ushort)~MethodDef.Virtual));
        RejectDescriptor("wrong_instance_test_return", f => f.IsInstanceMethod.ReturnType = f.Object);
        RejectDescriptor("unrelated_core_type", f => f.TypeType.Assembly = f.Assembly);
        RejectUse("descriptor_became_dead", f => f.ElementRead.Dead = true);
        RejectUse("descriptor_owner_changed", f => f.ClassRead.In = [f.Subject]);
        RejectUse("array_guard_removed_after_classification", f => f.ArrayGuard.In = [f.Constant(1)]);
        RejectUse("array_type_changed_after_classification", f => f.ReplaceArrayType(f.Object));
        RejectUse("subject_not_captured", f => ((IDictionary)Get(f.Builder, "_capturedValues")).Remove(f.Subject));
        RejectUse("subject_capture_address_taken", f => f.SavedSubject.Variable.AddressTaken = true);
        RejectUse("subject_written_again", f => f.Output[1].Statements.Add(new HAssign(f.SavedSubject, f.SubjectOrigin)));
        RejectUse("acquire_subject_read", f => f.Image.Instruction(f.Subject.Addr, 0xC8DFFC00));
        RejectUse("intervening_call", f => f.Between(Op.Call));
        RejectUse("intervening_store", f => f.Between(Op.Store));
        RejectUse("intervening_load", f => f.Between(Op.Load));
        RejectUse("intervening_branch", f => f.Between(Op.Branch));
        Console.WriteLine(JsonSerializer.Serialize(new { passed = true, assertions, cases,
            scope = "production dynamic element-class recognizer and BodyEmitter; actual CLR covariance/interfaces/null/capture identity/first-exception behavior",
            limits = "boundary fixture, not a full native method recovery or Unity compile; ordinary captured ARM64 reference SZ arrays only" }));
    }
}
