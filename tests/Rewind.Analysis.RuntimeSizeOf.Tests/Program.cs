using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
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
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static void Check(bool condition, string reason)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(reason);
    }
    private static object? Invoke(object target, string method, params object?[] args) =>
        target.GetType().GetMethod(method, All)!.Invoke(target, args);
    private static object Get(object target, string field) => target.GetType().GetField(field, All)!.GetValue(target)!;
    private static void Set(object target, string field, object value) => target.GetType().GetField(field, All)!.SetValue(target, value);
    private static object Sem(string name, params object?[] args) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name)!, All, null, args, null)!;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private static int StackSlotOffset(KlassLayout layout) => layout.StackSlotSize;

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Instruction(ulong address, uint word) =>
            BitConverter.GetBytes(word).CopyTo(Memory, (int)(address - MemoryBase));
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner, Payload, Pair, Empty;
        public readonly MethodDef Method;
        public readonly ProgramAnalysis Analysis;
        public readonly TypeSig? OwnType, OwnMethod;
        public Fixture(bool classGeneric = false, bool methodGeneric = false, int version = 3900)
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], version / 100, version]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, version]);
            Model = new Il2CppModel(Image, metadata, binary);
            string name = "RuntimeSizeFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
            TypeDef Type(int index, string typeName, bool value = false)
            {
                var type = new TypeDef { Index = index, Token = 0x02000001U + (uint)index,
                    Assembly = Assembly, Namespace = "Fixture", Name = typeName, IsValueType = value,
                    Flags = 1 | TypeDef.Sealed | (value ? TypeDef.SequentialLayout : 0) };
                type.Sig = Model.Sigs.TypeDef(type); Assembly.Types.Add(type); return type;
            }
            Owner = Type(0, classGeneric ? "Sizes`1" : "Sizes");
            Payload = Type(1, "Payload`1", true); Pair = Type(2, "Pair", true); Empty = Type(3, "Empty", true);
            if (classGeneric)
            {
                var parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Owner };
                Owner.GenericParameters = [parameter]; OwnType = Model.Sigs.GenericParam(parameter);
            }
            var payloadParameter = new GenericParam { Index = 2, Position = 0, Name = "P", OwnerType = Payload };
            Payload.GenericParameters = [payloadParameter];
            FieldDef Field(TypeDef owner, int index, string fieldName, TypeSig type, int offset) =>
                new() { Index = index, Token = 0x04000001U + (uint)index, DeclaringType = owner,
                    Name = fieldName, Type = type, Offset = offset, Attrs = 6 };
            Payload.Fields = [Field(Payload, 0, "Value", Model.Sigs.GenericParam(payloadParameter), 16)];
            Pair.Fields = [Field(Pair, 1, "First", Primitive(Il2CppTypeEnum.I4), 16),
                Field(Pair, 2, "Second", Primitive(Il2CppTypeEnum.I8), 24)];
            Method = new MethodDef { Index = 0, Token = 0x06000001, DeclaringType = Owner, Name = "Read",
                Address = 0x1000, ReturnType = Primitive(Il2CppTypeEnum.U4), Flags = 6 | MethodDef.Static,
                ImplFlags = 8, Slot = MethodDef.InvalidSlot };
            if (methodGeneric)
            {
                var parameter = new GenericParam { Index = 1, Position = 0, Name = "U", OwnerMethod = Method,
                    IsMethodParameter = true };
                Method.GenericParameters = [parameter]; OwnMethod = Model.Sigs.GenericParam(parameter);
            }
            Owner.Methods = [Method]; Model.Assemblies = [Assembly]; Model.Types = Assembly.Types.ToArray();
            Model.Fields = Payload.Fields.Concat(Pair.Fields).ToArray(); Model.Methods = [Method];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        }
        public TypeSig Primitive(Il2CppTypeEnum kind) => Model.Sigs.Primitive(kind);
        public Type Build(Scene scene)
        {
            HExpr value = scene.Size() ?? throw new InvalidOperationException("The proved class load was not recognized");
            Check(value is HTypeExpr { Op: HTypeOp.SizeOf, Operand: null } size &&
                ReferenceEquals(size.Target, scene.Target), "The exact runtime type stays in symbolic sizeof");
            Check(value.Type is PrimitiveSig { Element: Il2CppTypeEnum.U4 }, "The size result is uint32");
            scene.Output.Statements.Add(new HReturn(value));
            Check(scene.Hir.Problems.Count == 0, "Known sizeof has no opaque metadata-load problem");
            var emitter = new AssemblyEmitter(Model);
            using var coreLibrary = EmissionCoreLibrary.Attach(Model, emitter);
            // Synthetic models have no core-library base definitions. Install their real CLR bases
            // before hierarchy and member signatures create constructed generic value-type tokens.
            void Stage(string name, params object[] arguments) =>
                typeof(AssemblyEmitter).GetMethod(name, All)!.Invoke(emitter, arguments);
            Stage("CreateAssemblies"); Stage("CreateTypeShells"); Stage("MarkPrimitives");
            foreach (TypeDef type in Model.Types)
                emitter[type].BaseType = emitter[type].Module.ImportReference(type.IsValueType ? typeof(ValueType) : typeof(object));
            foreach (TypeDef type in Model.Types) Stage("DefineHierarchy", type);
            foreach (TypeDef type in Model.Types) Stage("DefineMembers", type);
            foreach (TypeDef type in Model.Types) Stage("DefineOverrides", type);
            Stage("DefineAttributes");
            string? error = new BodyEmitter(emitter, Model).Emit(Method, scene.Hir);
            Check(error == null, "Production BodyEmitter failed for " + Method.FullName + ": " + error);
            Check(emitter[Method].Body.Instructions.Count(i => i.OpCode == OpCodes.Sizeof) == 1,
                "Exactly one CLR sizeof is emitted; no guessed native size constant");
            using var stream = new MemoryStream(); emitter.Assemblies[Assembly].Write(stream);
            return System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture." + Owner.Name, true)!;
        }
    }

    private sealed class Scene
    {
        public readonly Fixture Fixture;
        public readonly TypeSig Target;
        public readonly Function Function;
        public readonly Block Block;
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        public readonly HBlock Output = new() { Id = 0 };
        public readonly Node Klass, Load;
        private IDictionary Semantics => (IDictionary)Get(Builder, "_sem");
        public Scene(Fixture fixture, TypeSig target)
        {
            Fixture = fixture; Target = target;
            Function = new Function { Address = fixture.Method.Address, End = fixture.Method.Address + 0x40,
                Regs = RegisterModel.Arm64 };
            Block = new Block { Id = 0, Start = Function.Address, End = Function.End }; Function.Blocks.Add(Block);
            Klass = Add(Op.Param, VT.I64);
            Load = Add(Op.Load, VT.I32, Add(Op.Add, VT.I64, Klass, Constant(StackSlotOffset(fixture.Analysis.Klass))));
            Load.Addr = 0x1010;
            fixture.Image.Instruction(Load.Addr, 0xB9400000u | ((uint)Math.Max(0, StackSlotOffset(fixture.Analysis.Klass)) / 4 << 10));
            Add(Op.Return, VT.None);
            Builder = new HirBuilder(fixture.Analysis, new LiftedMethod { Function = Function, Method = fixture.Method,
                Abi = fixture.Analysis.Abi.For(fixture.Method, fixture.OwnType is { } c ? [c] : [],
                    fixture.OwnMethod is { } m ? [m] : []), Normalization = new NormalizeResult() });
            Hir = (HMethod)Get(Builder, "_h"); Hir.Blocks.Add(Output);
            Set(Builder, "_block", Block); Set(Builder, "_cur", Output);
            Seed(Klass, Sem("SKlass", target));
        }
        public Node Add(Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, Block, inputs); Block.Nodes.Add(node); return node;
        }
        public Node Constant(long value, VT type = VT.I64)
        {
            Node node = Function.NewNode(Op.Const, type, null); node.Imm = value; return node;
        }
        public void Seed(Node node, object value) => Semantics[node] = value;
        public HExpr? Size(Node? load = null)
        {
            object? meaning = Invoke(Builder, "ClassDataLoad", load ?? Load);
            return meaning?.GetType().Name == "SVal" ? (HExpr)Get(meaning, "Expr") : null;
        }
    }

    private static void RuntimeSizeOfClr()
    {
        foreach (var (kind, expected) in new (Il2CppTypeEnum, uint)[]
        {
            (Il2CppTypeEnum.Boolean, 1), (Il2CppTypeEnum.Char, 2), (Il2CppTypeEnum.I4, 4),
            (Il2CppTypeEnum.I8, 8), (Il2CppTypeEnum.R8, 8),
            (Il2CppTypeEnum.String, (uint)IntPtr.Size), (Il2CppTypeEnum.Object, (uint)IntPtr.Size),
        })
        {
            var f = new Fixture(); Type type = f.Build(new Scene(f, f.Primitive(kind)));
            Check((uint)type.GetMethod("Read")!.Invoke(null, null)! == expected, "Scalar/reference runtime size agrees with CLR");
        }
        foreach (string shape in new[] { "pair", "empty", "closed-payload", "class", "array" })
        {
            var f = new Fixture();
            TypeSig target = shape switch
            {
                "pair" => f.Pair.Sig, "empty" => f.Empty.Sig,
                "closed-payload" => f.Model.Sigs.GenericInst(f.Payload, [f.Primitive(Il2CppTypeEnum.I8)]),
                "class" => f.Owner.Sig, _ => f.Model.Sigs.SzArray(f.Primitive(Il2CppTypeEnum.I4)),
            };
            uint expected = shape == "pair" ? 16U : shape == "empty" ? 1U : shape == "closed-payload" ? 8U : (uint)IntPtr.Size;
            Type type = f.Build(new Scene(f, target));
            Check((uint)type.GetMethod("Read")!.Invoke(null, null)! == expected, "Closed value/reference sizes match their payload contract");
        }
        foreach (bool methodGeneric in new[] { false, true })
        {
            var f = new Fixture(classGeneric: !methodGeneric, methodGeneric: methodGeneric);
            Type type = f.Build(new Scene(f, methodGeneric ? f.OwnMethod! : f.OwnType!));
            foreach (var (argument, expected) in new (Type, uint)[]
            {
                (typeof(byte), 1), (typeof(int), 4), (typeof(long), 8), (typeof(decimal), 16),
                (typeof(string), (uint)IntPtr.Size), (typeof(object), (uint)IntPtr.Size),
            })
            {
                MethodInfo method = methodGeneric ? type.GetMethod("Read")!.MakeGenericMethod(argument)
                    : type.MakeGenericType(argument).GetMethod("Read")!;
                Check((uint)method.Invoke(null, null)! == expected, "Own generic sizeof is evaluated per actual instantiation");
            }
        }
        var nested = new Fixture(classGeneric: true);
        Type nestedType = nested.Build(new Scene(nested, nested.Model.Sigs.GenericInst(nested.Payload, [nested.OwnType!])));
        foreach (var (argument, expected) in new (Type, uint)[] { (typeof(int), 4), (typeof(long), 8), (typeof(string), (uint)IntPtr.Size) })
            Check((uint)nestedType.MakeGenericType(argument).GetMethod("Read")!.Invoke(null, null)! == expected,
                "sizeof(Payload<T>) keeps its owned generic argument");
    }

    private static void RuntimeSizeOfBoundaries()
    {
        foreach (int pointer in new[] { 4, 8 })
        {
            KlassLayout old = KlassLayout.For(2900, pointer), modern = KlassLayout.For(3900, pointer);
            Check(StackSlotOffset(old) == -1, "Old layout explicitly has no stack_slot_size");
            Check(StackSlotOffset(modern) == modern.InstanceSize + 4, "Modern size field follows instance_size");
            Check(modern.ElementSize == StackSlotOffset(modern) + 8, "Following fields retain actual_size padding");
        }
        {
            var f = new Fixture(methodGeneric: true); var s = new Scene(f, f.OwnMethod!);
            var abi = (Rewind.Analysis.Abi.MethodAbi)Get(s.Builder, "_abi");
            abi.UsesFullySharedRuntime = true;
            object? meaning = Invoke(s.Builder, "ClassDataLoad", s.Load);
            Check(meaning?.GetType().Name == "SRuntimeSize" &&
                ReferenceEquals(Get(meaning!, "Type"), f.OwnMethod),
                "Fully shared runtime sizes keep the semantics consumed by stack and memcpy recovery");
        }
        foreach (VT width in new[] { VT.I8, VT.I16, VT.I64, VT.F32 })
        {
            var f = new Fixture(); var s = new Scene(f, f.Primitive(Il2CppTypeEnum.I4)); s.Load.Type = width;
            Check(s.Size() == null, "Only an exact uint32 metadata load is sizeof");
        }
        foreach (string shape in new[] { "absent", "instance-size", "off-by-one", "index", "narrow-address",
            "narrow-inner", "runtime-object", "acquire", "invented-address", "wrong-native-width", "foreign-owner",
            "unaligned-instruction", "outside-function", "non-load", "post-index" })
        {
            var f = new Fixture(version: shape == "absent" ? 2900 : 3900);
            var s = new Scene(f, f.Primitive(Il2CppTypeEnum.I4));
            if (shape == "absent") s.Load.In[0] = s.Add(Op.Add, VT.I64, s.Klass, s.Constant(f.Analysis.Klass.InstanceSize + 4));
            if (shape == "instance-size") s.Load.In[0] = s.Add(Op.Add, VT.I64, s.Klass, s.Constant(f.Analysis.Klass.InstanceSize));
            if (shape == "off-by-one") s.Load.In[0] = s.Add(Op.Add, VT.I64, s.Klass, s.Constant(StackSlotOffset(f.Analysis.Klass) + 1));
            if (shape == "index")
            {
                Node index = s.Add(Op.Param, VT.I64); s.Seed(index, Sem("SVal", new HConst(1L, f.Primitive(Il2CppTypeEnum.I8))));
                s.Load.In[0] = s.Add(Op.Add, VT.I64, s.Load.In[0], index);
            }
            if (shape == "narrow-address") s.Load.In[0].Type = VT.I32;
            if (shape == "narrow-inner")
                s.Load.In[0] = s.Add(Op.Add, VT.I64, s.Add(Op.Add, VT.I32, s.Klass, s.Constant(4, VT.I32)),
                    s.Constant(StackSlotOffset(f.Analysis.Klass) - 4));
            if (shape == "runtime-object") s.Seed(s.Klass, Sem("SObjKlass", s.Klass));
            if (shape == "acquire") f.Image.Instruction(s.Load.Addr, 0x88DFFC00u); // LDAR W0,[X0]
            if (shape == "invented-address") s.Load.Addr = 0;
            if (shape == "unaligned-instruction") s.Load.Addr++;
            if (shape == "outside-function") s.Load.Addr = s.Function.End;
            if (shape == "non-load") s.Load.Op = Op.Add;
            if (shape == "post-index") f.Image.Instruction(s.Load.Addr, 0xB8404400u);
            if (shape == "wrong-native-width") f.Image.Instruction(s.Load.Addr, 0xF9400000u);
            if (shape == "foreign-owner")
            {
                var foreign = new GenericParam { Index = 91, Position = 0, Name = "T", OwnerType = f.Payload };
                s.Seed(s.Klass, Sem("SKlass", f.Model.Sigs.GenericParam(foreign)));
            }
            Check(s.Size() == null, "Reject unproved size read: " + shape);
        }
        {
            var f = new Fixture(classGeneric: true);
            var foreign = new GenericParam { Index = 90, Position = 0, Name = "T", OwnerType = f.Payload };
            TypeSig[] rejected = [f.Owner.Sig, f.Model.Sigs.GenericInst(f.Payload, []),
                f.Model.Sigs.GenericInst(f.Payload, [f.Primitive(Il2CppTypeEnum.I4), f.Primitive(Il2CppTypeEnum.I8)]),
                f.Model.Sigs.GenericParam(foreign), f.Model.Sigs.GenericInst(f.Payload, [f.Model.Sigs.GenericParam(foreign)]),
                f.Primitive(Il2CppTypeEnum.Void), f.Primitive(Il2CppTypeEnum.TypedByRef),
                f.Model.Sigs.ByRef(f.Primitive(Il2CppTypeEnum.I4)), f.Model.Sigs.Pointer(f.Primitive(Il2CppTypeEnum.I4)),
                f.Model.Sigs.Opaque(SigKind.Unknown, "unknown-size")];
            foreach (TypeSig target in rejected)
                Check(new Scene(f, target).Size() == null, "Reject illegal, foreign, bare or malformed sizeof target");
        }
        {
            var f = new Fixture(); var s = new Scene(f, f.Primitive(Il2CppTypeEnum.I4));
            // Recognizing the size read never consumes the independent init call/flag read or edits their input chain.
            Node flag = s.Add(Op.Load, VT.I8, s.Constant(0x1800));
            Node call = s.Add(Op.Call, VT.None, flag);
            call.Aux = new CallInfo { Target = 0x1900, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
            Node[] before = s.Block.Nodes.ToArray();
            Check(s.Size() is HTypeExpr { Op: HTypeOp.SizeOf } && s.Block.Nodes.SequenceEqual(before) &&
                !flag.Dead && !call.Dead && ReferenceEquals(call.In[0], flag),
                "The metadata interpretation preserves separate initialization and external-read effects");
            s.Load.In[0] = s.Add(Op.Add, VT.I64, s.Add(Op.Add, VT.I64, s.Klass, s.Constant(4)),
                s.Constant(StackSlotOffset(f.Analysis.Klass) - 4));
            Check(s.Size() is HTypeExpr { Op: HTypeOp.SizeOf }, "Full-width nested constant addressing remains valid");
            f.Image.Instruction(s.Load.Addr, 0xB9800000u |
                ((uint)StackSlotOffset(f.Analysis.Klass) / 4 << 10));
            Node extension = s.Add(Op.SExt, VT.I64, s.Load);
            Check(s.Size() is HTypeExpr { Op: HTypeOp.SizeOf } && !extension.Dead &&
                ReferenceEquals(extension.In[0], s.Load),
                "LDRSW keeps its independent signed extension after the uint32 size read");
        }
    }

    private static void RuntimeArraySizes()
    {
        foreach (bool generic in new[] { false, true })
        {
            var f = new Fixture(methodGeneric: generic);
            TypeSig element = generic ? f.OwnMethod! : f.Primitive(Il2CppTypeEnum.I8);
            var s = new Scene(f, element);
            s.Seed(s.Klass, Sem("SKlass", f.Model.Sigs.SzArray(element)));
            s.Load.In[0] = s.Add(Op.Add, VT.I64, s.Klass, s.Constant(f.Analysis.Klass.ElementSize));
            f.Image.Instruction(s.Load.Addr, 0xB9400000u | ((uint)f.Analysis.Klass.ElementSize / 4 << 10));
            Type emitted = f.Build(s);
            MethodInfo method = emitted.GetMethod("Read")!;
            if (generic) method = method.MakeGenericMethod(typeof(long));
            Check((uint)method.Invoke(null, null)! == 8U, "Known array descriptor emits sizeof its element, not sizeof the array");
        }
        foreach (string shape in new[] { "non-null-ne", "non-null-eq", "reversed", "reference-element",
            "no-guard", "null-edge", "other-array", "bypass", "acquire-class", "wrong-class-offset", "dead-class" })
        {
            var f = new Fixture();
            TypeSig element = f.Primitive(shape == "reference-element" ? Il2CppTypeEnum.Object : Il2CppTypeEnum.I4);
            var s = new Scene(f, element);
            var guard = new Block { Id = 1, Start = 0x1000, End = 0x1008 };
            var other = new Block { Id = 2, Start = 0x1020, End = 0x1024 };
            s.Function.Blocks.Insert(0, guard); s.Function.Blocks.Add(other);
            Node AddGuard(Op op, VT type, params Node[] inputs)
            {
                Node n = s.Function.NewNode(op, type, guard, inputs); guard.Nodes.Add(n); return n;
            }
            Node array = AddGuard(Op.Param, VT.I64);
            s.Seed(array, Sem("SVal", new HArg(0) { Type = f.Model.Sigs.SzArray(element) }));
            Node checkedArray = shape == "other-array" ? AddGuard(Op.Param, VT.I64) : array;
            Node condition = AddGuard(shape == "non-null-eq" ? Op.CmpEq : Op.CmpNe, VT.I32,
                shape == "reversed" ? s.Constant(0) : checkedArray,
                shape == "reversed" ? checkedArray : s.Constant(0));
            AddGuard(shape == "no-guard" ? Op.Return : Op.Branch, VT.None, condition);
            bool swapped = shape is "non-null-eq" or "null-edge";
            guard.Succs.AddRange(swapped ? [other, s.Block] : [s.Block, other]);
            s.Block.Preds.Add(guard); other.Preds.Add(guard);
            if (shape == "bypass") { other.Succs.Add(s.Block); s.Block.Preds.Add(other); }
            s.Klass.Op = Op.Load;
            s.Klass.In = [shape == "wrong-class-offset" ? s.Add(Op.Add, VT.I64, array, s.Constant(8)) : array];
            s.Klass.Addr = 0x1008;
            s.Klass.Dead = shape == "dead-class";
            f.Image.Instruction(s.Klass.Addr, shape == "acquire-class" ? 0xC8DFFC00u : 0xF9400000u);
            s.Seed(s.Klass, Sem("SObjKlass", array));
            s.Load.In[0] = s.Add(Op.Add, VT.I64, s.Klass, s.Constant(f.Analysis.Klass.ElementSize));
            f.Image.Instruction(s.Load.Addr, 0xB9400000u | ((uint)f.Analysis.Klass.ElementSize / 4 << 10));
            Set(s.Builder, "_cfg", new Cfg(s.Function));
            Node[] before = guard.Nodes.Concat(s.Block.Nodes).ToArray();
            HExpr? size = s.Size();
            bool expected = shape is "non-null-ne" or "non-null-eq" or "reversed" or "reference-element";
            Check((size is HTypeExpr { Op: HTypeOp.SizeOf }) == expected, "Array size proof: " + shape);
            if (size is HTypeExpr recovered) Check(ReferenceEquals(recovered.Target, element), "Exact element type retained");
            Check(before.SequenceEqual(guard.Nodes.Concat(s.Block.Nodes)), "Size interpretation leaves the null guard and native reads in place");
        }
    }

    private static void FrameAccessShapes()
    {
        var f = new Fixture();
        TypeSig integer = f.Primitive(Il2CppTypeEnum.I4), nothing = f.Primitive(Il2CppTypeEnum.Void);
        var slot = new ArgSlot(ArgSlotKind.IntReg, 0);
        Rewind.Analysis.Abi.MethodAbi Abi(TypeSig parameter, int size = 8, Rewind.Analysis.Abi.PassKind pass = Rewind.Analysis.Abi.PassKind.Integer) =>
            new() { Return = Rewind.Analysis.Abi.ReturnKind.Void, ReturnType = nothing,
                Params = [new(Rewind.Analysis.Abi.ParamRole.Argument, 0, parameter, pass, 0, false, size)] };
        CallShape Shape(Rewind.Analysis.Abi.MethodAbi abi) => (CallShape)Invoke(f.Analysis, "ShapeFrom", abi)!;
        Check(Shape(Abi(integer)).FramePointeeBytes?[slot] == 0, "Scalar argument has no pointee extent");
        Check(Shape(Abi(f.Model.Sigs.ByRef(integer))).FramePointeeBytes?[slot] == 4, "Byref extent uses its element layout");
        Check(Shape(Abi(f.Model.Sigs.Pointer(integer))).FramePointeeBytes?[slot] == -1, "Raw pointer extent remains unknown");
        Check(Shape(Abi(f.Primitive(Il2CppTypeEnum.I))).FramePointeeBytes?[slot] == -1, "Native integer may carry a frame address");
        Check(Shape(Abi(integer, 8, Rewind.Analysis.Abi.PassKind.Indirect)).FramePointeeBytes == null,
            "Disagreeing ABI and layout sizes do not prove a pointee extent");
        var unknown = Abi(integer); unknown.Known = false;
        Check(Shape(unknown).FramePointeeBytes == null, "Unknown ABI has no footprint proof");
        foreach (var (kind, expected) in new[] { (Il2CppTypeEnum.Void, false), (Il2CppTypeEnum.I4, false),
            (Il2CppTypeEnum.R8, false), (Il2CppTypeEnum.I8, true), (Il2CppTypeEnum.Object, true) })
        {
            var abi = Abi(integer); abi.ReturnType = f.Primitive(kind);
            Check(Shape(abi).MayReturnFrameAddress == expected, "Conservative return-address classification: " + kind);
        }
        var union = typeof(ProgramAnalysis).GetMethod("UnionFramePointees", All)!;
        Dictionary<ArgSlot, int>? Union(Dictionary<ArgSlot, int>? a, Dictionary<ArgSlot, int>? b) =>
            (Dictionary<ArgSlot, int>?)union.Invoke(null, [a, b]);
        Check(Union(new() { [slot] = 4 }, new() { [slot] = 8 })?[slot] == 8, "Merged address footprint covers both candidates");
        Check(Union(new() { [slot] = 0 }, new() { [slot] = 8 })?[slot] == -1, "Value/address disagreement stays unknown");
        Check(Union(new() { [slot] = -1 }, new() { [slot] = 8 })?[slot] == -1, "Unknown footprint is not narrowed");
        Check(Union(null, new() { [slot] = 8 }) == null && Union(new() { [slot] = 8 }, new()) == null,
            "Missing or inconsistent slot sets do not prove a footprint");
    }

    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group <runtime-sizeof-clr|runtime-sizeof-boundaries|runtime-array-sizes|frame-access-shapes|all> and/or --report.");
        }
        var groups = new Dictionary<string, Action>
        {
            ["runtime-sizeof-clr"] = RuntimeSizeOfClr, ["runtime-sizeof-boundaries"] = RuntimeSizeOfBoundaries,
            ["runtime-array-sizes"] = RuntimeArraySizes, ["frame-access-shapes"] = FrameAccessShapes,
        };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception error) { failed.Add(name + ": " + error.Message); Console.Error.WriteLine(error); }
        }
        string json = JsonSerializer.Serialize(new
        {
            suite = "runtime-sizeof", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "Exact ordinary ARM64 class stack-slot and array element-size reads; closed and owned generic CLR sizeof; array instances require a dominating non-null edge; bad layouts, foreign parameters and nonordinary loads are rejected.",
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
