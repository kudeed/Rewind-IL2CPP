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
    private const string RawWriter = "_Z40il2cpp_codegen_write_instance_field_dataPvP9FieldInfoS_j";
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static void Check(bool value, string reason)
    {
        assertions++;
        if (!value) throw new InvalidOperationException(reason);
    }
    private static object? Invoke(object target, string name, params object?[] args) =>
        target.GetType().GetMethod(name, All)!.Invoke(target, args);
    private static object Get(object target, string name) => target.GetType().GetField(name, All)!.GetValue(target)!;
    private static void Set(object target, string name, object value) => target.GetType().GetField(name, All)!.SetValue(target, value);
    private static object Sem(string name, params object?[] args) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name)!, All, null, args, null)!;
    private static string Hash(string file) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(file)));

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public void Instruction(ulong address, uint word) =>
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(address - MemoryBase), 4), word);
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        }
    }

    private sealed class Fixture
    {
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner;
        public readonly TypeSig OwnerType, ValueType;
        public readonly MethodDef Read, Write;
        public readonly ProgramAnalysis Analysis;
        public readonly bool Generic;
        public Fixture(bool generic, Il2CppTypeEnum valueKind = Il2CppTypeEnum.I4, bool valueOwner = false)
        {
            Generic = generic;
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            string name = "RuntimeFieldsFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
            Owner = new TypeDef { Index = 0, Token = 0x02000001, Assembly = Assembly, Namespace = "Fixture",
                Name = generic ? "Box`1" : "Box", IsValueType = valueOwner,
                Flags = TypeDef.Sealed | 1 | (valueOwner ? TypeDef.SequentialLayout : 0) };
            Owner.Sig = Model.Sigs.TypeDef(Owner);
            ValueType = Primitive(valueKind);
            if (generic)
            {
                var parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Owner };
                Owner.GenericParameters = [parameter]; ValueType = Model.Sigs.GenericParam(parameter);
                OwnerType = Model.Sigs.GenericInst(Owner, [ValueType]);
            }
            else OwnerType = Owner.Sig;
            FieldDef Field(int index, string fieldName, TypeSig type, int offset, ushort attributes = 6) =>
                new() { Index = index, Token = 0x04000001U + (uint)index, DeclaringType = Owner,
                    Name = fieldName, Type = type, Offset = offset, Attrs = attributes };
            Owner.Fields =
            [
                Field(0, "Prefix", Primitive(Il2CppTypeEnum.I8), 16),
                Field(1, "Value", ValueType, 24),
                Field(2, "Suffix", Primitive(Il2CppTypeEnum.I4), 32),
                Field(3, "StaticCounter", Primitive(Il2CppTypeEnum.I4), 0, 0x16),
            ];
            MethodDef Method(int index, string methodName, TypeSig result) =>
                new() { Index = index, Token = 0x06000001U + (uint)index, DeclaringType = Owner,
                    Name = methodName, Address = 0x1000UL + (ulong)index * 0x100, ReturnType = result,
                    Flags = 6, ImplFlags = 8, Slot = MethodDef.InvalidSlot };
            Read = Method(0, "Read", ValueType); Write = Method(1, "Write", Primitive(Il2CppTypeEnum.Void));
            Write.Parameters = [new ParamDef { Index = 0, Position = 0, Name = "value", Type = ValueType }];
            Owner.Methods = [Read, Write]; Assembly.Types.Add(Owner);
            Model.Assemblies = [Assembly]; Model.Types = [Owner]; Model.Fields = Owner.Fields; Model.Methods = Owner.Methods;
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        }
        public TypeSig Primitive(Il2CppTypeEnum type) => Model.Sigs.Primitive(type);
        public Scene Scene(bool write = false) => new(this, write);
    }

    private sealed class Scene
    {
        public readonly Fixture Fixture;
        public readonly Function Function;
        public readonly Block Block;
        public readonly HBlock Output;
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        public readonly Node Klass, Object, FieldTable, Descriptor, Call, Result, Input;
        public IDictionary Semantics => (IDictionary)Get(Builder, "_sem");
        public Scene(Fixture fixture, bool write)
        {
            Fixture = fixture;
            MethodDef method = write ? fixture.Write : fixture.Read;
            Function = new Function { Address = method.Address, End = method.Address + 0x40, Regs = RegisterModel.Arm64 };
            Block = new Block { Id = 0, Start = Function.Address, End = Function.End }; Function.Blocks.Add(Block);
            Klass = Add(Op.Param, VT.I64); Object = Add(Op.Param, VT.I64); Input = Add(Op.Param, VT.I64);
            FieldTable = Add(Op.Load, VT.I64, Add(Op.Add, VT.I64, Klass, Constant(fixture.Analysis.Klass.Fields)));
            Descriptor = Add(Op.Add, VT.I64, FieldTable, Constant(fixture.Analysis.Klass.FieldInfoSize));
            Call = Add(Op.Call, VT.None, write ? [Object, Descriptor, Input, Constant(0)] : [Object, Descriptor]);
            Call.Aux = new CallInfo { Target = write ? 0x1900UL : 0x1800UL,
                Slots = write ? [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1),
                    new ArgSlot(ArgSlotKind.IntReg, 2), new ArgSlot(ArgSlotKind.IntReg, 3)]
                    : [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
            Result = Add(Op.Proj, VT.I64, Call); Result.Imm = CallResult.IntReturn;
            Add(Op.Return, VT.None);
            Builder = new HirBuilder(fixture.Analysis, new LiftedMethod { Function = Function, Method = method,
                Abi = fixture.Analysis.Abi.For(method, fixture.Generic ? [fixture.ValueType] : [], []),
                Normalization = new NormalizeResult() });
            Hir = (HMethod)Get(Builder, "_h");
            Output = new HBlock { Id = 0 }; Hir.Blocks.Add(Output);
            Set(Builder, "_block", Block); Set(Builder, "_cur", Output);
            ((Dictionary<Node, int>)Get(Builder, "_position"))[Call] = Block.Nodes.IndexOf(Call);
            Seed(Klass, Sem("SKlass", fixture.OwnerType));
            Seed(Object, fixture.Owner.IsValueType
                ? Sem("SRef", new HArg(-1) { Type = fixture.OwnerType }, fixture.OwnerType)
                : Sem("SVal", new HArg(-1) { Type = fixture.OwnerType }));
            Seed(Input, Sem("SVal", new HArg(0) { Type = fixture.ValueType }));
        }
        public Node Constant(long value, VT type = VT.I64)
        {
            Node node = Function.NewNode(Op.Const, type, null); node.Imm = value; return node;
        }
        public Node Add(Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, Block, inputs);
            node.Addr = Function.Address + (ulong)Block.Nodes.Count * 4;
            if (op == Op.Load && type == VT.I64) ((Image)Fixture.Model.Image).Instruction(node.Addr, 0xF9400000);
            Block.Nodes.Add(node); return node;
        }
        public void Seed(Node node, object meaning) => Semantics[node] = meaning;
        public object? Evaluate(Node node) => Invoke(Builder, "Eval", node);
        public object Parts(Node node) => Invoke(Builder, "Decompose", node)!;
        public object? FieldAddition(Node node, object parts) => Invoke(Builder, "AddedRuntimeFieldInfo", node, parts);
        public void Emit(bool write)
        {
            if (write)
            {
                var width = Fixture.Analysis.Layouts.SizeOf(Fixture.ValueType);
                if (!width.Known || width.Size <= 0) throw new InvalidOperationException("Raw fixture requires a known complete field size");
                Seed(Input, Sem("SRef", new HArg(0) { Type = Fixture.ValueType }, Fixture.ValueType));
                Call.In[3] = Constant(width.Size);
            }
            var helper = new HelperInfo(write ? HelperKind.WriteInstanceFieldData : HelperKind.GetInstanceFieldDataPointer,
                write ? 4 : 2, false, !write, write ? RawWriter : "fixture-getter");
            Fixture.Analysis.Helpers.Add(((CallInfo)Call.Aux!).Target, helper);
            Invoke(Builder, "EmitHelperCall", Call, helper, false);
            if (write) Output.Statements.Add(new HReturn(null));
            else
            {
                HExpr? value = (HExpr?)Invoke(Builder, "LocationOf", Result, Fixture.ValueType);
                Check(value is HField field && ReferenceEquals(field.Field, Fixture.Owner.Fields[1]),
                    "The helper result is the exact second field location");
                Output.Statements.Add(new HReturn(value));
            }
            Check(Hir.Problems.Count == 0, "A proved fields-table helper translates without opaque diagnostics: " + string.Join("; ", Hir.Problems));
        }
    }


    private static void RuntimeFieldsGetterClr()
    {
        foreach (bool generic in new[] { false, true })
        {
            var f = new Fixture(generic);
            Scene read = f.Scene(); read.Emit(false);
            f.Owner.Methods = [f.Read]; f.Model.Methods = [f.Read];
            var emitter = new AssemblyEmitter(f.Model); emitter.Build();
            emitter[f.Owner].BaseType = emitter[f.Owner].Module.ImportReference(typeof(object));
            using var coreLibrary = EmissionCoreLibrary.Attach(f.Model, emitter);
            Check(new BodyEmitter(emitter, f.Model).Emit(f.Read, read.Hir) == null, "Getter emits");
            using var stream = new MemoryStream(); emitter.Assemblies[f.Assembly].Write(stream);
            var assembly = System.Reflection.Assembly.Load(stream.ToArray());
            Type definition = assembly.GetType(generic ? "Fixture.Box`1" : "Fixture.Box", true)!;
            (Type Type, object? Value)[] samples = generic
                ? [(typeof(int), int.MinValue), (typeof(int), int.MaxValue), (typeof(long), long.MinValue),
                   (typeof(long), 0x1234567887654321L), (typeof(string), "preserved reference"), (typeof(string), null)]
                : [(typeof(int), 0), (typeof(int), -1), (typeof(int), int.MinValue), (typeof(int), int.MaxValue)];
            foreach (var sample in samples)
            {
                Type type = generic ? definition.MakeGenericType(sample.Type) : definition;
                object instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                type.GetField("Prefix")!.SetValue(instance, 0x1122334455667788L);
                type.GetField("Suffix")!.SetValue(instance, -197);
                type.GetField("Value")!.SetValue(instance, sample.Value);
                Check(Equals(type.GetMethod("Read")!.Invoke(instance, null), sample.Value),
                    "The recovered getter reads the independently initialized scalar or generic field");
                Check((long)type.GetField("Prefix")!.GetValue(instance)! == 0x1122334455667788L &&
                    (int)type.GetField("Suffix")!.GetValue(instance)! == -197, "Getter leaves neighbors unchanged");
                Check(Equals(type.GetField("Value")!.GetValue(instance), sample.Value), "Getter retains the field value");
            }
        }
    }

    private static void RuntimeFieldsBufferWriteAbi()
    {
        foreach (Il2CppTypeEnum kind in new[] { Il2CppTypeEnum.I4, Il2CppTypeEnum.I8, Il2CppTypeEnum.String })
        {
            var f = new Fixture(false, kind);
            Scene read = f.Scene(), write = f.Scene(write: true); read.Emit(false); write.Emit(true);
            Check(write.Output.Statements.Count(s => s is HAssign) == 1, "The complete buffer writes the field once");
            var emitter = new AssemblyEmitter(f.Model); emitter.Build();
            emitter[f.Owner].BaseType = emitter[f.Owner].Module.ImportReference(typeof(object));
            using var coreLibrary = EmissionCoreLibrary.Attach(f.Model, emitter);
            Check(new BodyEmitter(emitter, f.Model).Emit(f.Read, read.Hir) == null, "Buffer fixture getter emits");
            Check(new BodyEmitter(emitter, f.Model).Emit(f.Write, write.Hir) == null, "Buffer fixture setter emits");
            using var stream = new MemoryStream(); emitter.Assemblies[f.Assembly].Write(stream);
            Type type = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Box", true)!;
            object?[] values = kind == Il2CppTypeEnum.I4 ? [0, -1, int.MinValue, int.MaxValue]
                : kind == Il2CppTypeEnum.I8 ? [0L, -1L, long.MinValue, long.MaxValue]
                : ["field reference", null];
            foreach (object? value in values)
            {
                object instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                type.GetField("Prefix")!.SetValue(instance, 0x1122334455667788L);
                type.GetField("Suffix")!.SetValue(instance, -197);
                type.GetMethod("Write")!.Invoke(instance, [value]);
                Check(Equals(type.GetField("Value")!.GetValue(instance), value), "Buffer payload, not its address, is stored");
                Check(Equals(type.GetMethod("Read")!.Invoke(instance, null), value), "Typed value and reference survive a complete raw copy");
                Check((long)type.GetField("Prefix")!.GetValue(instance)! == 0x1122334455667788L &&
                    (int)type.GetField("Suffix")!.GetValue(instance)! == -197, "Buffer write does not touch neighboring fields");
            }
        }
        foreach (string shape in new[] { "scalar-in-buffer-call", "wrong-size", "zero-size", "dynamic-size",
            "unknown-source", "missing-size", "duplicate-slot", "three-value-arguments", "unqualified-name", "open-field" })
        {
            var f = new Fixture(shape == "open-field"); Scene s = f.Scene(write: true);
            s.Seed(s.Input, Sem("SRef", new HArg(0) { Type = f.ValueType }, f.ValueType));
            s.Call.In[3] = s.Constant(4);
            string name = RawWriter; int arguments = 4;
            if (shape == "scalar-in-buffer-call")
                s.Seed(s.Input, Sem("SVal", new HArg(0) { Type = f.ValueType }));
            if (shape == "wrong-size") s.Call.In[3] = s.Constant(3);
            if (shape == "zero-size") s.Call.In[3] = s.Constant(0);
            if (shape == "dynamic-size")
            {
                Node dynamic = s.Add(Op.Param, VT.I64); s.Seed(dynamic, Sem("SVal", new HArg(0) { Type = f.ValueType }));
                s.Call.In[3] = dynamic;
            }
            if (shape == "unknown-source") s.Seed(s.Input, Sem("SVal", new HConst(0L, f.Primitive(Il2CppTypeEnum.I8))));
            if (shape == "missing-size" || shape == "three-value-arguments")
            {
                s.Call.In = s.Call.In.Take(3).ToArray();
                ((CallInfo)s.Call.Aux!).Slots.RemoveAt(3);
            }
            if (shape == "duplicate-slot") ((CallInfo)s.Call.Aux!).Slots[3] = new ArgSlot(ArgSlotKind.IntReg, 2);
            if (shape == "three-value-arguments")
            {
                name = "_Z40il2cpp_codegen_write_instance_field_dataIiEvPvP9FieldInfoT_"; arguments = 3;
                s.Seed(s.Input, Sem("SVal", new HArg(0) { Type = f.ValueType }));
            }
            if (shape == "unqualified-name") name = "il2cpp_codegen_write_instance_field_data";
            Invoke(s.Builder, "EmitHelperCall", s.Call,
                new HelperInfo(HelperKind.WriteInstanceFieldData, arguments, false, false, name), false);
            Check(s.Hir.Problems.Any(p => p.Contains("runtime helper WriteInstanceFieldData not translated")),
                "Unproved writer retains its helper diagnostic: " + shape);
            Check(!s.Output.Statements.Any(st => st is HAssign { Target: HField }),
                "An unproved ABI or payload cannot become a clean typed field assignment: " + shape);
        }
    }

    private static void RuntimeFieldsBoundaries()
    {
        Check(KlassLayout.For(3900, 8).Fields == 128 && KlassLayout.For(3900, 8).FieldInfoSize == 32,
            "64-bit Il2CppClass.fields and FieldInfo layout");
        Check(KlassLayout.For(3900, 4).Fields == 64 && KlassLayout.For(3900, 4).FieldInfoSize == 20,
            "32-bit Il2CppClass.fields and FieldInfo layout");
        foreach (bool generic in new[] { false, true })
        {
            var f = new Fixture(generic); Scene s = f.Scene();
            object first = s.Evaluate(s.FieldTable)!;
            Check(first.GetType().Name == "SFieldInfo" && ReferenceEquals(Get(first, "Field"), f.Owner.Fields[0]),
                "Pointer-width class.fields load yields field zero");
            object second = s.Evaluate(s.Descriptor)!;
            Check(second.GetType().Name == "SFieldInfo" && ReferenceEquals(Get(second, "Field"), f.Owner.Fields[1]),
                "A constant FieldInfo stride selects the right definition");
            Check(ReferenceEquals(Get(second, "DeclaringType"), f.OwnerType), "The instantiated owner is retained");
            Node nested = s.Add(Op.Add, VT.I64, s.Add(Op.Add, VT.I64, s.FieldTable, s.Constant(16)), s.Constant(16));
            Check(s.Evaluate(nested)?.GetType().Name == "SFieldInfo", "Complete pointer-width nested additions are decomposed before metadata indexing");
            foreach (long offset in new long[] { -1, 1, 31, 33, 128, long.MaxValue })
            {
                Node add = s.Add(Op.Add, VT.I64, s.FieldTable, s.Constant(offset));
                Check(s.FieldAddition(add, s.Parts(add)) == null, "Reject negative, interior, out-of-range or excessive field offsets");
            }
            Node overflow = s.Add(Op.Add, VT.I64, s.Add(Op.Add, VT.I64, s.FieldTable, s.Constant(long.MaxValue)), s.Constant(1));
            Check(s.FieldAddition(overflow, s.Parts(overflow)) == null, "Reject intermediate constant-offset overflow");
            Node runtimeClass = s.Add(Op.Param, VT.I64);
            s.Seed(runtimeClass, Sem("SObjKlass", s.Object));
            Node dynamicTable = s.Add(Op.Load, VT.I64, s.Add(Op.Add, VT.I64, runtimeClass, s.Constant(f.Analysis.Klass.Fields)));
            Check(Invoke(s.Builder, "ClassDataLoad", dynamicTable)?.GetType().Name != "SFieldInfo",
                "A runtime object class is not an exact metadata declaring definition");
            foreach (VT width in new[] { VT.I32, VT.F64 })
            {
                Node load = s.Add(Op.Load, width, s.Add(Op.Add, VT.I64, s.Klass, s.Constant(f.Analysis.Klass.Fields)));
                Check(Invoke(s.Builder, "ClassDataLoad", load)?.GetType().Name != "SFieldInfo", "Reject a nonpointer metadata load width");
            }
            Node dynamic = s.Add(Op.Param, VT.I64);
            s.Seed(dynamic, Sem("SVal", new HArg(0) { Type = f.Primitive(Il2CppTypeEnum.I8) }));
            Node indexed = s.Add(Op.Add, VT.I64, s.FieldTable, dynamic);
            Check(s.FieldAddition(indexed, s.Parts(indexed)) == null, "A dynamic index does not choose a metadata field");
            Node narrow = s.Add(Op.Add, VT.I32, s.FieldTable, s.Constant(32, VT.I32));
            Check(s.FieldAddition(narrow, s.Parts(narrow)) == null, "Truncated pointer arithmetic is rejected");
            Node staticField = s.Add(Op.Add, VT.I64, s.FieldTable, s.Constant(96));
            Check(Invoke(s.Builder, "InstanceField", s.Object, staticField) == null,
                "The instance helper does not convert a static descriptor to an instance access");
            // Existing decomposition handles this tree. Calling the new hook must not evaluate the inner Add
            // or manufacture extra diagnostics, cached meanings, or statements for an ordinary pointer.
            Node ordinary = s.Add(Op.Param, VT.I64);
            s.Seed(ordinary, Sem("SVal", new HArg(0) { Type = f.Model.Sigs.Pointer(f.Primitive(Il2CppTypeEnum.I4)) }));
            Node composite = s.Add(Op.Add, VT.I64, s.Add(Op.Add, VT.I64, ordinary, dynamic), s.Constant(12));
            object parts = s.Parts(composite);
            int cache = s.Semantics.Count, problems = s.Hir.Problems.Count, statements = s.Output.Statements.Count;
            Check(s.FieldAddition(composite, parts) == null && s.Semantics.Count == cache &&
                s.Hir.Problems.Count == problems && s.Output.Statements.Count == statements,
                "The metadata-only hook has no eager-evaluation effects on unrelated composite addresses");
            TypeDef saved = f.Owner.Fields[1].DeclaringType;
            f.Owner.Fields[1].DeclaringType = new TypeDef { Name = "Foreign" };
            Check(Invoke(s.Builder, "RuntimeFieldInfo", f.OwnerType, 32L) == null, "Reject a foreign declaring definition");
            f.Owner.Fields[1].DeclaringType = saved;
            if (generic)
            {
                TypeSig closed = f.Model.Sigs.GenericInst(f.Owner, [f.Primitive(Il2CppTypeEnum.I8)]);
                Scene closedScene = f.Scene(); closedScene.Seed(closedScene.Klass, Sem("SKlass", closed));
                var field = (HField?)Invoke(closedScene.Builder, "InstanceField", closedScene.Object, closedScene.Descriptor);
                Check(field?.Type?.Key == f.Primitive(Il2CppTypeEnum.I8).Key && ReferenceEquals(field.DeclaringType, closed),
                    "A closed generic field substitutes the exact runtime owner arguments");
                TypeSig bad = f.Model.Sigs.GenericInst(f.Owner, []);
                Check(Invoke(s.Builder, "RuntimeFieldInfo", bad, 0L) == null, "Reject malformed generic arity");
            }
        }
    }

    private static void RuntimeFieldsReceiverProof()
    {
        // Exercise the complete getter emission for a class and a struct. A struct this is a proved location,
        // while a class this is a reference value; both must continue to read the actual field in the CLR.
        foreach (bool valueOwner in new[] { false, true })
        {
            var f = new Fixture(false, valueOwner: valueOwner); Scene s = f.Scene(); s.Emit(false);
            f.Owner.Methods = [f.Read]; f.Model.Methods = [f.Read];
            var emitter = new AssemblyEmitter(f.Model); emitter.Build();
            emitter[f.Owner].BaseType = emitter[f.Owner].Module.ImportReference(valueOwner ? typeof(ValueType) : typeof(object));
            using var coreLibrary = EmissionCoreLibrary.Attach(f.Model, emitter);
            Check(new BodyEmitter(emitter, f.Model).Emit(f.Read, s.Hir) == null, "A proved class/struct receiver emits");
            using var stream = new MemoryStream(); emitter.Assemblies[f.Assembly].Write(stream);
            Type type = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Box", true)!;
            foreach (int value in new[] { int.MinValue, 0, int.MaxValue })
            {
                object instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                type.GetField("Value")!.SetValue(instance, value);
                Check((int)type.GetMethod("Read")!.Invoke(instance, null)! == value,
                    "The typed receiver retains the exact independently initialized field value");
            }
        }

        foreach (string shape in new[] { "numeric-stack", "numeric-location", "unknown-frame", "byte-pointer",
            "wrong-struct", "foreign-instantiation", "numeric-class", "unknown-class", "unknown-frame-class" })
        {
            bool generic = shape == "foreign-instantiation", valueOwner = !shape.EndsWith("class", StringComparison.Ordinal);
            var f = new Fixture(generic, valueOwner: valueOwner); Scene s = f.Scene();
            TypeSig numeric = f.Primitive(Il2CppTypeEnum.U8);
            var local = new HVar { Name = "dynamicAddress", Type = numeric };
            HExpr address = new HLocal(local) { Type = numeric };
            if (shape is "numeric-stack" or "numeric-class") s.Seed(s.Object, Sem("SVal", address));
            if (shape == "numeric-location") s.Seed(s.Object, Sem("SRef", address, numeric));
            if (shape is "unknown-frame" or "unknown-frame-class") s.Seed(s.Object, Sem("SFrame", -128));
            if (shape == "byte-pointer")
                s.Seed(s.Object, Sem("SVal", new HArg(0) { Type = f.Model.Sigs.Pointer(f.Primitive(Il2CppTypeEnum.U1)) }));
            if (shape == "wrong-struct")
            {
                var other = new TypeDef { Index = 90, Assembly = f.Assembly, Name = "Other", IsValueType = true };
                other.Sig = f.Model.Sigs.TypeDef(other);
                s.Seed(s.Object, Sem("SRef", new HArg(0) { Type = other.Sig }, other.Sig));
            }
            if (shape == "foreign-instantiation")
            {
                TypeSig closed = f.Model.Sigs.GenericInst(f.Owner, [f.Primitive(Il2CppTypeEnum.I8)]);
                s.Seed(s.Object, Sem("SRef", new HArg(0) { Type = closed }, closed));
            }
            if (shape == "unknown-class") s.Seed(s.Object, Sem("SVal", new HArg(0)));
            Check(Invoke(s.Builder, "InstanceField", s.Object, s.Descriptor) == null,
                "Field identity does not prove receiver storage: " + shape);
            Invoke(s.Builder, "EmitHelperCall", s.Call,
                new HelperInfo(HelperKind.GetInstanceFieldDataPointer, 2, false, true, "fixture-getter"), false);
            Check(s.Hir.Problems.Any(p => p.Contains("GetInstanceFieldDataPointer not translated", StringComparison.Ordinal)),
                "The rejected receiver keeps the helper diagnostic: " + shape);
            Check(!s.Semantics.Contains(s.Result) || s.Semantics[s.Result]!.GetType().Name != "SRef",
                "No typed field address is synthesized for the rejected receiver: " + shape);
            if (shape is "unknown-frame" or "unknown-frame-class")
                Check(!((Dictionary<int, TypeSig>)Get(s.Builder, "_frameTypes")).Values.Any(t => t.Key == f.OwnerType.Key),
                    "The field's wanted owner never supplies an unknown frame's type");
        }

        {
            var f = new Fixture(false, valueOwner: true); Scene s = f.Scene();
            // A known pointer to the struct already proves its pointee; it is not a bare integer address.
            s.Seed(s.Object, Sem("SVal", new HArg(0) { Type = f.Model.Sigs.Pointer(f.OwnerType) }));
            Check(Invoke(s.Builder, "InstanceField", s.Object, s.Descriptor) is HField { Object: HDeref },
                "A pointer with the exact known struct pointee remains usable");
        }
        {
            var f = new Fixture(false, valueOwner: true); Scene s = f.Scene();
            var wrapper = new TypeDef { Index = 91, Assembly = f.Assembly, Name = "Wrapper", IsValueType = true,
                Flags = TypeDef.SequentialLayout | TypeDef.Sealed | 1 };
            wrapper.Sig = f.Model.Sigs.TypeDef(wrapper);
            var payload = new FieldDef { Index = 91, DeclaringType = wrapper, Name = "Payload",
                Type = f.OwnerType, Offset = 16, Attrs = 6 };
            wrapper.Fields = [payload];
            s.Seed(s.Object, Sem("SRef", new HArg(0) { Type = wrapper.Sig }, wrapper.Sig));
            Check(Invoke(s.Builder, "InstanceField", s.Object, s.Descriptor) is HField { Object: HField view } &&
                ReferenceEquals(view.Field, payload) && view.Type?.Key == f.OwnerType.Key,
                "An exact first-field view of existing typed storage is preserved");
        }
    }

    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group <runtime-fields-getter-clr|runtime-fields-buffer-write-abi|runtime-fields-receiver-proof|runtime-fields-boundaries|all> and/or --report.");
        }
        var groups = new Dictionary<string, Action>
        {
            ["runtime-fields-getter-clr"] = RuntimeFieldsGetterClr,
            ["runtime-fields-buffer-write-abi"] = RuntimeFieldsBufferWriteAbi,
            ["runtime-fields-boundaries"] = RuntimeFieldsBoundaries,
            ["runtime-fields-receiver-proof"] = RuntimeFieldsReceiverProof,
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
            suite = "runtime-fields-table", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "Exact class.fields metadata pointers and constant FieldInfo indexing; typed getter results; exact raw-buffer writer ABI and full source/size; generic/scalar CLR values and strict rejection boundaries.",
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
