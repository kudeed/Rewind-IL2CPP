using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using System.Buffers.Binary;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Rewind.Output;
using Mono.Cecil.Cil;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static readonly Type SRef = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SRef", true)!;
    private static readonly Type SVal = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!;
    private static int assertions;
    private static void Check(bool condition, string message)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(message);
    }
    private static object? Get(object obj, string name) => obj.GetType().GetField(name, All)!.GetValue(obj);
    private static void Set(object obj, string name, object value) => obj.GetType().GetField(name, All)!.SetValue(obj, value);
    private static object Call(object obj, string method, params object?[] args)
    {
        try { return obj.GetType().GetMethods(All).Single(m => m.Name == method && m.GetParameters().Length == args.Length).Invoke(obj, args)!; }
        catch (TargetInvocationException e) when (e.InnerException != null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw();
            throw;
        }
    }
    private static object Val(HExpr expression) => Activator.CreateInstance(SVal, All, null, [expression], null)!;
    private static object Ref(HExpr expression, TypeSig type) => Activator.CreateInstance(SRef, All, null, [expression, type], null)!;
    private static VT Bits(int bytes) => bytes switch { 1 => VT.I8, 2 => VT.I16, 4 => VT.I32, _ => VT.I64 };
    private static int Width(Il2CppTypeEnum type) => type switch
    {
        Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 1,
        Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => 2,
        Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.R4 => 4, _ => 8
    };
    private static ulong Mask(int size) => size == 8 ? ulong.MaxValue : (1UL << (size * 8)) - 1;

    private sealed class Image : NativeImage
    {
        public ImageFormat Kind = ImageFormat.Elf;
        public override ImageFormat Format => Kind;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("il2cpp", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Word(ulong at, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(at - MemoryBase), 4), value);
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly TypeDef Owner;
        public readonly FieldDef Field;
        public readonly MethodDef Caller;
        public readonly ProgramAnalysis Analysis;
        public readonly HirBuilder Builder;
        public readonly Function Function = new() { Address = 0x1100, End = 0x1200, Regs = RegisterModel.Arm64 };
        public readonly Block IrBlock = new() { Id = 0, Start = 0x1100, End = 0x1200 };
        public readonly HBlock Block = new() { Id = 0 };
        public readonly HMethod Method;
        public readonly Node Address;
        public readonly IDictionary Meanings;
        public readonly bool ReferenceOwner;
        public readonly int BaseOffset;
        public Fixture(Il2CppTypeEnum element = Il2CppTypeEnum.U8, bool referenceOwner = false,
            bool overlapping = false, bool adjacent = false, bool enumeration = false, bool pointer = false)
        {
            ReferenceOwner = referenceOwner; BaseOffset = referenceOwner ? 16 : 0;
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            string name = "PartialStoreFixture" + Guid.NewGuid().ToString("N");
            var assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
            Model.Assemblies = [assembly];
            Owner = new TypeDef { Index = 0, Assembly = assembly, Name = "Container", Namespace = "Fixture",
                Token = 0x02000001, IsValueType = !referenceOwner, Flags = TypeDef.SequentialLayout | TypeDef.Sealed | 1 };
            Owner.Sig = Model.Sigs.TypeDef(Owner); assembly.Types.Add(Owner); Model.Types = [Owner];
            TypeSig fieldType = Model.Sigs.Primitive(element);
            if (pointer) fieldType = Model.Sigs.Pointer(fieldType);
            if (enumeration)
            {
                var enumType = new TypeDef { Index = 1, Assembly = assembly, Name = "Bits", Namespace = "Fixture",
                    Token = 0x02000002, IsValueType = true, IsEnum = true, EnumUnderlyingType = fieldType,
                    Flags = TypeDef.Sealed | 1 };
                enumType.Sig = Model.Sigs.TypeDef(enumType);
                enumType.Fields = [new FieldDef { Index = 2, DeclaringType = enumType, Name = "value__",
                    Type = fieldType, Attrs = 6 | 0x200 | 0x400, Token = 0x04000003, Offset = 16 }];
                assembly.Types.Add(enumType); Model.Types = [Owner, enumType]; fieldType = enumType.Sig;
            }
            Field = new FieldDef { Index = 0, DeclaringType = Owner, Name = "packed", Type = fieldType,
                Attrs = 6, Offset = 16, Token = 0x04000001 };
            Owner.Fields = [Field];
            if (overlapping || adjacent)
            {
                var other = new FieldDef { Index = 1, DeclaringType = Owner, Name = "other",
                    Type = Model.Sigs.Primitive(element), Attrs = 6, Offset = adjacent ? 16 + Width(element) : 16, Token = 0x04000002 };
                Owner.Fields = [Field, other];
                if (overlapping) Owner.Flags = TypeDef.ExplicitLayout | TypeDef.Sealed | 1;
            }
            TypeSig uintType = Model.Sigs.Primitive(Il2CppTypeEnum.U4);
            Caller = new MethodDef { Index = 0, DeclaringType = Owner, Name = "Store", Address = 0x1100,
                ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void), Flags = MethodDef.Static | 6,
                Slot = MethodDef.InvalidSlot, Token = 0x06000001,
                Parameters = [
                    new ParamDef { Name = "owner", Position = 0, Type = referenceOwner ? Owner.Sig : Model.Sigs.ByRef(Owner.Sig) },
                    new ParamDef { Name = "value", Position = 1, Type = uintType }] };
            Owner.Methods = [Caller]; Model.Methods = [Caller]; Model.MethodsByAddress[0x1100] = [Caller];
            Analysis = new ProgramAnalysis(Model, new Helpers());
            Function.Blocks.Add(IrBlock);
            IrBlock.Nodes.Add(Function.NewNode(Op.Return, VT.None, IrBlock));
            var lifted = new LiftedMethod { Function = Function, Method = Caller,
                Abi = Analysis.Abi.For(Caller, [], []), Normalization = new NormalizeResult() };
            Builder = new HirBuilder(Analysis, lifted);
            Method = (HMethod)Get(Builder, "_h")!; Method.Blocks.Add(Block);
            Set(Builder, "_cur", Block); Set(Builder, "_block", IrBlock); Set(Builder, "_cfg", new Cfg(Function));
            ((Dictionary<Block, HBlock>)Get(Builder, "_hblock")!)[IrBlock] = Block;
            Meanings = (IDictionary)Get(Builder, "_sem")!;
            Address = Function.NewNode(Op.Param, VT.I64, IrBlock); Address.Imm = 0;
            Meanings[Address] = referenceOwner
                ? Val(new HArg(0) { Type = Owner.Sig })
                : Ref(new HDeref(new HArg(0) { Type = Model.Sigs.ByRef(Owner.Sig) }) { Type = Owner.Sig }, Owner.Sig);
        }

        public Node Store(int offset, int size, HExpr? incoming = null, uint? instruction = null)
        {
            var constant = Function.NewNode(Op.Const, VT.I64, null); constant.Imm = BaseOffset + offset;
            var address = Function.NewNode(Op.Add, VT.I64, IrBlock, Address, constant);
            var value = Function.NewNode(Op.Param, Bits(size), IrBlock); value.Imm = 1;
            Meanings[value] = Val(incoming ?? new HArg(1) { Type = Model.Sigs.Primitive(Il2CppTypeEnum.U4) });
            var store = Function.NewNode(Op.Store, VT.None, IrBlock, address, value); store.Addr = 0x1120;
            int sizeCode = size == 1 ? 0 : size == 2 ? 1 : size == 4 ? 2 : 3;
            Image.Word(store.Addr, instruction ?? (0x39000001u | ((uint)sizeCode << 30)));
            IrBlock.Nodes.Add(address); IrBlock.Nodes.Add(store);
            return store;
        }
        public void Emit(Node store) => Call(Builder, "EmitStore", store);
        public AssemblyEmitter Build()
        {
            Block.Statements.Add(new HReturn(null));
            var emitter = new AssemblyEmitter(Model); emitter.Build();
            var module = emitter[Owner].Module;
            emitter[Owner].BaseType = module.ImportReference(ReferenceOwner ? typeof(object) : typeof(ValueType));
            if (Field.Type.Definition is { IsEnum: true } enumType)
                emitter[enumType].BaseType = module.ImportReference(typeof(Enum));
            string? issue = new BodyEmitter(emitter, Model).Emit(Caller, Method);
            Check(issue == null, "Actual BodyEmitter accepts the recovered store: " + issue);
            return emitter;
        }
        public Type Load(AssemblyEmitter emitter)
        {
            using var stream = new MemoryStream(); emitter.Assemblies[Owner.Assembly].Write(stream);
            return System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Container", true)!;
        }
    }

    private static ulong ByteOracle(ulong before, uint incoming, int offset, int size, int fieldSize)
    {
        byte[] bytes = new byte[8], written = new byte[4];
        BinaryPrimitives.WriteUInt64LittleEndian(bytes, before);
        BinaryPrimitives.WriteUInt32LittleEndian(written, incoming);
        written.AsSpan(0, size).CopyTo(bytes.AsSpan(offset, size));
        return BinaryPrimitives.ReadUInt64LittleEndian(bytes) & Mask(fieldSize);
    }
    private static object BoxBits(Type type, ulong bits)
    {
        if (type.IsEnum) return Enum.ToObject(type, BoxBits(Enum.GetUnderlyingType(type), bits));
        if (type == typeof(ushort)) return (ushort)bits;
        if (type == typeof(short)) return unchecked((short)bits);
        if (type == typeof(char)) return (char)bits;
        if (type == typeof(uint)) return (uint)bits;
        if (type == typeof(int)) return unchecked((int)bits);
        if (type == typeof(long)) return unchecked((long)bits);
        return bits;
    }
    private static ulong UnboxBits(object value)
    {
        if (value.GetType().IsEnum) value = Convert.ChangeType(value, Enum.GetUnderlyingType(value.GetType()));
        return value switch
        {
            sbyte x => unchecked((ulong)(long)x), short x => unchecked((ulong)(long)x),
            int x => unchecked((ulong)(long)x), long x => unchecked((ulong)x),
            byte x => x, ushort x => x, char x => x, uint x => x, ulong x => x,
            _ => throw new InvalidOperationException("Unsupported CLR value " + value.GetType())
        };
    }

    private static void IntegralClr()
    {
        Il2CppTypeEnum[] elements = [Il2CppTypeEnum.I2, Il2CppTypeEnum.U2, Il2CppTypeEnum.Char,
            Il2CppTypeEnum.I4, Il2CppTypeEnum.U4, Il2CppTypeEnum.I8, Il2CppTypeEnum.U8];
        foreach (Il2CppTypeEnum element in elements)
        {
            int width = Width(element);
            foreach (int size in new[] { 1, 2, 4 }.Where(n => n < width))
                foreach (int offset in new[] { 0, width - size, Math.Min(1, width - size) }.Distinct())
                {
                    var fixture = new Fixture(element, referenceOwner: offset == width - size);
                    fixture.Emit(fixture.Store(offset, size));
                    Check(fixture.Method.Problems.Count == 0, $"Proved {element} {size}-byte store at {offset} is clean");
                    var emitter = fixture.Build();
                    Type type = fixture.Load(emitter); FieldInfo field = type.GetField("packed")!;
                    MethodInfo method = type.GetMethod("Store")!;
                    foreach ((ulong before, uint incoming) in new[] {
                        (0UL, uint.MaxValue), (ulong.MaxValue, 0U),
                        (0xFEDCBA9876543210UL, 0x8000FF81U), (0x0102030405060708UL, 0xDEADBEEFU) })
                    {
                        object owner = fixture.ReferenceOwner
                            ? System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type)
                            : Activator.CreateInstance(type)!;
                        field.SetValue(owner, BoxBits(field.FieldType, before));
                        object?[] arguments = [owner, incoming]; method.Invoke(null, arguments);
                        ulong actual = UnboxBits(field.GetValue(arguments[0])!) & Mask(width);
                        Check(actual == ByteOracle(before, incoming, offset, size, width),
                            $"CLR {element} preserves untouched bytes at {offset} width {size}");
                    }
                }
        }
        foreach (Il2CppTypeEnum element in new[] { Il2CppTypeEnum.I4, Il2CppTypeEnum.U8 })
        {
            int width = Width(element);
            var fixture = new Fixture(element, enumeration: true);
            fixture.Emit(fixture.Store(width - 1, 1));
            Check(fixture.Method.Problems.Count == 0, "Enum storage has a proved scalar layout");
            Type type = fixture.Load(fixture.Build()); FieldInfo field = type.GetField("packed")!;
            object owner = Activator.CreateInstance(type)!; const ulong before = 0xFEDCBA9876543210UL;
            field.SetValue(owner, BoxBits(field.FieldType, before));
            object?[] arguments = [owner, 0x123456A5U]; type.GetMethod("Store")!.Invoke(null, arguments);
            Check((UnboxBits(field.GetValue(arguments[0])!) & Mask(width)) == ByteOracle(before, 0x123456A5, width - 1, 1, width),
                "Actual CLR enum field RMW preserves raw bits and enum identity");
        }
    }

    private static void EvaluationOrderClr()
    {
        var fixture = new Fixture(referenceOwner: true);
        TypeSig u4 = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.U4);
        TypeSig i4 = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        FieldDef Static(string name, TypeSig type, int index) => new()
        { Index = index, DeclaringType = fixture.Owner, Name = name, Type = type, Attrs = FieldDef.Static | 6, Token = (uint)(0x04000000 + index + 1), Offset = 0 };
        FieldDef target = Static("Target", fixture.Owner.Sig, 1), next = Static("Next", fixture.Owner.Sig, 2),
            receiverCount = Static("ReceiverCount", i4, 3), rhsCount = Static("RhsCount", i4, 4), mode = Static("Mode", i4, 5);
        fixture.Owner.Fields = [fixture.Field, target, next, receiverCount, rhsCount, mode];
        MethodDef Helper(string name, TypeSig result, int index) => new()
        { Index = index, DeclaringType = fixture.Owner, Name = name, ReturnType = result,
            Flags = MethodDef.Static | 6, Token = (uint)(0x06000000 + index + 1), Slot = MethodDef.InvalidSlot };
        MethodDef factory = Helper("Receiver", fixture.Owner.Sig, 1), incoming = Helper("Incoming", u4, 2);
        fixture.Owner.Methods = [fixture.Caller, factory, incoming]; fixture.Model.Methods = fixture.Owner.Methods;
        fixture.Caller.Parameters = [];
        fixture.Meanings[fixture.Address] = Val(new HCall { Method = factory, Type = fixture.Owner.Sig });
        fixture.Emit(fixture.Store(4, 4, new HCall { Method = incoming, Type = u4 }));
        Check(fixture.Method.Problems.Count == 0, "Effectful class field store recovers without opaque expressions");
        var emitter = fixture.Build();
        void Count(ILProcessor il, FieldDef field)
        {
            il.Emit(OpCodes.Ldsfld, emitter[field]); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, emitter[field]);
        }
        emitter[factory].Body = new Mono.Cecil.Cil.MethodBody(emitter[factory]);
        ILProcessor receiver = emitter[factory].Body.GetILProcessor();
        Count(receiver, receiverCount); receiver.Emit(OpCodes.Ldsfld, emitter[target]); receiver.Emit(OpCodes.Ret);
        emitter[incoming].Body = new Mono.Cecil.Cil.MethodBody(emitter[incoming]);
        ILProcessor rhs = emitter[incoming].Body.GetILProcessor();
        Count(rhs, rhsCount);
        Instruction normal = Instruction.Create(OpCodes.Nop), done = Instruction.Create(OpCodes.Ldc_I4, unchecked((int)0x55667788));
        rhs.Emit(OpCodes.Ldsfld, emitter[mode]); rhs.Emit(OpCodes.Ldc_I4_1); rhs.Emit(OpCodes.Beq, done);
        rhs.Emit(OpCodes.Ldsfld, emitter[mode]); rhs.Emit(OpCodes.Ldc_I4_2); rhs.Emit(OpCodes.Bne_Un, normal);
        rhs.Emit(OpCodes.Ldstr, "RHS sentinel");
        rhs.Emit(OpCodes.Newobj, emitter[fixture.Owner].Module.ImportReference(typeof(InvalidOperationException).GetConstructor([typeof(string)])!));
        rhs.Emit(OpCodes.Throw); rhs.Append(normal);
        rhs.Emit(OpCodes.Ldsfld, emitter[target]); rhs.Emit(OpCodes.Ldc_I8, unchecked((long)0xCAFEBABE01020304UL)); rhs.Emit(OpCodes.Stfld, emitter[fixture.Field]);
        rhs.Emit(OpCodes.Ldsfld, emitter[next]); rhs.Emit(OpCodes.Stsfld, emitter[target]); rhs.Append(done); rhs.Emit(OpCodes.Ret);

        var body = emitter[fixture.Caller].Body.Instructions;
        Check(body.Count(i => i.OpCode == OpCodes.Call && i.Operand is Mono.Cecil.MethodReference called && called.Name == factory.Name) == 1 &&
            body.Count(i => i.OpCode == OpCodes.Call && i.Operand is Mono.Cecil.MethodReference called && called.Name == incoming.Name) == 1,
            "BodyEmitter emits exactly one receiver call and one RHS call");
        Type type = fixture.Load(emitter); FieldInfo field = type.GetField("packed")!;
        object original = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
        object replacement = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
        field.SetValue(original, 0xAABBCCDDEEFF0011UL); field.SetValue(replacement, 0x8899AABBCCDDEEFFUL);
        void StaticSet(string name, object? value) => type.GetField(name)!.SetValue(null, value);
        object? StaticGet(string name) => type.GetField(name)!.GetValue(null);
        MethodInfo store = type.GetMethod("Store")!;
        StaticSet("Target", original); StaticSet("Next", replacement); store.Invoke(null, null);
        Check((int)StaticGet("ReceiverCount")! == 1 && (int)StaticGet("RhsCount")! == 1, "CLR receiver and RHS are each evaluated once");
        Check((ulong)field.GetValue(original)! == 0x5566778801020304UL, "Old field bits are read after RHS mutation");
        Check((ulong)field.GetValue(replacement)! == 0x8899AABBCCDDEEFFUL && ReferenceEquals(StaticGet("Target"), replacement),
            "RHS reassigning the receiver variable does not retarget the captured location");

        foreach (int testMode in new[] { 1, 2 })
        {
            StaticSet("Target", null); StaticSet("Mode", testMode); StaticSet("ReceiverCount", 0); StaticSet("RhsCount", 0);
            Exception? error = null;
            try { store.Invoke(null, null); } catch (TargetInvocationException e) { error = e.InnerException; }
            Check((int)StaticGet("ReceiverCount")! == 1 && (int)StaticGet("RhsCount")! == 1,
                "Null receiver does not suppress or duplicate RHS effects");
            Check(testMode == 1 ? error is NullReferenceException : error is InvalidOperationException { Message: "RHS sentinel" },
                "Destination null fault follows RHS; an RHS exception takes priority");
        }
    }

    private static void Rejections()
    {
        void Reject(Fixture fixture, int offset, int size, string name, uint? instruction = null, Action<Node>? prepare = null)
        {
            Node store = fixture.Store(offset, size, instruction: instruction); prepare?.Invoke(store); fixture.Emit(store);
            Check(fixture.Method.Problems.Count != 0, name + " remains an explicit recovery gap");
            Check(!fixture.Block.Statements.OfType<HAssign>().Any(x => x.Target is HDeref),
                name + " emits no widened memory store");
        }
        // The native integer register width alone does not establish an integral HIR value. In
        // particular, narrowing a float numerically is not the low byte of its IEEE representation.
        var floatLane = new Fixture();
        floatLane.Emit(floatLane.Store(1, 1, new HConst(1.5f, floatLane.Model.Sigs.Primitive(Il2CppTypeEnum.R4))));
        Check(floatLane.Method.Problems.Count != 0 && !floatLane.Block.Statements.OfType<HAssign>().Any(x => x.Target is HDeref),
            "Float semantics hidden in an integer native lane cannot acquire scalar RMW meaning");
        Reject(new Fixture(Il2CppTypeEnum.U4, adjacent: true), 2, 4, "Cross-field access");
        foreach (int offset in new[] { 0, 3 })
        {
            Reject(new Fixture(overlapping: true), offset, 1, "Overlapping alias");
            Reject(new Fixture(Il2CppTypeEnum.Object), offset, 1, "Reference field");
            Reject(new Fixture(Il2CppTypeEnum.I), offset, 1, "Native-sized integer");
            Reject(new Fixture(pointer: true), offset, 1, "Pointer field");
            Reject(new Fixture(Il2CppTypeEnum.R8), offset, 1, "Floating field");
            var unknown = new Fixture(); unknown.Analysis.Layouts.Of(unknown.Owner.Sig).Known = false;
            Reject(unknown, offset, 1, "Unknown owner layout");
        }
        // A bool occupies one complete byte. A wider write can legitimately use existing StoreParts
        // for whole fields while ignoring non-field bytes; it is not a partial-bool RMW to reject.
        // The new rule does reject a non-integral RHS meaning carried in a narrow native integer lane.
        var boolLane = new Fixture();
        boolLane.Emit(boolLane.Store(1, 1, new HConst(true, boolLane.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean))));
        Check(boolLane.Method.Problems.Count != 0, "Boolean RHS is outside proved integral partial updates");
        Check(!boolLane.Block.Statements.OfType<HAssign>().Any(x => x.Target is HDeref),
            "Rejected Boolean RHS emits no widened memory store");
        foreach (int offset in new[] { 0, 4 })
        {
            Reject(new Fixture(), offset, 4, "Release store STLR", 0x889FFC01);
            Reject(new Fixture(), offset, 4, "Exclusive store STXR", 0x88027C01);
            Reject(new Fixture(), offset, 4, "Native store width mismatch", 0x39000001);
            Reject(new Fixture(), offset, 4, "Missing native instruction", prepare: s => s.Addr = 0);
            Reject(new Fixture(), offset, 4, "Unaligned instruction", prepare: s => s.Addr++);
            var barrier = new Fixture(); barrier.Image.Word(0x1130, 0xD5033BBF);
            Reject(barrier, offset, 4, "Ordinary STR surrounded by DMB");
        }
    }
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static int Main(string[] args)
    {
        string? journal = null, report = null; string selection = "integral-clr,evaluation-order-clr,rejections";
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Option value missing");
            switch (args[i])
            {
                case "--group": selection = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group names --journal file.jsonl --report file.json");
            }
        }
        if (journal == null) throw new ArgumentException("--journal is required");
        Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(journal))!);
        var identity = new { fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location), output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location) };
        string key = Convert.ToHexStringLower(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(JsonSerializer.Serialize(identity))));
        var passed = new HashSet<string>();
        if (File.Exists(journal))
            foreach (string line in File.ReadLines(journal).Where(x => !string.IsNullOrWhiteSpace(x)))
            {
                using var doc = JsonDocument.Parse(line); var row = doc.RootElement;
                if (row.GetProperty("identity_key").GetString() == key && row.GetProperty("status").GetString() == "pass")
                    passed.Add(row.GetProperty("group").GetString()!);
            }
        var groups = new Dictionary<string, Action> { ["integral-clr"] = IntegralClr,
            ["evaluation-order-clr"] = EvaluationOrderClr, ["rejections"] = Rejections };
        var rows = new List<object>(); bool failed = false;
        foreach (string group in selection.Split(',').Distinct())
        {
            if (!groups.TryGetValue(group, out var run)) throw new ArgumentException("Unknown group " + group);
            int before = assertions; string? error = null; bool skip = passed.Contains(group);
            if (!skip) try { run(); } catch (Exception e) { error = e.ToString(); failed = true; }
            var row = new { identity_key = key, group, status = skip ? "skip-pass" : error == null ? "pass" : "fail",
                assertions = assertions - before, error, utc = DateTime.UtcNow.ToString("O") };
            rows.Add(row); string json = JsonSerializer.Serialize(row); File.AppendAllText(journal, json + Environment.NewLine);
            Console.WriteLine(json);
        }
        string result = JsonSerializer.Serialize(new { suite = "partial-scalar-stores-v10", identity, assertions, groups = rows,
            scope = "New partial scalar stores only; actual BodyEmitter/CLR and explicit rejection boundaries. No historical groups, native export or Unity." },
            new JsonSerializerOptions { WriteIndented = true });
        if (report != null) File.WriteAllText(report, result + Environment.NewLine);
        Console.WriteLine(result);
        return failed ? 1 : 0;
    }
}
