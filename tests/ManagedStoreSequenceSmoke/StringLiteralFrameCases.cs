using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Synthetic normalized-IR fixtures. Literal values are decoded from real v31.1
// string-table bytes and encoded native usage slots by Il2CppModel.ResolveUsageSlot.
// No HirBuilder semantic cache, private voter or frame-owner table is injected.
internal static class StringLiteralFrameCases
{
    private static int _checks, _positive, _negative, _builds;

    private static void Check(bool condition, string label)
    {
        _checks++;
        if (!condition) throw new InvalidOperationException(label);
    }

    internal static void Run()
    {
        _checks = _positive = _negative = _builds = 0;
        Accept("metadata string literal", [StringFrameInput.Literal], "reward");
        Accept("empty metadata string is non-null", [StringFrameInput.EmptyLiteral], "");
        Accept("two exact string literals agree", [StringFrameInput.Literal, StringFrameInput.EmptyLiteral], "");
        Accept("native null does not defeat a string vote", [StringFrameInput.Null, StringFrameInput.Literal], "reward");
        Accept("existing typed string argument path", [StringFrameInput.Argument], null, stringParameter: true);

        RejectUntyped("null has no storage type", [StringFrameInput.Null]);
        RejectUntyped("numeric bits have no reference type", [StringFrameInput.Number]);
        RejectUntyped("out-of-range string usage is unknown", [StringFrameInput.UnknownUsage]);
        RejectUntyped("aligned native pointer is not a string usage", [StringFrameInput.PointerWord]);
        RejectUntyped("string and object votes conflict", [StringFrameInput.Literal, StringFrameInput.Argument]);
        RejectUntyped("string and numeric votes conflict", [StringFrameInput.Literal, StringFrameInput.Number]);
        RejectUntyped("string and unknown votes conflict", [StringFrameInput.Literal, StringFrameInput.UnknownUsage]);
        RejectUntyped("partial scalar access keeps the raw-cell exclusion", [StringFrameInput.Literal], partialScalarStore: true);

        RejectBarrier("mark crosses the inferred pointer slot", markOffset: 4);
        RejectBarrier("unproved helper contract remains effectful", provedHelper: false);
        Console.WriteLine($"STRING_LITERAL_FRAME_PRODUCTION_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative} hir_builds={_builds} runtime=0 original_method_credit=0");
    }

    private static void Accept(string name, StringFrameInput[] inputs, string? literal, bool stringParameter = false)
    {
        var fixture = new StringLiteralFrameFixture(inputs, stringParameter: stringParameter);
        HirBuilder firstBuilder = fixture.CreateBuilder();
        HMethod first = firstBuilder.Build(); _builds++;
        CheckNativeUnchanged(fixture, name + ": first build");
        CheckLiteralMetadata(fixture, name);
        Check(!first.FrameTypes.ContainsKey(StringLiteralFrameFixture.FrameOffset), name + ": first build started without a typed owner");
        Check(firstBuilder.FrameTypesRefined && firstBuilder.RefinedFrameTypes.TryGetValue(StringLiteralFrameFixture.FrameOffset, out TypeSig? type) &&
            type.Key == fixture.String.Key, name + ": production EmitStore inferred the exact String type");
        Check(MarkRetained(first, fixture), name + ": first build retained the helper pending frame refinement");

        // This is the existing builder feedback boundary: only the types actually
        // inferred in the first Build become inputs to the second Build.
        HMethod second = fixture.CreateBuilder(firstBuilder.RefinedFrameTypes).Build(); _builds++;
        Check(second.FrameTypes.TryGetValue(StringLiteralFrameFixture.FrameOffset, out TypeSig? owner) && owner.Key == fixture.String.Key,
            name + ": second build established the inferred frame owner");
        Check(!MarkRetained(second, fixture) && second.UnidentifiedNativeCalls.Count == 0,
            name + ": exact stack mark closed without retaining an opaque helper");
        Check(second.Problems.Count == 0, name + ": complete synthetic HIR must be clean: " + string.Join("; ", second.Problems));
        HStmt[] statements = second.Blocks.SelectMany(b => b.Statements).ToArray();
        Check(statements.OfType<HReturn>().Count() == 1, name + ": original return survived");
        if (literal != null)
        {
            bool ExactLiteral(HExpr? expression) => expression is HConst { Value: string value, Type: PrimitiveSig { Element: Il2CppTypeEnum.String } } && value == literal;
            Check(statements.Any(s => s is HAssign assignment && ExactLiteral(assignment.Value) || s is HReturn returned && ExactLiteral(returned.Value)),
                name + ": the decoded literal survived in the produced HIR");
        }
        else
            Check(statements.Any(s => s is HAssign { Value: HArg { Type: PrimitiveSig { Element: Il2CppTypeEnum.String } } } ||
                s is HReturn { Value: HArg { Type: PrimitiveSig { Element: Il2CppTypeEnum.String } } }),
                name + ": the existing typed argument survived in HIR");
        CheckNativeUnchanged(fixture, name);
        _positive++;
    }

    private static void RejectUntyped(string name, StringFrameInput[] inputs, bool partialScalarStore = false)
    {
        var fixture = new StringLiteralFrameFixture(inputs, partialScalarStore: partialScalarStore);
        HirBuilder builder = fixture.CreateBuilder();
        HMethod method = builder.Build(); _builds++;
        CheckLiteralMetadata(fixture, name);
        Check(!builder.RefinedFrameTypes.ContainsKey(StringLiteralFrameFixture.FrameOffset), name + ": no exact frame type may be invented");
        Check(MarkRetained(method, fixture), name + ": the barrier must remain effectful");
        CheckNativeUnchanged(fixture, name);
        _negative++;
    }

    private static void RejectBarrier(string name, int markOffset = 0, bool provedHelper = true)
    {
        var fixture = new StringLiteralFrameFixture([StringFrameInput.Literal], markOffset: markOffset, provedHelper: provedHelper);
        HirBuilder first = fixture.CreateBuilder();
        first.Build(); _builds++;
        CheckNativeUnchanged(fixture, name + ": first build");
        Check(first.RefinedFrameTypes.TryGetValue(StringLiteralFrameFixture.FrameOffset, out TypeSig? type) && type.Key == fixture.String.Key,
            name + ": the source still establishes only the legitimate String slot");
        HMethod second = fixture.CreateBuilder(first.RefinedFrameTypes).Build(); _builds++;
        Check(MarkRetained(second, fixture), name + ": type refinement must not bypass the barrier contract or slot boundary");
        CheckNativeUnchanged(fixture, name);
        _negative++;
    }

    private static bool MarkRetained(HMethod method, StringLiteralFrameFixture fixture) =>
        method.RetainedEffectfulNativeCalls.Any(c => c.InstructionAddress == fixture.Mark.Addr && c.TargetAddress == StringLiteralFrameFixture.Barrier) ||
        method.UnidentifiedNativeCalls.Any(c => c.InstructionAddress == fixture.Mark.Addr && c.TargetAddress == StringLiteralFrameFixture.Barrier);

    private static void CheckLiteralMetadata(StringLiteralFrameFixture fixture, string name)
    {
        Check(fixture.Model.ResolveUsageSlot(StringLiteralFrameFixture.LiteralSlot) is { Kind: UsageKind.StringLiteral, String: "reward" },
            name + ": production metadata decoding resolved the nonempty literal");
        Check(fixture.Model.ResolveUsageSlot(StringLiteralFrameFixture.EmptySlot) is { Kind: UsageKind.StringLiteral, String: "" },
            name + ": production metadata decoding resolved the empty literal");
        Check(fixture.Model.ResolveUsageSlot(StringLiteralFrameFixture.UnknownSlot) == null &&
            fixture.Model.ResolveUsageSlot(StringLiteralFrameFixture.PointerSlot) == null,
            name + ": invalid metadata usage and aligned native pointer remain unknown");
    }

    private static void CheckNativeUnchanged(StringLiteralFrameFixture fixture, string name)
    {
        Check(fixture.NativeUnchanged(), name + ": HIR type propagation must preserve the original graph and call ABI");
        Check(fixture.Mark.In.Length == 1 && ReferenceEquals(fixture.Mark.In[0], fixture.MarkAddress),
            name + ": the exact original mark address remains unchanged");
    }
}

internal enum StringFrameInput { Literal, EmptyLiteral, Null, Number, UnknownUsage, PointerWord, Argument }

internal sealed class StringLiteralFrameFixture
{
    internal const int FrameOffset = -32;
    internal const ulong Barrier = 0x1F2D6F8, LiteralSlot = 0x5000, EmptySlot = 0x5008, UnknownSlot = 0x5010, PointerSlot = 0x5018;
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal readonly Il2CppModel Model;
    internal readonly TypeSig String;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodDef Caller;
    internal readonly Function Function;
    internal readonly Block Block;
    internal readonly Node Mark, MarkAddress;
    private readonly Node[] _originalNodes;
    private readonly NativeNodeSnapshot[] _native;

    internal StringLiteralFrameFixture(StringFrameInput[] inputs, bool stringParameter = false, bool partialScalarStore = false,
        int markOffset = 0, bool provedHelper = true)
    {
        var image = new StringLiteralImage();
        MetadataFile metadata = LiteralMetadata();
        var binaryConstructor = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, metadata, (Il2CppBinary)binaryConstructor.Invoke([image, MetaVersion.V31_1]));
        var assembly = new AssemblyModel { Name = "StringLiteralFrameFixture" };
        var core = new AssemblyModel { Name = "mscorlib" };
        var objectDef = new ModelType { Index = 0, Name = "Object", Namespace = "System", Flags = 1, Assembly = core };
        objectDef.Sig = Model.Sigs.TypeDef(objectDef);
        ModelType Definition(int index, string name, AssemblyModel owner, string ns) => new()
        { Index = index, Name = name, Namespace = ns, Flags = 1, Assembly = owner, BaseType = objectDef.Sig };
        ModelType valueDef = Definition(1, "ValueType", core, "System"), exceptionDef = Definition(2, "Exception", core, "System"),
            stringDef = Definition(3, "String", core, "System"), ownerDef = Definition(4, "Caller", assembly, "StringFrameFixture");
        Model.Types = [objectDef, valueDef, exceptionDef, stringDef, ownerDef];
        foreach (ModelType type in Model.Types) type.Sig = Model.Sigs.TypeDef(type);
        Model.Assemblies = [assembly, core];
        var registry = (Dictionary<string, ModelType>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Model)!;
        foreach (ModelType type in Model.Types) registry.Add(type.ReflectionName, type);
        String = Model.Sigs.Primitive(Il2CppTypeEnum.String);
        TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
        Caller = new MethodDef { Index = 0, Token = 0x06000001, Name = "Run", DeclaringType = ownerDef, Flags = MethodDef.Static | 6,
            ReturnType = obj, Parameters = [new ParamDef { Position = 0, Name = "value", Type = stringParameter ? String : obj }] };
        ownerDef.Methods = [Caller]; Model.Methods = [Caller];
        var helpers = new Helpers();
        helpers.Add(Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "fixture exact mark-only ARM64 contract")
        { ManagedStoreBarrierOnly = provedHelper, Arm64Clobbers = Arm64MarkOnlyWriteBarrierShape.Clobbers });
        Analysis = new ProgramAnalysis(Model, helpers);

        Function = new Function { Address = 0x5100, Regs = RegisterModel.Arm64 };
        Block = new Block { Id = 0, Start = Function.Address }; Function.Blocks.Add(Block);
        Node Parameter(int register)
        {
            Node node = Function.NewNode(Op.Param, VT.I64, null); node.Imm = register;
            Function.Params[register] = node; return node;
        }
        Node stack = Parameter(Function.Regs.StackPointer), argument = Parameter(Function.Regs.IntArgs[0]);
        Node Constant(long value, VT type = VT.I64)
        { Node node = Function.NewNode(Op.Const, type, null); node.Imm = value; return node; }
        Node Add(Op op, VT type, params Node[] arguments)
        {
            Node node = Function.NewNode(op, type, Block, arguments);
            node.Addr = Function.Address + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(node); return node;
        }
        Node Address(int offset) => Add(Op.Add, VT.I64, stack, Constant(offset));
        Node Usage(ulong slot)
        { Node node = Add(Op.SlotValue, VT.I64); node.Imm = (long)slot; return node; }
        Node address = Address(FrameOffset);
        foreach (StringFrameInput input in inputs)
        {
            Node value = input switch
            {
                StringFrameInput.Literal => Usage(LiteralSlot),
                StringFrameInput.EmptyLiteral => Usage(EmptySlot),
                StringFrameInput.Null => Constant(0),
                StringFrameInput.Number => Constant(1),
                StringFrameInput.UnknownUsage => Usage(UnknownSlot),
                StringFrameInput.PointerWord => Usage(PointerSlot),
                StringFrameInput.Argument => argument,
                _ => throw new ArgumentOutOfRangeException(nameof(inputs)),
            };
            Add(Op.Store, VT.None, address, value);
        }
        if (partialScalarStore) Add(Op.Store, VT.None, Address(FrameOffset + 4), Constant(7, VT.I32));
        MarkAddress = markOffset == 0 ? address : Address(FrameOffset + markOffset);
        Mark = Add(Op.Call, VT.None, MarkAddress);
        Mark.Aux = new CallInfo { Target = Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node read = Add(Op.Load, VT.I64, address);
        Add(Op.Return, VT.None, read);
        Function.End = Block.End = Block.Nodes[^1].Addr + 4;
        _originalNodes = Block.Nodes.ToArray();
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>(Block.Nodes.Concat(Function.Params.Values));
        while (pending.TryPop(out Node? node))
            if (seen.Add(node))
                foreach (Node input in node.In) pending.Push(input);
        _native = seen.Select(NativeNodeSnapshot.Capture).ToArray();
    }

    internal bool NativeUnchanged() => _originalNodes.SequenceEqual(Block.Nodes) && _native.All(snapshot => snapshot.Unchanged());

    private sealed record CallSnapshot(ulong Target, bool Indirect, string? Intrinsic, bool NoReturn, ArgSlot[] Slots)
    {
        internal static CallSnapshot Capture(CallInfo call) => new(call.Target, call.Indirect, call.Intrinsic, call.NoReturn, call.Slots.ToArray());
        internal bool Matches(CallInfo call) => Target == call.Target && Indirect == call.Indirect && Intrinsic == call.Intrinsic &&
            NoReturn == call.NoReturn && Slots.SequenceEqual(call.Slots);
    }

    private sealed record NativeNodeSnapshot(Node Node, int Id, Op Op, VT Type, Node[] Inputs, long Imm, object? Aux,
        Block? Block, ulong Address, bool Dead, CallSnapshot? Call)
    {
        internal static NativeNodeSnapshot Capture(Node node) => new(node, node.Id, node.Op, node.Type, node.In.ToArray(), node.Imm,
            node.Aux, node.Block, node.Addr, node.Dead, node.Aux is CallInfo info ? CallSnapshot.Capture(info) : null);
        internal bool Unchanged() => Id == Node.Id && Op == Node.Op && Type == Node.Type && Inputs.SequenceEqual(Node.In) &&
            Imm == Node.Imm && ReferenceEquals(Aux, Node.Aux) && ReferenceEquals(Block, Node.Block) && Address == Node.Addr && Dead == Node.Dead &&
            (Call == null || Node.Aux is CallInfo info && Call.Matches(info));
    }

    internal HirBuilder CreateBuilder(IReadOnlyDictionary<int, TypeSig>? inferred = null) =>
        new(Analysis, new LiftedMethod { Method = Caller, Abi = Analysis.Abi.For(Caller, [], []),
            Function = Function, Normalization = new NormalizeResult() }, knownFrameTypes: inferred);

    private static MetadataFile LiteralMetadata()
    {
        // v31.1 has 31 offset/byte-size header entries. The synthetic model's type
        // declarations are supplied above, as in existing StackFillMetadata; this
        // fixture parses real string-table bytes rather than forging HIR semantics.
        const int sections = 31, header = 8 + sections * 8, rows = 16;
        byte[] text = Encoding.UTF8.GetBytes("reward");
        byte[] bytes = new byte[header + rows + text.Length];
        BinaryPrimitives.WriteUInt32LittleEndian(bytes, MetadataFile.Magic);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(4), 31);
        for (int index = 0; index < sections; index++)
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(8 + index * 8), bytes.Length);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(8), header);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(12), rows);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(16), header + rows);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(20), text.Length);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(header), text.Length);
        // Row 0 is length 6 / data index 0. Row 1 is length 0 / data index 6.
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(header + 12), text.Length);
        text.CopyTo(bytes, header + rows);
        var constructor = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var metadata = (MetadataFile)constructor.Invoke([bytes, 31, MetaVersion.V31_1]);
        typeof(MetadataFile).GetMethod("ReadHeader", Private)!.Invoke(metadata, null);
        typeof(MetadataFile).GetMethod("ReadTables", Private)!.Invoke(metadata, null);
        return metadata;
    }

    private sealed class StringLiteralImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal StringLiteralImage()
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = LiteralSlot; Memory = new byte[0x200];
            BinaryPrimitives.WriteUInt64LittleEndian(Memory, ((ulong)UsageKind.StringLiteral << 29) | 1);
            BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan(8), ((ulong)UsageKind.StringLiteral << 29) | (1UL << 1) | 1);
            BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan(16), ((ulong)UsageKind.StringLiteral << 29) | (0xFFFFUL << 1) | 1);
            BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan(24), 0x12345678);
            Sections.Add(new ImageSection(".data", MemoryBase, 0x100, SectionFlags.Read));
            Sections.Add(new ImageSection(".text", MemoryBase + 0x100, 0x100, SectionFlags.Read | SectionFlags.Execute));
        }
    }
}
