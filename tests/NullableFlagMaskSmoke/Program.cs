using System.Buffers.Binary;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

int checks = 0, runtimeCases = 0;
void Require(bool ok, string why) { checks++; if (!ok) throw new Exception(why); }
Node Mask(Node value, VT width, long mask = 255, bool reverse = false)
{
    Node constant = new() { Op = Op.Const, Type = width, Imm = mask };
    return new() { Op = Op.And, Type = width, In = reverse ? [constant, value] : [value, constant] };
}
foreach (VT width in new[] { VT.I32, VT.I64 })
foreach (bool reverse in new[] { false, true })
{
    Node source = new() { Op = Op.Param, Type = VT.I64 };
    Node input = width == VT.I32 ? new() { Op = Op.Trunc, Type = width, In = [source] } : source;
    Require(NullableFlagMask.Carrier(Mask(input, width, reverse: reverse)) == source, "Lost exact low-byte source.");
    Require(NullableFlagMask.Carrier(Mask(input, width, reverse: reverse), _ => false) == input,
        "Crossed a scheduled snapshot instead of reading its saved value.");
    Require(NullableFlagMask.Carrier(Mask(input, width, 1, reverse)) == null, "A bit test is not a byte read.");
    Require(NullableFlagMask.Carrier(Mask(input, width, 65535, reverse)) == null, "Payload/padding admitted.");
}
{
    Node source = new() { Op = Op.Param, Type = VT.I64 };
    Node bit = new() { Op = Op.Trunc, Type = VT.I1, In = [source] };
    Node wide = new() { Op = Op.ZExt, Type = VT.I64, In = [bit] };
    Require(NullableFlagMask.Carrier(Mask(wide, VT.I64)) == null, "One-bit narrowing admitted.");
    var cycle = new Node { Op = Op.Trunc, Type = VT.I32 };
    var ext = new Node { Op = Op.ZExt, Type = VT.I64, In = [cycle] }; cycle.In = [ext];
    Require(NullableFlagMask.Carrier(Mask(cycle, VT.I32)) == null, "Cyclic carrier admitted.");
    var wrong = new Node { Op = Op.Trunc, Type = VT.I32, In = [source], Aux = new object() };
    Require(NullableFlagMask.Carrier(Mask(wrong, VT.I32)) == null, "Unknown conversion metadata admitted.");
    source.Dead = true;
    Require(NullableFlagMask.Carrier(Mask(source, VT.I64)) == null, "Dead carrier admitted.");
}
foreach (Il2CppTypeEnum payload in new[] { Il2CppTypeEnum.I4, Il2CppTypeEnum.U4, Il2CppTypeEnum.R4 })
foreach (bool enumeration in payload == Il2CppTypeEnum.I4 ? new[] { false, true } : new[] { false })
{
    var f = new Fixture(payload, enumeration);
    HCall call = f.Read() ?? throw new Exception("Expected closed exact flag projection.");
    Require(ReferenceEquals(call.This, f.Value) && ReferenceEquals(call.Method, f.Getter) &&
        ReferenceEquals(call.DeclaringType, f.Type) && call.Arguments.Length == 0,
        "Projection changed the producer, receiver or method.");
    foreach (VT width in new[] { VT.I32, VT.I64 })
    foreach (bool reverse in new[] { false, true })
    {
        Il2CppModel model = f.Model();
        var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        var owner = new TypeDef { Index = 90, Name = "MaskCaller", Flags = 1,
            Assembly = new AssemblyModel { Name = "Fixture" } }; owner.Sig = model.Sigs.TypeDef(owner);
        var method = new MethodDef { DeclaringType = owner, Name = "Check", Flags = MethodDef.Static | 6,
            ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [new ParamDef { Position = 0, Type = f.Type }] };
        var block = new Block { Id = 0 };
        var function = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
        MethodAbi abi = program.Abi.For(method, [], []);
        var builder = new HirBuilder(program, new LiftedMethod { Method = method, Abi = abi, Function = function, Normalization = new NormalizeResult() });
        var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(builder)!;
        var source = new Node { Id = 1, Op = Op.Param, Type = VT.I64 };
        semantics[source] = new SVal(f.Value);
        Node input = width == VT.I32 ? new() { Id = 2, Op = Op.Trunc, Type = width, In = [source] } : source;
        var result = (SVal)typeof(HirBuilder).GetMethod("BinarySem", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(builder, [Mask(input, width, reverse: reverse)])!;
        Require(result.Expr is HConv { Operand: HCall { This: HArg, Method.Name: "get_HasValue" } } conversion &&
            conversion.Kind == (width == VT.I32 ? HConvKind.U4 : HConvKind.U8), "Real HIR hook lost numeric width or public getter.");
        var body = (HMethod)typeof(HirBuilder).GetField("_h", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(builder)!;
        Require(body.Problems.Count == 0 && (ReferenceEquals(input, source) || !semantics.ContainsKey(input)),
            "The unneeded struct-to-number truncation was evaluated.");
    }
}
void Reject(string why, Action<Fixture> change)
{
    var f = new Fixture(Il2CppTypeEnum.I4); change(f);
    Require(f.Read() == null, why);
}
Reject("Wrong flag offset", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Offset = 1 });
Reject("Wrong flag width", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Size = 4 });
Reject("Overlapping payload", f => f.Layout.Fields[1] = f.Layout.Fields[1] with { Offset = 0 });
Reject("Wrong aggregate size", f => f.Layout.Size = 16);
Reject("Unknown layout", f => f.Layout.Known = false);
Reject("Foreign slot", f => f.Layout.Fields[0].Field.DeclaringType = new TypeDef());
Reject("Layout generic mismatch", f => f.Layout.Fields[1] = f.Layout.Fields[1] with { Type = f.Sigs.Primitive(Il2CppTypeEnum.R4) });
Reject("Non-public getter", f => f.Getter.Flags = 1);
Reject("Static getter", f => f.Getter.Flags |= MethodDef.Static);
Reject("Unproven native getter", f => f.Image = new CodeImage(0x39400400, 0xd65f03c0));
Reject("Getter with wrong exit", f => f.Image = new CodeImage(0x39400000, 0xd61f0020));
Reject("Different closed instantiation", f => f.Inst.ClassArguments = [f.Sigs.Primitive(Il2CppTypeEnum.R4)]);
Reject("Missing instantiation", f => f.Inst.Address = 0);
Reject("False argument annotation", f => f.ArgumentType = f.Sigs.Primitive(Il2CppTypeEnum.I8));
Reject("Untrusted nullable definition", f => f.Owner.Assembly.Name = "Other");
Reject("Unknown source expression", f => f.Value = new HOpaque("unproven") { Type = f.Type });

// Independent CLR execution of the exact public getter + conversion emitted by the
// hook. Exercise every possible flag byte, arbitrary padding, signed/unsigned
// extremes and float bit patterns. No bool canonicalization is assumed.
void Runtime<T>() where T : struct
{
    Require(BitConverter.IsLittleEndian && Unsafe.SizeOf<T?>() == 8, "Fixture requires exact eight-byte nullable layout.");
    foreach (bool wide in new[] { false, true })
    {
        var dm = new DynamicMethod("NullableLowByte", typeof(ulong), [typeof(T?)], typeof(Program).Module);
        ILGenerator il = dm.GetILGenerator();
        il.Emit(OpCodes.Ldarga_S, (byte)0);
        il.Emit(OpCodes.Call, typeof(T?).GetProperty("HasValue")!.GetMethod!);
        il.Emit(wide ? OpCodes.Conv_U8 : OpCodes.Conv_U4);
        if (!wide) il.Emit(OpCodes.Conv_U8);
        il.Emit(OpCodes.Ret);
        var read = (Func<T?, ulong>)dm.CreateDelegate(typeof(Func<T?, ulong>));
        foreach (uint payload in new uint[] { 0, 1, uint.MaxValue, 0x80000000, 0x7fffffff, 0x7fc00001, 0x3f800000 })
        for (uint flag = 0; flag <= 255; flag++)
        {
            ulong raw = ((ulong)payload << 32) | 0x00a5c300UL | flag;
            T? value = Unsafe.As<ulong, T?>(ref raw);
            Require(read(value) == (raw & 255), "Public getter/width changed an original flag byte.");
            runtimeCases++;
        }
    }
}
Runtime<int>(); Runtime<uint>(); Runtime<float>(); Runtime<ProbeEnum>();

// Exact two-byte Nullable<bool> machine comparison, including its real HIR hook.
foreach (VT width in new[] { VT.I32, VT.I64 })
foreach (Op operation in new[] { Op.CmpLtU, Op.CmpLeU })
foreach (bool reverse in new[] { false, true })
{
    var f = new Fixture(Il2CppTypeEnum.Boolean);
    Require(f.Read() is { Method.Name: "get_HasValue" } && f.ReadPayload() is { Method.Name: "GetValueOrDefault" },
        "Both packed Boolean bytes require distinct public native-proven getters.");
    Node source = new() { Id = 1, Op = Op.Param, Type = VT.I16 };
    Node input = new() { Id = 2, Op = Op.ZExt, Type = width, In = [source] };
    long threshold = reverse ? operation == Op.CmpLtU ? 255 : 256 : operation == Op.CmpLtU ? 256 : 255;
    var constant = new Node { Op = Op.Const, Type = width, Imm = threshold };
    var compare = new Node { Op = operation, Type = VT.I1, In = reverse ? [constant, input] : [input, constant] };
    Require(NullableBooleanComparison.Match(compare, out Node operand, out bool zero) && operand == input && zero == !reverse,
        "Incorrect ushort threshold relation.");
    Il2CppModel model = f.Model();
    var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
    var owner = new TypeDef { Index = 90, Name = "BooleanCaller", Flags = 1,
        Assembly = new AssemblyModel { Name = "Fixture" } }; owner.Sig = model.Sigs.TypeDef(owner);
    var method = new MethodDef { DeclaringType = owner, Name = "Check", Flags = MethodDef.Static | 6,
        ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Boolean), Parameters = [new ParamDef { Position = 0, Type = f.Type }] };
    var block = new Block { Id = 0 };
    var function = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    MethodAbi abi = program.Abi.For(method, [], []);
    var builder = new HirBuilder(program, new LiftedMethod { Method = method, Abi = abi, Function = function, Normalization = new NormalizeResult() });
    var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(builder)!;
    // Deliberately save the complete comparison operand as a local, while the
    // earlier source is invalid. A valid rewrite must consume the saved snapshot.
    var saved = new HVar { Type = f.Type };
    semantics[input] = new SVal(new HLocal(saved) { Type = f.Type });
    semantics[source] = new SVal(new HOpaque("must_not_be_reread") { Type = f.Type });
    var result = (SVal)typeof(HirBuilder).GetMethod("CompareSem", BindingFlags.Instance | BindingFlags.NonPublic)!
        .Invoke(builder, [compare])!;
    Require(result.Expr is HCompare { Left: HConv { Operand: HCall { This: HLocal held, Method.Name: "GetValueOrDefault" } } } actual &&
        ReferenceEquals(held.Variable, saved) && actual.Op == (zero ? HCompareOp.Eq : HCompareOp.Ne),
        "Payload comparison ignored its saved value or changed its predicate.");
    var body = (HMethod)typeof(HirBuilder).GetField("_h", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(builder)!;
    Require(body.Problems.Count == 0, "Exact payload comparison manufactured a gap.");
    // Exercise the actual BinarySem mask path with the same saved operand. Its
    // lower producer is deliberately invalid; bypassing the snapshot would fail.
    var materialized = (HashSet<Node>)typeof(HirBuilder).GetField("_materialize", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(builder)!;
    materialized.Add(input);
    var flagResult = (SVal)typeof(HirBuilder).GetMethod("BinarySem", BindingFlags.Instance | BindingFlags.NonPublic)!
        .Invoke(builder, [Mask(input, width)])!;
    Require(flagResult.Expr is HConv { Operand: HCall { This: HLocal flagHeld, Method.Name: "get_HasValue" } } &&
        ReferenceEquals(flagHeld.Variable, saved) && body.Problems.Count == 0,
        "BinarySem crossed the saved nullable snapshot and reread its producer.");
    input.Op = Op.SExt;
    Require(!NullableBooleanComparison.Match(compare, out _, out _), "Sign-extended ushort accepted.");
    input.Op = Op.ZExt; constant.Imm++;
    Require(!NullableBooleanComparison.Match(compare, out _, out _), "Wrong boundary accepted.");
    constant.Imm--; source.Type = VT.I32;
    Require(!NullableBooleanComparison.Match(compare, out _, out _), "Unknown high register bits accepted.");
}
{
    var f = new Fixture(Il2CppTypeEnum.Boolean);
    f.PayloadInst.Address = 0;
    Require(f.ReadPayload() == null && f.Read() != null, "Missing payload witness borrowed the flag getter.");
    f.PayloadInst.Address = 0x1000;
    Require(f.ReadPayload() == null, "Payload getter read the wrong byte.");
    f.PayloadInst.Address = 0x1008; f.PayloadGetter.Parameters = [new ParamDef { Type = f.Sigs.Primitive(Il2CppTypeEnum.Boolean) }];
    Require(f.ReadPayload() == null, "GetValueOrDefault(defaultValue) overload admitted.");
    Require(new Fixture(Il2CppTypeEnum.I4).ReadPayload() == null, "Non-Boolean payload interpreted as one byte.");
}
// CLR IL reproduces the exact getter + numeric zero comparison. Exhaust every
// possible ushort, including noncanonical bool bytes and an empty flag carrying
// a true payload. This checks both >= 0x100 and < 0x100 without assuming canonical
// payload bits or replacing GetValueOrDefault with the throwing Value property.
foreach (bool zero in new[] { false, true })
{
    var dm = new DynamicMethod("NullableBooleanPayload", typeof(bool), [typeof(bool?)], typeof(Program).Module);
    ILGenerator il = dm.GetILGenerator();
    il.Emit(OpCodes.Ldarga_S, (byte)0);
    il.Emit(OpCodes.Call, typeof(bool?).GetMethod("GetValueOrDefault", Type.EmptyTypes)!);
    il.Emit(OpCodes.Conv_U4); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ceq);
    if (!zero) { il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ceq); }
    il.Emit(OpCodes.Ret);
    var read = (Func<bool?, bool>)dm.CreateDelegate(typeof(Func<bool?, bool>));
    for (uint bits = 0; bits <= ushort.MaxValue; bits++)
    {
        ushort raw = (ushort)bits;
        bool? value = Unsafe.As<ushort, bool?>(ref raw);
        Require(read(value) == (zero ? bits < 256 : bits > 255), "Packed Boolean threshold differs from original ushort compare.");
        runtimeCases++;
    }
}

checks += SnapshotBoundaryCases.Run();
EnumFlagCases.Run();
Console.WriteLine($"NULLABLE_FLAG_MASK_PASS checks={checks} runtime_cases={runtimeCases} inherited_cases=0");

public enum ProbeEnum { Zero, Negative = -1 }
sealed class Fixture
{
    internal readonly SigFactory Sigs = new();
    internal readonly TypeDef Owner;
    internal readonly GenericInstSig Type;
    internal readonly TypeLayout Layout;
    internal readonly MethodDef Getter;
    internal readonly MethodInst Inst;
    internal readonly MethodDef PayloadGetter;
    internal readonly MethodInst PayloadInst;
    internal HExpr Value;
    internal TypeSig ArgumentType;
    internal CodeImage Image = new(0x39400000, 0xd65f03c0, 0x39400400, 0xd65f03c0);
    internal Fixture(Il2CppTypeEnum element, bool enumeration = false)
    {
        Owner = new TypeDef { Index = 1, Namespace = "System", Name = "Nullable`1", IsValueType = true,
            Flags = TypeDef.SequentialLayout | 1, Assembly = new AssemblyModel { Name = "mscorlib" } };
        Owner.Sig = Sigs.TypeDef(Owner);
        Owner.GenericParameters = [new GenericParam { Index = 1, Position = 0, Name = "T", OwnerType = Owner }];
        TypeSig payload = Sigs.Primitive(element);
        if (enumeration)
        {
            var e = new TypeDef { Index = 2, Name = "ProbeEnum", IsValueType = true, IsEnum = true, Flags = 1,
                EnumUnderlyingType = payload, Assembly = new AssemblyModel { Name = "Fixture" } };
            e.Sig = Sigs.TypeDef(e); payload = e.Sig;
        }
        Type = Sigs.GenericInst(Owner, [payload]);
        int width = element == Il2CppTypeEnum.Boolean ? 1 : 4;
        Owner.Fields = [new FieldDef { Index = 1, DeclaringType = Owner, Name = "hasValue", Type = Sigs.Primitive(Il2CppTypeEnum.Boolean), Attrs = 1, Offset = 16 },
            new FieldDef { Index = 2, DeclaringType = Owner, Name = "value", Type = Sigs.GenericParam(Owner.GenericParameters[0]), Attrs = 1, Offset = 16 + width }];
        Layout = new() { Known = true, Size = width * 2, DataSize = width * 2, Align = width,
            Fields = [new(Owner.Fields[0], Owner.Fields[0].Type, 0, 1), new(Owner.Fields[1], payload, width, width)] };
        Getter = new MethodDef { Index = 1, DeclaringType = Owner, Name = "get_HasValue", Flags = 6,
            ReturnType = Sigs.Primitive(Il2CppTypeEnum.Boolean) };
        PayloadGetter = new MethodDef { Index = 2, DeclaringType = Owner, Name = "GetValueOrDefault", Flags = 6,
            ReturnType = Sigs.GenericParam(Owner.GenericParameters[0]) };
        Owner.Methods = [Getter, PayloadGetter];
        Owner.Properties = [new PropertyDef { Name = "HasValue", Getter = Getter }];
        Inst = new MethodInst { Method = Getter, Address = 0x1000, ClassArguments = [payload] };
        PayloadInst = new MethodInst { Method = PayloadGetter, Address = 0x1008, ClassArguments = [payload] };
        Value = new HArg(0) { Type = Type }; ArgumentType = Type;
    }
    internal IEnumerable<MethodInst> Instances(MethodDef method) => method == Getter ? [Inst] : [PayloadInst];
    internal HCall? Read() => NullableFlagMask.Read(Value, _ => Layout, Sigs, Instances,
        (a, offset) => HirBuilder.NullableFlagGetterCode(Image, a, offset), i => i == 0 ? ArgumentType : null);
    internal HCall? ReadPayload() => NullableFlagMask.ReadBooleanValue(Value, _ => Layout, Sigs, Instances,
        (a, offset) => HirBuilder.NullableFlagGetterCode(Image, a, offset), i => i == 0 ? ArgumentType : null);
    internal Il2CppModel Model()
    {
        var meta = (MetadataFile)typeof(MetadataFile).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic,
            null, [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic,
            null, [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, MetaVersion.V31_1]);
        return new Il2CppModel(Image, meta, binary) { MethodInsts = [Inst, PayloadInst] };
    }
}
sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal CodeImage(params uint[] words)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = 0x1000; Memory = new byte[4 * words.Length];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(4 * i), words[i]);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
