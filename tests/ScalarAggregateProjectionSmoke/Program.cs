using System.Buffers.Binary;
using System.Drawing;
using System.Linq.Expressions;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

if (args is ["--v13-two-int32-packing-only"])
{
    TwoInt32PackingCases.Run();
    return;
}
if (args is ["--v12-whole-aggregate-argument-only"])
{
    BuilderHooks.RunV12WholeAggregateCallArgument();
    return;
}
if (args is ["--v12-aggregate-tail-only"])
{
    BuilderHooks.RunV12AggregateTail();
    return;
}
if (args is ["--v13-array-address-phi-only"])
{
    BuilderHooks.RunV13ArrayAddressPhi();
    return;
}
if (args is ["--v13-aggregate-pointer-only"])
{
    BuilderHooks.RunV13AggregatePointer();
    return;
}
if (args is ["--v12-aggregate-reference-only"])
{
    BuilderHooks.RunV12AggregateReference();
    return;
}
if (args is ["--b18-snapshot-only"])
{
    BuilderHooks.RunB18Snapshot();
    return;
}
if (args is ["--b18-paired-frame-only"])
{
    BuilderHooks.RunB18PairedFrame();
    return;
}
if (args.Length != 0) throw new ArgumentException("This entry runs only the B2 scalar/aggregate projection cases; no arguments.");
if (!BitConverter.IsLittleEndian) throw new PlatformNotSupportedException("These fixtures describe little-endian ARM64 register lanes.");
int positive = 0, negative = 0, runtime = 0;
void Require(bool ok, string message) { if (!ok) throw new Exception(message); }
HExpr Project(Fixture f, int offset, int size)
{
    HExpr result = f.Read(offset, size) ?? throw new Exception("Expected exact projection: " + f.ClrType);
    Require(result is HCall { This: HArg, Arguments.Length: 0 } or HField { Object: HArg },
        "A component must evaluate its owner exactly once.");
    positive++;
    return result;
}

// A real external-assembly struct with private x/y fields and public X/Y accessors. The shape is the
// same two signed 32-bit fields as Vector2Int, but no production rule depends on either type's name.
var point = new Fixture(typeof(Point));
Require(point.Definition.Fields.All(f => (f.Attrs & FieldDef.AccessMask) == 1), "Point fixture must keep actual private fields.");
HExpr px = Project(point, 0, 4), py = Project(point, 4, 4);
Require(px is HCall && py is HCall, "Private components require public methods, never ldfld.");
var getX = point.Compile<Point, int>(px);
var getY = point.Compile<Point, int>(py);
int[] values = [int.MinValue, int.MaxValue, -1, 0, 1, 0x12345678, unchecked((int)0x87654321u)];
byte[] register = new byte[8];
foreach (int x in values)
foreach (int y in values)
{
    BinaryPrimitives.WriteInt32LittleEndian(register, x);
    BinaryPrimitives.WriteInt32LittleEndian(register.AsSpan(4), y);
    var value = new Point(x, y);
    Require(getX(value) == BinaryPrimitives.ReadInt32LittleEndian(register) &&
        getY(value) == BinaryPrimitives.ReadInt32LittleEndian(register.AsSpan(4)),
        "Point component changed sign/lane/order.");
    runtime++;
}

// Nullable<bool> occupies two covered bytes. Widening a native carrier preserves the complete typed
// value, including the payload when HasValue is false. Reading those two bytes as one field must fail.
var nullableBool = new Fixture(typeof(bool?));
Require(Unsafe.SizeOf<bool?>() == 2 && nullableBool.Whole(16), "Nullable<bool> must preserve the complete two-byte value.");
Require(nullableBool.Read(0, 2) == null, "A two-field nullable is not its HasValue byte or an integer field.");
positive++;
var copyNullableBool = nullableBool.Compile<bool?, bool?>(nullableBool.Value);
for (ushort flag = 0; flag <= 1; flag++)
for (ushort payload = 0; payload <= 1; payload++)
{
    ushort raw = (ushort)(flag | (payload << 8));
    bool? input = Unsafe.As<ushort, bool?>(ref raw);
    bool? copied = copyNullableBool(input);
    ushort copiedRaw = Unsafe.As<bool?, ushort>(ref copied);
    Require(copiedRaw == raw && copied.HasValue == (flag != 0) &&
        copied.GetValueOrDefault() == (payload != 0), "Whole nullable copy lost flag or payload.");
    runtime++;
}
HExpr boolFlag = Project(nullableBool, 0, 1);
HExpr boolPayload = Project(nullableBool, 1, 1);
Require(boolFlag is HCall { Method.Name: "get_HasValue" }, "The low nullable byte must be the public HasValue getter.");
Require(boolPayload is HCall { Method.Name: "GetValueOrDefault" }, "The payload getter must not throw for an empty nullable.");
var readFlag = nullableBool.Compile<bool?, bool>(boolFlag);
var readPayload = nullableBool.Compile<bool?, bool>(boolPayload);
foreach (bool? value in new bool?[] { null, false, true })
{
    Require(readFlag(value) == value.HasValue && readPayload(value) == value.GetValueOrDefault(),
        "Nullable<bool> public accessor behavior changed.");
    runtime++;
}

// A real Nullable<enum> retains padding between its one-byte flag and four-byte enum payload. An
// exact one-byte flag read is legal; reading a halfword across the padding is not.
var nullableEnum = new Fixture(typeof(ProbeEnum?));
Require(Unsafe.SizeOf<ProbeEnum?>() == 8 && nullableEnum.Layout.Fields[1].Offset == 4, "Nullable<enum> layout fixture changed.");
HExpr enumFlag = Project(nullableEnum, 0, 1);
Require(enumFlag is HCall { Method.Name: "get_HasValue" }, "Nullable<enum> low byte must remain HasValue.");
var hasEnum = nullableEnum.Compile<ProbeEnum?, bool>(enumFlag);
foreach (ProbeEnum? value in new ProbeEnum?[] { null, ProbeEnum.Min, ProbeEnum.Negative, ProbeEnum.Zero, ProbeEnum.One, ProbeEnum.Max })
{
    ProbeEnum? snapshot = value;
    byte nativeFlag = Unsafe.As<ProbeEnum?, byte>(ref snapshot);
    Require(hasEnum(value) == (nativeFlag != 0) && hasEnum(value) == value.HasValue, "Enum nullable flag read lost native semantics.");
    runtime++;
}
Require(!nullableEnum.Whole(64) && nullableEnum.Read(0, 2) == null && nullableEnum.Read(1, 1) == null,
    "Unknown padding cannot become a scalar or a covered whole-value proof.");
negative += 3;

// Closed generic public fields remain a valid exact-layout path, independent of accessor recognition.
var tuple = new Fixture(typeof((int, int)));
HExpr first = Project(tuple, 0, 4), second = Project(tuple, 4, 4);
Require(first is HField && second is HField, "Public tuple fields should not invent accessors.");
var getFirst = tuple.Compile<(int, int), int>(first);
var getSecond = tuple.Compile<(int, int), int>(second);
foreach (int value in values)
{
    Require(getFirst((value, ~value)) == value && getSecond((value, ~value)) == ~value, "Generic substitution selected the wrong scalar.");
    runtime++;
}

void Reject(string name, Action<Fixture> mutate, int offset = 0, int size = 4, bool supplyProof = true)
{
    var f = new Fixture(typeof(Point));
    mutate(f);
    HExpr original = f.Value;
    if (f.Read(offset, size, supplyProof) != null) throw new Exception("Accepted unsafe projection: " + name);
    Require(ReferenceEquals(original, f.Value), "Rejection changed the original value: " + name);
    negative++;
}
Reject("unknown layout", f => f.Layout.Known = false);
Reject("overlapping layout", f => f.Layout.Fields[1] = f.Layout.Fields[1] with { Offset = 0 });
Reject("overflowing offset", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Offset = int.MaxValue });
Reject("overflowing extent", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Size = int.MaxValue });
Reject("wrong scalar width", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Size = 2 });
Reject("incomplete recorded fields", f => f.Layout.Fields = [f.Layout.Fields[0]]);
Reject("duplicate recorded field", f => f.Layout.Fields[1] = f.Layout.Fields[0]);
Reject("foreign declaring type", f => f.Definition.Fields[0].DeclaringType = new TypeDef());
Reject("wrong instantiated field type", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Type = f.Sigs.Primitive(Il2CppTypeEnum.U4) });
Reject("reference field", f => { TypeSig t = f.Sigs.Primitive(Il2CppTypeEnum.Object); f.Definition.Fields[0].Type = t; f.Layout.Fields[0] = f.Layout.Fields[0] with { Type = t }; });
Reject("floating-point field", f => { TypeSig t = f.Sigs.Primitive(Il2CppTypeEnum.R4); f.Definition.Fields[0].Type = t; f.Layout.Fields[0] = f.Layout.Fields[0] with { Type = t }; });
Reject("missing data extent", f => f.Layout.DataSize = 0);
Reject("data exceeds layout", f => f.Layout.DataSize = 9);
Reject("data extent misses a field", f => f.Layout.DataSize = 4);
Reject("invalid alignment", f => f.Layout.Align = 3);
Reject("oversized aggregate", f => f.Layout.Size = 16);
Reject("negative source offset", _ => { }, -1, 4);
Reject("partial field", _ => { }, 0, 2);
Reject("cross-field range", _ => { }, 2, 4);
Reject("two fields as number", _ => { }, 0, 8);
Reject("overflowing request", _ => { }, int.MaxValue, 4);
Reject("zero width", _ => { }, 0, 0);
Reject("missing native getter proof", _ => { }, supplyProof: false);
Reject("private getter", f => f.Getter0.Flags = 1);
Reject("static getter", f => f.Getter0.Flags |= MethodDef.Static);
Reject("virtual getter", f => f.Getter0.Flags |= MethodDef.Virtual);
Reject("abstract getter", f => f.Getter0.Flags |= MethodDef.Abstract);
Reject("getter with parameter", f => f.Getter0.Parameters = [new ParamDef { Type = f.Sigs.Primitive(Il2CppTypeEnum.I4) }]);
Reject("generic getter", f => f.Getter0.GenericParameters = [new GenericParam()]);
Reject("getter return mismatch", f => f.Getter0.ReturnType = f.Sigs.Primitive(Il2CppTypeEnum.U4));
Reject("getter owner mismatch", f => f.Getter0.DeclaringType = new TypeDef());
Reject("unregistered getter", f => f.Definition.Methods = []);
Reject("automatic property name without body proof", f => f.Definition.Fields[0].Name = "<X>k__BackingField");
Reject("nonpublic type", f => f.Definition.Flags &= ~TypeDef.VisibilityMask);
Reject("reference aggregate", f => f.Definition.IsValueType = false);
Reject("byref-like aggregate", f => f.Definition.IsByRefLike = true);
Reject("open generic definition", f => f.Definition.GenericParameters = [new GenericParam()]);
Reject("arguments on nongeneric definition", f => f.Value.Type = f.Sigs.GenericInst(f.Definition, [f.Sigs.Primitive(Il2CppTypeEnum.I4)]));
Reject("local annotation disagrees with storage", f => f.Value = new HLocal(new HVar { Type = f.Sigs.Primitive(Il2CppTypeEnum.I8) }) { Type = f.Type });
Reject("pointer is not a typed value", f => f.Value.Type = f.Sigs.Pointer(f.Type));
Reject("unknown value type", f => f.Value.Type = null);
Reject("declared scalar argument", f => f.ArgumentType = f.Sigs.Primitive(Il2CppTypeEnum.I8));
Reject("declared byref argument", f => f.ArgumentType = f.Sigs.ByRef(f.Type));
Reject("declared scalar call", f => f.Value = new HCall { Method = new MethodDef { Name = "Produce", DeclaringType = f.Definition,
    ReturnType = f.Sigs.Primitive(Il2CppTypeEnum.I8), Flags = MethodDef.Static | 6 }, Type = f.Type });
Reject("declared byref call", f => f.Value = new HCall { Method = new MethodDef { Name = "Produce", DeclaringType = f.Definition,
    ReturnType = f.Sigs.ByRef(f.Type), Flags = MethodDef.Static | 6 }, Type = f.Type });
Reject("declared scalar field", f => f.Value = new HField { Object = f.Value, Field = f.Definition.Fields[0],
    DeclaringType = f.Type, Type = f.Type });
Reject("unknown producer", f => f.Value = new HOpaque("unknown") { Type = f.Type });

Require(!nullableBool.Whole(8) && !nullableBool.Whole(32) && !nullableBool.Whole(7), "Whole copy requires exact native source width.");
negative += 3;
var open = new Fixture(typeof(bool?));
open.Value.Type = open.Definition.Sig;
Require(open.Read(0, 1) == null && !open.Whole(16), "An open nullable cannot borrow a closed layout.");
negative += 2;
var genericMismatch = new Fixture(typeof(bool?));
genericMismatch.Value.Type = genericMismatch.Sigs.GenericInst(genericMismatch.Definition, [genericMismatch.Sigs.Primitive(Il2CppTypeEnum.I4)]);
Require(genericMismatch.Read(0, 1) == null, "All instantiated fields must agree with the layout, even for a flag read.");
negative++;

int hooks = BuilderHooks.Run();
string analysis = typeof(ProgramAnalysis).Assembly.Location;
string sha = Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(analysis)));
Console.WriteLine($"SCALAR_AGGREGATE_PROJECTION_SMOKE_PASS positive={positive} negative={negative} runtime={runtime} hir_hooks={hooks} external_private_fields=true real_nullable=true whole_nullable_copy=true no_private_field_access=true analysis_sha256={sha}");

public enum ProbeEnum : int { Min = int.MinValue, Negative = -1, Zero = 0, One = 1, Max = int.MaxValue }

sealed class Fixture
{
    public readonly SigFactory Sigs = new();
    public readonly Type ClrType;
    public readonly TypeDef Definition;
    public readonly TypeSig Type;
    public readonly TypeLayout Layout;
    public HExpr Value;
    public TypeSig ArgumentType;
    public MethodDef Getter0 => _proof[Definition.Fields[0]];
    private readonly Dictionary<FieldDef, MethodDef> _proof = [];
    private readonly Dictionary<MethodDef, MethodInfo> _methods = [];
    private readonly Dictionary<FieldDef, FieldInfo> _fields = [];
    private int _nextType = 10;

    public Fixture(Type clr)
    {
        ClrType = clr;
        Type definition = clr.IsConstructedGenericType ? clr.GetGenericTypeDefinition() : clr;
        Definition = new TypeDef { Index = 1, Name = definition.Name, Namespace = definition.Namespace ?? "",
            Flags = (uint)definition.Attributes, IsValueType = true, Assembly = new AssemblyModel { Name = definition.Assembly.GetName().Name! } };
        Definition.Sig = Sigs.TypeDef(Definition);
        var parameters = definition.IsGenericTypeDefinition ? definition.GetGenericArguments() : [];
        Definition.GenericParameters = parameters.Select((p, i) => new GenericParam { Index = i + 1,
            Position = i, Name = p.Name, OwnerType = Definition }).ToArray();
        TypeSig[] arguments = clr.IsConstructedGenericType ? clr.GenericTypeArguments.Select(Sig).ToArray() : [];
        Type = arguments.Length == 0 ? Definition.Sig : Sigs.GenericInst(Definition, arguments);
        Value = new HArg(0) { Type = Type };
        ArgumentType = Type;

        FieldInfo[] nativeFields = definition.GetFields(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance)
            .OrderBy(f => f.MetadataToken).ToArray();
        Definition.Fields = nativeFields.Select((f, i) => new FieldDef { Index = i, Name = f.Name,
            DeclaringType = Definition, Type = Sig(f.FieldType), Attrs = (ushort)f.Attributes }).ToArray();
        var slots = new List<FieldSlot>();
        int end = 0, align = 1;
        for (int i = 0; i < nativeFields.Length; i++)
        {
            FieldInfo closedField = clr.GetFields(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance)
                .Single(f => f.MetadataToken == nativeFields[i].MetadataToken);
            _fields.Add(Definition.Fields[i], closedField);
            TypeSig fieldType = Sigs.Substitute(Definition.Fields[i].Type, arguments, []);
            int width = closedField.FieldType == typeof(bool) ? 1 : closedField.FieldType == typeof(int) || closedField.FieldType.IsEnum ? 4 :
                throw new Exception("Fixture has an unexpected scalar field.");
            end = (end + width - 1) / width * width;
            slots.Add(new FieldSlot(Definition.Fields[i], fieldType, end, width));
            end += width; align = Math.Max(align, width);
        }
        Layout = new TypeLayout { Known = true, Size = (end + align - 1) / align * align, DataSize = end,
            Align = align, Fields = slots.ToArray() };

        var methods = new List<MethodDef>();
        foreach (MethodInfo method in definition.GetMethods(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.DeclaredOnly))
        {
            if (method.GetParameters().Length != 0 || method.IsGenericMethod || method.IsVirtual) continue;
            byte[]? il = method.GetMethodBody()?.GetILAsByteArray();
            // Independent CLR proof: exactly ldarg.0; ldfld the matching metadata field; ret. A throwing
            // Nullable<T>.Value accessor cannot enter this table merely because its return type matches.
            if (il is not { Length: 7 } || il[0] != 0x02 || il[1] != 0x7b || il[6] != 0x2a) continue;
            int token = BinaryPrimitives.ReadInt32LittleEndian(il.AsSpan(2, 4));
            FieldInfo? read = method.Module.ResolveField(token, parameters, null);
            int index = Array.FindIndex(nativeFields, f => read != null && f.MetadataToken == read.MetadataToken && f.Module == read.Module);
            if (index < 0) continue;
            var recovered = new MethodDef { Name = method.Name, DeclaringType = Definition, ReturnType = Sig(method.ReturnType),
                Flags = (ushort)method.Attributes, Token = (uint)method.MetadataToken };
            methods.Add(recovered);
            MethodInfo closedMethod = clr.GetMethods(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.DeclaredOnly)
                .Single(m => m.MetadataToken == method.MetadataToken);
            _methods.Add(recovered, closedMethod);
            if (method.IsPublic) _proof.TryAdd(Definition.Fields[index], recovered);
        }
        Definition.Methods = methods.ToArray();
    }

    private TypeSig Sig(Type type)
    {
        if (type.IsGenericParameter) return Sigs.GenericParam(Definition.GenericParameters[type.GenericParameterPosition]);
        if (type == typeof(bool)) return Sigs.Primitive(Il2CppTypeEnum.Boolean);
        if (type == typeof(int)) return Sigs.Primitive(Il2CppTypeEnum.I4);
        if (type.IsEnum)
        {
            var e = new TypeDef { Index = _nextType++, Name = type.Name, Flags = (uint)type.Attributes,
                IsValueType = true, IsEnum = true, EnumUnderlyingType = Sigs.Primitive(Il2CppTypeEnum.I4),
                Assembly = new AssemblyModel { Name = type.Assembly.GetName().Name! } };
            e.Sig = Sigs.TypeDef(e);
            return e.Sig;
        }
        throw new Exception("Unexpected fixture signature " + type);
    }

    public HExpr? Read(int offset, int size, bool proof = true) =>
        ScalarAggregateProjections.Read(Value, offset, size, _ => Layout, Sigs,
            field => proof && _proof.TryGetValue(field, out MethodDef? getter) ? getter : null,
            index => index == 0 ? ArgumentType : null);
    public bool Whole(int bits) => ScalarAggregateProjections.WholeValue(Value, bits, _ => Layout, Sigs,
        index => index == 0 ? ArgumentType : null);
    internal IEnumerable<KeyValuePair<FieldDef, MethodDef>> ProvenGetters => _proof;

    public Func<TValue, TResult> Compile<TValue, TResult>(HExpr expression)
    {
        if (typeof(TValue) != ClrType) throw new Exception("Wrong CLR fixture input.");
        var parameter = Expression.Parameter(typeof(TValue), "value");
        Expression Lower(HExpr e)
        {
            if (e is HArg { Index: 0 }) return parameter;
            if (e is HCall { This: { } receiver, Arguments.Length: 0 } call)
            {
                MethodInfo method = _methods[call.Method];
                if (!method.IsPublic || method.IsStatic || method.IsVirtual || method.DeclaringType!.Assembly == Assembly.GetExecutingAssembly())
                    throw new Exception("Projection attempted inaccessible or same-assembly fixture call.");
                return Expression.Call(Lower(receiver), method);
            }
            if (e is HField { Object: { } receiverField } field)
            {
                FieldInfo actual = _fields[field.Field];
                if (!actual.IsPublic) throw new Exception("Projection attempted private ldfld.");
                return Expression.Field(Lower(receiverField), actual);
            }
            throw new Exception("Unexpected scalar projection node " + e.GetType().Name);
        }
        return Expression.Lambda<Func<TValue, TResult>>(Lower(expression), parameter).Compile();
    }
}
