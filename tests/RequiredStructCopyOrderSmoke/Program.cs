using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Exact original binary and metadata schema required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "struct-copy-order-original-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var assembly = new AssemblyModel { Name = "RequiredStructCopyOrder231" };
var integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var @void = model.Sigs.Primitive(Il2CppTypeEnum.Void);
var owner = new TypeDef { Name = "Fixture231", Index = -2310, Assembly = assembly };
owner.Sig = model.Sigs.TypeDef(owner);
TypeSig Structure(string name, int index, params (string Name, TypeSig Type)[] fields)
{
    var type = new TypeDef { Name = name, Index = index, Assembly = assembly, IsValueType = true };
    type.Sig = model.Sigs.TypeDef(type);
    type.Fields = fields.Select((f, i) => new FieldDef { Name = f.Name, DeclaringType = type, Type = f.Type, Attrs = 6, Offset = 16 + i * 4 }).ToArray();
    return type.Sig;
}
var triple = Structure("Triple231", -2311, ("x", integer), ("y", integer), ("z", integer));
var outer = Structure("Outer231", -2312, ("part", triple), ("tag", integer));
var noop = new MethodDef { Name = "ObserveOrMutate231", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = @void };
var fold = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.StructFolding", true)!.GetMethod("FoldBlock", BindingFlags.Static | BindingFlags.NonPublic)!;
void Check(bool value, string message) { if (!value) throw new InvalidDataException(message); }
HLocal Local(HVar v) => new(v) { Type = v.Type };
HField Field(HExpr value, string name)
{
    var field = value.Type!.Definition!.Fields.Single(f => f.Name == name);
    return new HField { Object = value, Field = field, DeclaringType = value.Type, Type = field.Type };
}
foreach (string mode in new[] { "contiguous", "unrelated-pure-temp", "destination-read", "destination-read-twice", "nested-read", "alias-read", "alias-call", "address-call", "source-write", "try-call" })
{
    bool nested = mode == "nested-read";
    var src = new HVar { Index = 0, Name = "source", Type = nested ? outer : triple };
    var dst = new HVar { Index = 1, Name = "destination", Type = src.Type, AddressTaken = mode.StartsWith("alias-", StringComparison.Ordinal) || mode == "address-call" };
    var observed = new HVar { Index = 2, Name = "observed", Type = integer };
    var pointer = new HVar { Index = 3, Name = "originalAlias", Type = model.Sigs.ByRef(triple) };
    var block = new HBlock { Id = 0, Scope = mode == "try-call" ? 0 : -1 };
    var method = new HMethod { Method = new MethodDef { Name = "Case231", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = integer }, Blocks = [block], Locals = [src, dst, observed, pointer] };
    HExpr Source() => nested ? Field(Local(src), "part") : Local(src);
    HExpr Destination() => nested ? Field(Local(dst), "part") : Local(dst);
    HAssign Store(string field) => new(Field(Destination(), field), Field(Source(), field));
    if (mode.StartsWith("alias-", StringComparison.Ordinal))
        block.Statements.Add(new HAssign(Local(pointer), new HAddressOf(Destination()) { Type = pointer.Type }));
    var first = Store("x"); block.Statements.Add(first);
    HStmt? barrier = mode switch
    {
        "unrelated-pure-temp" => new HAssign(Local(observed), new HConst(73, integer)),
        "destination-read" or "destination-read-twice" or "nested-read" => new HAssign(Local(observed), Field(Destination(), "x")),
        "alias-read" => new HAssign(Local(observed), Field(new HDeref(Local(pointer)) { Type = triple }, "x")),
        "alias-call" or "try-call" => new HEval(new HCall { Method = noop, Arguments = [], Type = @void }),
        "address-call" => new HEval(new HCall { Method = noop, Arguments = [new HAddressOf(Destination()) { Type = model.Sigs.ByRef(triple) }], Type = @void }),
        "source-write" => new HAssign(Field(Source(), "x"), new HConst(99, integer)),
        _ => null,
    };
    if (barrier != null) block.Statements.Add(barrier);
    block.Statements.Add(Store("y")); block.Statements.Add(Store("z"));
    if (mode == "destination-read-twice") block.Statements.Add(new HAssign(Field(Destination(), "x"), Local(observed)));
    block.Statements.Add(new HReturn(mode is "destination-read" or "destination-read-twice" or "nested-read" or "alias-read" or "unrelated-pure-temp" ? Local(observed) : new HConst(0, integer)));
    var original = block.Statements.ToArray();
    fold.Invoke(null, [method, block, analysis, null!]);
    bool allowed = mode is "contiguous" or "unrelated-pure-temp";
    var whole = block.Statements.OfType<HAssign>().Where(a => a.Target is HLocal l && ReferenceEquals(l.Variable, dst) && a.Value is HLocal source && ReferenceEquals(source.Variable, src)).ToArray();
    if (allowed)
    {
        Check(whole.Length == 1 && !block.Statements.Contains(first), "Unobserved complete copy should fold: " + mode);
        if (barrier != null) Check(block.Statements.Contains(barrier) && block.Statements.IndexOf(barrier) < block.Statements.IndexOf(whole[0]), "Independent pure value changed position");
    }
    else
    {
        Check(whole.Length == 0 && block.Statements.Contains(first) && barrier != null && block.Statements.Contains(barrier) &&
            block.Statements.IndexOf(first) < block.Statements.IndexOf(barrier), "A field store crossed an observation/alias/call/source barrier: " + mode);
        Check(original.SequenceEqual(block.Statements), "Rejected folding changed original expressions or order: " + mode);
    }
}
Console.WriteLine("STRUCT_COPY_ORDER_PASS contiguous unobserved-positive direct-nested-temporary-read byref-alias-call address-escape source-write try-call-negative");
