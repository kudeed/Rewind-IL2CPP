using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class Fixture
{
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Owner;
    internal readonly MethodDef Caller, Accessor;
    internal readonly FieldDef Buffer;
    internal readonly TypeSig I4, I8, U8, Bool, Pointer;
    internal readonly HMethod Body;
    internal HBlock Use = null!;
    internal int At;
    internal HExpr Actual = null!;
    internal HVar Source = null!, Capture = null!, Index = null!, Cursor = null!, Count = null!,
        IndexNext = null!, CursorNext = null!, Limit = null!, Total = null!;
    internal HBlock Entry = null!, Preheader = null!, Header = null!, Back = null!, Exit = null!;
    internal HConv Expected => new(HConvKind.I8, new HArg(0) { Type = I4 }) { Type = I8 };
    internal readonly long Stride;

    internal Fixture(bool loop = false, long stride = 12)
    {
        Stride = stride;
        var image = new Image();
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        var meta = typeof(MetadataFile).GetConstructor(flags, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(flags, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)meta.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        I4 = Model.Sigs.Primitive(Il2CppTypeEnum.I4); I8 = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        U8 = Model.Sigs.Primitive(Il2CppTypeEnum.U8); Bool = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        Pointer = Model.Sigs.Pointer(I4);
        var assembly = new AssemblyModel { Name = "InlinePointerFixture" };
        Owner = new TypeDef { Name = "Access", Namespace = "InlinePointerFixture", Flags = 1, Assembly = assembly };
        Owner.Sig = Model.Sigs.TypeDef(Owner);
        Caller = new MethodDef { Name = "Run", DeclaringType = Owner, ReturnType = I4, Flags = MethodDef.Static | 6,
            Parameters = [new ParamDef { Name = "first", Position = 0, Type = I4 },
                new ParamDef { Name = "second", Position = 1, Type = I4 }] };
        Accessor = new MethodDef { Name = "ReadIndex", DeclaringType = Owner, ReturnType = I4, Flags = MethodDef.Static | 6,
            Parameters = [new ParamDef { Name = "index", Position = 0, Type = I4 }] };
        Buffer = new FieldDef { Name = "Buffer", DeclaringType = Owner, Type = Pointer, Attrs = FieldDef.Static | 6 };
        Owner.Methods = [Caller, Accessor]; Owner.Fields = [Buffer];
        Model.Types = [Owner]; assembly.Types = [Owner]; Model.Assemblies = [assembly];
        Model.Methods = [Caller, Accessor]; Model.Fields = [Buffer];
        Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        Body = new HMethod { Method = Caller };
        if (loop) Loop(stride); else Snapshot();
    }

    internal HLocal L(HVar variable) => new(variable) { Type = variable.Type };
    internal HConst C(long value, TypeSig? type = null) =>
        new(type == I4 ? (object)(int)value : value, type ?? I8);
    internal HVar V(string name, TypeSig type)
    { var value = new HVar { Name = name, Type = type, Index = Body.Locals.Count }; Body.Locals.Add(value); return value; }
    internal HBinary Add(HExpr left, HExpr right, TypeSig type) => new(HBinaryOp.Add, left, right) { Type = type };
    internal HBlock Block() { var block = new HBlock { Id = Body.Blocks.Count }; Body.Blocks.Add(block); return block; }
    internal HExpr Read(HExpr index)
    {
        var pointer = new HField { Field = Buffer, Type = Pointer };
        var offset = new HBinary(HBinaryOp.Mul, index, C(Stride)) { Type = I8 };
        return new HDeref(new HBinary(HBinaryOp.Add, pointer, offset) { Type = Pointer }) { Type = I4 };
    }

    private void Snapshot()
    {
        Source = V("source", I4); Capture = V("captured", I8);
        Entry = Block(); var changed = Block(); Use = Block();
        Entry.Statements.Add(new HAssign(L(Source), new HArg(0) { Type = I4 }));
        Entry.Statements.Add(new HAssign(L(Capture), new HConv(HConvKind.I8, L(Source)) { Type = I8 }));
        Entry.Statements.Add(new HJump(changed));
        changed.Statements.Add(new HAssign(L(Source), new HArg(1) { Type = I4 }));
        changed.Statements.Add(new HJump(Use));
        Actual = L(Capture); At = 0;
        Use.Statements.Add(new HEval(Read(Actual))); Use.Statements.Add(new HReturn(C(0, I4)));
    }

    private void Loop(long stride)
    {
        Count = V("count", I4); Index = V("index", I4); Cursor = V("cursor", I8);
        IndexNext = V("nextIndex", I4); CursorNext = V("nextCursor", I8);
        Limit = V("limit", U8); Total = V("total", I4);
        HVar unsignedCount = V("wideCount", U8);
        Entry = Block(); Preheader = Block(); Header = Block(); Use = Block(); Back = Block(); Exit = Block();
        Entry.Statements.Add(new HAssign(L(Count), new HArg(0) { Type = I4 }));
        Entry.Statements.Add(new HAssign(L(unsignedCount), new HConv(HConvKind.U8, L(Count)) { Type = U8 }));
        Entry.Statements.Add(new HAssign(L(Total), C(0, I4)));
        Entry.Statements.Add(new HBranch(new HCompare(HCompareOp.Lt, L(Count), C(2, I4)) { Type = Bool }, Exit, Preheader));
        HExpr extent = stride == 12 ? new HBinary(HBinaryOp.Shl,
            Add(L(unsignedCount), new HBinary(HBinaryOp.Shl, L(unsignedCount), C(1, I4)) { Type = U8 }, U8),
            C(2, I4)) { Type = U8 } :
            new HBinary(HBinaryOp.Mul, L(unsignedCount), C(stride)) { Type = U8 };
        Preheader.Statements.Add(new HAssign(L(Limit), extent));
        Preheader.Statements.Add(new HAssign(L(Cursor), C(0)));
        Preheader.Statements.Add(new HAssign(L(Index), C(0, I4)));
        Preheader.Statements.Add(new HJump(Header));
        Header.Statements.Add(new HJump(Use));
        Use.Statements.Add(new HAssign(L(IndexNext), Add(L(Index), C(1, I4), I4)));
        Use.Statements.Add(new HAssign(L(CursorNext), Add(L(Cursor), C(stride), I8)));
        Actual = new HConv(HConvKind.U8, L(Index)) { Type = U8 }; At = Use.Statements.Count;
        Use.Statements.Add(new HEval(Read(Actual)));
        Use.Statements.Add(new HBranch(new HCompare(HCompareOp.Ne, L(Limit), L(CursorNext)) { Type = Bool }, Back, Exit));
        Back.Statements.Add(new HAssign(L(Cursor), L(CursorNext)));
        Back.Statements.Add(new HAssign(L(Index), L(IndexNext)));
        Back.Statements.Add(new HJump(Header));
        Exit.Statements.Add(new HReturn(L(Total)));
    }

    internal HExpr? Argument() => InlinePointerIndexes.Argument(Expected, Actual, Accessor, Body,
        Use.Statements, At, Model.Sigs);

    internal HExpr? Match(bool pointerAddress = true)
    {
        var owner = new InlineFolding(new MethodPipeline(Analysis), Analysis);
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        typeof(InlineFolding).GetField("_currentHir", hidden)!.SetValue(owner, Body);
        Type templateType = typeof(InlineFolding).GetNestedType("Template", BindingFlags.NonPublic)!;
        object template = Activator.CreateInstance(templateType, true)!;
        templateType.GetField("Method")!.SetValue(template, Accessor);
        Type countsType = typeof(InlineFolding).GetNestedType("Counts", BindingFlags.NonPublic)!;
        object counts = countsType.GetMethod("Of")!.Invoke(null, [Body])!;
        Type unifierType = typeof(InlineFolding).GetNestedType("Unifier", BindingFlags.NonPublic)!;
        object unifier = Activator.CreateInstance(unifierType, BindingFlags.Instance | BindingFlags.Public |
            BindingFlags.NonPublic, null, [owner, template, Use.Statements, counts], null)!;
        unifierType.GetField("At")!.SetValue(unifier, At);
        HExpr expected = pointerAddress ? Read(Expected) : Expected;
        HExpr actual = pointerAddress ? Read(Actual) : Actual;
        bool matched = (bool)unifierType.GetMethod("Expression")!.Invoke(unifier, [expected, actual])!;
        if (!matched) return null;
        HExpr?[] bound = (HExpr?[])unifierType.GetField("Arguments")!.GetValue(unifier)!;
        Program.Check(((HashSet<int>)unifierType.GetField("Consumed")!.GetValue(unifier)!).Count == 0,
            "matching does not consume or move the original snapshot");
        Program.Check(((List<int>)unifierType.GetField("Order")!.GetValue(unifier)!).SequenceEqual(new[] { 0 }),
            "normal argument binding order retained");
        return bound[0];
    }

    internal HMethod Runtime(HExpr argument, bool loop)
    {
        var call = new HCall { Method = Accessor, Type = I4, Arguments = [argument] };
        Use.Statements[At] = loop ? new HAssign(L(Total), Add(L(Total), call, I4)) : new HEval(C(0, I4));
        if (!loop) Use.Statements[^1] = new HReturn(call);
        return Body;
    }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
