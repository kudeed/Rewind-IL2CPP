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
    internal const ulong Anchor = 0x41010;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeSig Bool, Void, Short, Integer, NativeResult, SiteResult;
    internal readonly TypeDef Owner, TaskOwner, Producer, User, ReferenceItem;
    internal readonly TypeSig NativeOwner, SiteOwner, NativeTask, SiteTask, NativeProducer, SiteProducer;
    internal readonly FieldDef Task, Source, Result, Token;
    internal readonly MethodDef Wrapper, Consume, Trail;
    internal readonly HMethod TemplateBody, Caller;
    internal readonly HVar Receiver, ActualSource, TemplateSource;
    internal readonly HBlock Entry, Empty, Nonempty, Join, TemplateEntry, TemplateEmpty, TemplateNonempty;
    internal readonly HCall ActualCall, ReturnedCall;
    internal readonly bool Generic, Nested;
    internal readonly List<(string Phase, string Gate, ulong? Anchor)> Events = [];
    private readonly TypeSig[] _nativeArguments, _siteArguments;

    internal Fixture(bool generic = false, bool reference = false, bool nested = true, bool heldReturn = false,
        bool sharedReference = false, bool floating = false)
    {
        Generic = generic; Nested = nested;
        var image = new Image();
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        var meta = typeof(MetadataFile).GetConstructor(hidden, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(hidden, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)meta.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        Bool = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean); Void = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        Short = Model.Sigs.Primitive(Il2CppTypeEnum.I2); Integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        var foreign = new AssemblyModel { Name = "ReturnProjectionLibrary" };
        var consumer = new AssemblyModel { Name = "ReturnProjectionCaller" };
        TypeDef Type(int index, string name, bool value, AssemblyModel assembly)
        {
            var type = new TypeDef { Index = index, Name = name, Namespace = "DiscardedReturnFixture", Assembly = assembly,
                Flags = value ? 0x109u : 1u, IsValueType = value, Token = (uint)(0x02000001 + index) };
            type.Sig = Model.Sigs.TypeDef(type);
            return type;
        }
        Owner = Type(0, "Packet", true, foreign); TaskOwner = nested ? Type(1, "Payload", true, foreign) : Owner;
        Producer = Type(2, "Source", false, foreign); User = Type(3, "Caller", false, consumer);
        ReferenceItem = Type(4, "Item", false, foreign);
        SiteResult = reference ? ReferenceItem.Sig : floating ? Model.Sigs.Primitive(Il2CppTypeEnum.R8) : Bool;
        NativeResult = sharedReference ? Model.Sigs.Primitive(Il2CppTypeEnum.Object) : SiteResult;
        TypeSig Parameter(TypeDef owner, int index)
        {
            var parameter = new GenericParam { Index = index, Name = "T", Position = 0, OwnerType = owner };
            owner.GenericParameters = [parameter]; return Model.Sigs.GenericParam(parameter);
        }
        TypeSig ownerParameter = generic ? Parameter(Owner, 0) : SiteResult;
        TypeSig taskParameter = nested && generic ? Parameter(TaskOwner, 1) : ownerParameter;
        TypeSig sourceParameter = generic ? Parameter(Producer, 2) : SiteResult;
        TypeSig Closed(TypeDef definition, TypeSig argument) => generic ? Model.Sigs.GenericInst(definition, [argument]) : definition.Sig;
        NativeOwner = Closed(Owner, NativeResult); SiteOwner = Closed(Owner, SiteResult);
        NativeTask = Closed(TaskOwner, NativeResult); SiteTask = Closed(TaskOwner, SiteResult);
        NativeProducer = Closed(Producer, NativeResult); SiteProducer = Closed(Producer, SiteResult);
        _nativeArguments = generic ? [NativeResult] : []; _siteArguments = generic ? [SiteResult] : [];
        FieldDef Field(int index, TypeDef owner, string name, TypeSig type, int offset) =>
            new() { Index = index, Token = (uint)(0x04000001 + index), Name = name, DeclaringType = owner,
                Type = type, Offset = offset, Attrs = 1 | FieldDef.InitOnly };
        Task = Field(0, Owner, "contents", Closed(TaskOwner, ownerParameter), 16);
        Source = Field(1, TaskOwner, "source", Closed(Producer, taskParameter), 16);
        Result = Field(2, TaskOwner, "fallback", taskParameter, 24);
        Token = Field(3, TaskOwner, "token", Short, 32);
        TaskOwner.Fields = [Source, Result, Token]; if (nested) Owner.Fields = [Task];
        Wrapper = new MethodDef { Index = 0, Token = 0x06000101, Name = "Read", Flags = 6,
            DeclaringType = Owner, ReturnType = ownerParameter };
        Consume = new MethodDef { Index = 1, Token = 0x06000102, Name = "Consume", Flags = 6 | MethodDef.Virtual,
            DeclaringType = Producer, ReturnType = sourceParameter,
            Parameters = [new ParamDef { Position = 0, Name = "token", Type = Short }] };
        Trail = new MethodDef { Index = 2, Token = 0x06000103, Name = "Trail", Flags = 6 | MethodDef.Static,
            DeclaringType = User, ReturnType = Void };
        var caller = new MethodDef { Index = 3, Token = 0x06000104, Name = "Run", Flags = 6 | MethodDef.Static,
            DeclaringType = User, ReturnType = Void, Parameters = [new ParamDef { Position = 0, Name = "packet", Type = SiteOwner }] };
        Owner.Methods = [Wrapper]; Producer.Methods = [Consume]; User.Methods = [Trail, caller];
        var types = new[] { Owner, TaskOwner, Producer, User, ReferenceItem }.Distinct().ToArray();
        foreign.Types = types.Where(t => t.Assembly == foreign).ToList(); consumer.Types = [User];
        Model.Types = types; Model.Assemblies = [foreign, consumer]; Model.Methods = [Wrapper, Consume, Trail, caller];
        Model.Fields = types.SelectMany(t => t.Fields).ToArray();
        Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());

        TemplateBody = new HMethod { Method = Wrapper };
        TemplateSource = Variable(TemplateBody, "source", NativeProducer);
        TemplateEntry = Block(TemplateBody); TemplateEmpty = Block(TemplateBody); TemplateNonempty = Block(TemplateBody);
        TemplateEntry.Statements.Add(new HAssign(L(TemplateSource), Read(Source, true)) { Address = 0x51000 });
        TemplateEntry.Statements.Add(new HBranch(Null(L(TemplateSource)), TemplateEmpty, TemplateNonempty) { Address = 0x51004 });
        TemplateEmpty.Statements.Add(new HReturn(Read(Result, true)) { Address = 0x51008 });
        ReturnedCall = Call(L(TemplateSource), Read(Token, true), true);
        if (heldReturn)
        {
            HVar temporary = Variable(TemplateBody, "returnValue", NativeResult);
            TemplateNonempty.Statements.Add(new HAssign(L(temporary), ReturnedCall) { Address = 0x5100C });
            TemplateNonempty.Statements.Add(new HReturn(L(temporary)) { Address = 0x51010 });
        }
        else TemplateNonempty.Statements.Add(new HReturn(ReturnedCall) { Address = 0x5100C });

        Caller = new HMethod { Method = caller };
        Receiver = Variable(Caller, "packet", SiteOwner); ActualSource = Variable(Caller, "source", SiteProducer);
        HBlock prefix = Block(Caller); Entry = Block(Caller); Empty = Block(Caller); Nonempty = Block(Caller); Join = Block(Caller);
        prefix.Statements.Add(new HAssign(L(Receiver), new HArg(0) { Type = SiteOwner }) { Address = 0x41000 });
        prefix.Statements.Add(new HJump(Entry) { Address = 0x41004 });
        Entry.Statements.Add(new HAssign(L(ActualSource), Read(Source, false)) { Address = Anchor });
        Entry.Statements.Add(new HBranch(Null(L(ActualSource)), Empty, Nonempty) { Address = 0x41014 });
        Empty.Statements.Add(new HJump(Join) { Address = 0x41018 });
        ActualCall = Call(L(ActualSource), Read(Token, false), false);
        Nonempty.Statements.Add(new HEval(ActualCall) { Address = 0x4101C });
        Nonempty.Statements.Add(new HJump(Join) { Address = 0x41020 });
        Join.Statements.Add(new HEval(new HCall { Method = Trail, Type = Void }) { Address = 0x41024 });
        Join.Statements.Add(new HReturn(null) { Address = 0x41028 });
    }

    internal HLocal L(HVar variable) => new(variable) { Type = variable.Type };
    internal HVar Variable(HMethod body, string name, TypeSig type)
    { var variable = new HVar { Name = name, Type = type, Index = body.Locals.Count }; body.Locals.Add(variable); return variable; }
    internal HBlock Block(HMethod body)
    { var block = new HBlock { Id = body.Blocks.Count }; body.Blocks.Add(block); return block; }
    internal HCompare Null(HExpr source) => new(HCompareOp.Eq, source, new HConst(null, source.Type)) { Type = Bool };
    internal HField Read(FieldDef field, bool template)
    {
        TypeSig owner = template ? NativeOwner : SiteOwner, task = template ? NativeTask : SiteTask;
        HExpr root = template ? new HArg(-1) { Type = owner } : L(Receiver);
        if (Nested) root = new HField { Object = root, Field = Task, DeclaringType = owner, Type = task };
        TypeSig type = field == Source ? template ? NativeProducer : SiteProducer : field == Token ? Short : template ? NativeResult : SiteResult;
        return new HField { Object = root, Field = field, DeclaringType = task, Type = type };
    }
    internal HCall Call(HExpr source, HExpr token, bool template) => new()
    { Method = Consume, This = source, Arguments = [token], Virtual = true,
        DeclaringType = Generic ? template ? NativeProducer : SiteProducer : null,
        Type = template ? NativeResult : SiteResult };

    internal bool Fold(bool ordinaryOnly = false, bool observe = true)
    {
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        var inline = new InlineFolding(new MethodPipeline(Analysis), Analysis);
        typeof(InlineFolding).GetField("_currentHir", hidden)!.SetValue(inline, Caller);
        typeof(InlineFolding).GetField("_current", hidden)!.SetValue(inline, Caller.Method);
        object? template = typeof(InlineFolding).GetMethod("MakeFlow", BindingFlags.Static | BindingFlags.NonPublic)!
            .Invoke(null, [Wrapper, TemplateBody]);
        if (template == null) return false;
        Type type = template.GetType();
        type.GetField("ClassArguments")!.SetValue(template, _nativeArguments);
        type.GetField("SiteArguments")!.SetValue(template, _siteArguments);
        type.GetField("Declaring")!.SetValue(template, Generic ? SiteOwner : null);
        Type countsType = typeof(InlineFolding).GetNestedType("Counts", BindingFlags.NonPublic)!;
        object counts = countsType.GetMethod("Of")!.Invoke(null, [Caller])!;
        var observer = InlineFolding.DiscardedResultObserver;
        var selector = InlineFolding.DiscardedResultSelector;
        if (observe)
        {
            InlineFolding.DiscardedResultSelector = (method, _) => ReferenceEquals(method, Caller.Method);
            InlineFolding.DiscardedResultObserver = (method, target, key, pc, phase, gate) =>
            {
                Program.Check(ReferenceEquals(method, Caller.Method) && ReferenceEquals(target, Wrapper), "observer exact original identities");
                Program.Check(key == SiteOwner.Key, "observer exact closed owner key");
                Events.Add((phase, gate, pc));
            };
        }
        try
        {
            string name = ordinaryOnly ? "TryFoldFlowCore" : "TryFoldFlow";
            object?[] args = ordinaryOnly ? [Caller, Entry, 0, template, counts, null] : [Caller, Entry, 0, template, counts];
            return (bool)typeof(InlineFolding).GetMethod(name, hidden)!.Invoke(inline, args)!;
        }
        catch (TargetInvocationException error) when (error.InnerException != null)
        { System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(error.InnerException).Throw(); throw; }
        finally
        {
            InlineFolding.DiscardedResultObserver = observer;
            InlineFolding.DiscardedResultSelector = selector;
        }
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
