using System.Collections.Concurrent;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal sealed class ClassInitFixture
{
    private const ulong Slot = 0x5000;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Owner, Target, RuntimeOwner, Handle, ObjectRoot;
    internal readonly MethodDef Caller, Run, Before, After;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1300 };
    internal readonly List<Node> ConstructorCalls = [];
    private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x1300 };

    internal ClassInitFixture(ClassInitImage image, Helpers helpers, string mode)
    {
        Model = EmptyModel(image);
        TypeSig nothing = Model.Sigs.Primitive(Il2CppTypeEnum.Void), obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
        TypeSig i64 = Model.Sigs.Primitive(Il2CppTypeEnum.I8), i32 = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        var core = new AssemblyModel { Name = "mscorlib" };
        var assembly = new AssemblyModel { Name = "ClassInitFixture" };
        TypeDef Type(int index, string ns, string name, AssemblyModel owner)
        {
            var t = new TypeDef { Index = index, Namespace = ns, Name = name, Assembly = owner, Flags = 1, BaseType = obj };
            t.Sig = Model.Sigs.TypeDef(t); owner.Types.Add(t); return t;
        }
        ObjectRoot = Type(0, "System", "Object", core); ObjectRoot.BaseType = null;
        Owner = Type(1, "Fixture", "Host", assembly);
        RuntimeOwner = Type(2, "System.Runtime.CompilerServices", "RuntimeHelpers", core);
        Handle = Type(3, "System", "RuntimeTypeHandle", core); Handle.IsValueType = true;
        Handle.Sizes = new RawTypeSizes(24, 8, 0, 0);
        Target = Type(4, "Fixture", "Initialized", assembly);
        if (mode == "before-field-init") Target.Flags |= 0x100000;
        if (mode == "open-type") Target.GenericParameters = [new GenericParam { Name = "T", Position = 0 }];
        Run = new MethodDef { Index = 0, Name = "RunClassConstructor", DeclaringType = RuntimeOwner,
            Flags = MethodDef.Static | 6, ReturnType = nothing,
            Parameters = [new ParamDef { Position = 0, Name = "type", Type = Handle.Sig }] };
        RuntimeOwner.Methods = mode == "stripped-method" ? [] : [Run];
        if (mode == "private-method") Run.Flags = MethodDef.Static | 1;
        if (mode == "instance-method") Run.Flags &= unchecked((ushort)~MethodDef.Static);
        if (mode == "virtual-method") Run.Flags |= MethodDef.Virtual;
        if (mode == "wrong-return") Run.ReturnType = i64;
        if (mode == "wrong-handle") Run.Parameters[0].Type = i64;
        if (mode == "duplicate-method") RuntimeOwner.Methods = [Run, new MethodDef { Index = 4, Name = Run.Name,
            DeclaringType = RuntimeOwner, Flags = Run.Flags, ReturnType = nothing, Parameters = Run.Parameters }];
        if (mode == "foreign-runtime") RuntimeOwner.Assembly = new AssemblyModel { Name = "Game" };
        bool readReturn = mode is "live-x0" or "live-x1" or "live-fp" or "noncontiguous-result" or "direct-result";
        Caller = new MethodDef { Index = 1, Name = "Probe", DeclaringType = Owner, Flags = MethodDef.Static | 6,
            ReturnType = readReturn ? mode == "live-fp" ? i32 : i64 : nothing };
        Before = new MethodDef { Index = 2, Name = "Before", DeclaringType = Owner,
            Flags = MethodDef.Static | 6, ReturnType = nothing, Address = 0x7000 };
        After = new MethodDef { Index = 3, Name = "After", DeclaringType = Owner,
            Flags = MethodDef.Static | 6, ReturnType = nothing, Address = 0x7100 };
        Owner.Methods = [Caller, Before, After];
        Model.Types = [ObjectRoot, Owner, RuntimeOwner, Handle, Target];
        Model.Methods = mode == "stripped-method" ? [Caller, Before, After] : [Run, Caller, Before, After];
        foreach (MethodDef m in new[] { Before, After }) Model.MethodsByAddress[m.Address] = [m];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!.GetValue(Model)!;
        foreach (TypeDef t in Model.Types) names[t.ReflectionName] = t;
        if (mode == "missing-runtime-owner") names.Remove(RuntimeOwner.ReflectionName);
        if (mode == "missing-handle") names.Remove(Handle.ReflectionName);
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Program.Private)!.GetValue(Model)!;
        usages[Slot] = mode == "unknown-slot" ? null : mode == "non-type-slot"
            ? new MetadataUsage(UsageKind.StringLiteral, 0) { String = "not a class pointer" }
            : new MetadataUsage(UsageKind.TypeInfo, 0) { Type = Target.Sig };
        Analysis = new ProgramAnalysis(Model, helpers); Function.Blocks.Add(_block);
        Managed(Before);
        Node klass = Add(mode is "slot-address" or "null-pointer" ? Op.Const : Op.SlotValue,
            mode == "slot-width" ? VT.I32 : VT.I64);
        klass.Imm = mode == "null-pointer" ? 0 : (long)Slot;
        Node[] inputs = mode == "extra-argument" ? [klass, Constant(7)] : [klass];
        Node call = Add(mode == "tail" ? Op.TailCall : Op.Call, mode == "direct-result" ? VT.I64 : VT.None, inputs);
        call.Aux = new CallInfo { Target = Program.Wrapper,
            Slots = inputs.Select((_, index) => new ArgSlot(ArgSlotKind.IntReg, mode == "wrong-register" ? 1 : index)).ToList() };
        ConstructorCalls.Add(call);
        if (mode == "tail") return;
        Node? returned = null;
        if (readReturn && mode != "direct-result")
        {
            if (mode == "noncontiguous-result") Constant(27);
            returned = Add(Op.Proj, mode == "live-fp" ? VT.I32 : VT.I64, call);
            returned.Imm = mode == "live-x1" ? CallResult.IntReturn2 : mode == "live-fp" ? CallResult.FloatLane0 : CallResult.IntReturn;
        }
        if (mode == "direct-result") returned = call;
        if (mode == "duplicate")
        {
            Node second = Add(Op.Call, VT.None, klass);
            second.Aux = new CallInfo { Target = Program.Wrapper, Slots = [new(ArgSlotKind.IntReg, 0)] };
            ConstructorCalls.Add(second);
        }
        Managed(After);
        Add(Op.Return, VT.None, returned == null ? [] : [returned]);
    }

    private Node Add(Op op, VT type, params Node[] inputs)
    {
        Node n = Function.NewNode(op, type, _block, inputs); n.Addr = _block.Start + (ulong)_block.Nodes.Count * 4;
        _block.Nodes.Add(n); return n;
    }
    private Node Constant(long value) { Node n = Add(Op.Const, VT.I64); n.Imm = value; return n; }
    private void Managed(MethodDef method)
    {
        Node metadata = Constant(0); Node call = Add(Op.Call, VT.None, metadata);
        call.Aux = new CallInfo { Target = method.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
    }
    internal string Snapshot() => string.Join(";", Function.Blocks.SelectMany(b => b.Nodes).Select(n =>
        $"{n.Id}:{n.Op}:{n.Type}:{n.Imm}:{n.Addr}:{string.Join(',', n.In.Select(i => i.Id))}"));
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
    internal static Il2CppModel EmptyModel(NativeImage image)
    {
        var metadata = typeof(MetadataFile).GetConstructor(Program.Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(Program.Private, null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
    }
}
