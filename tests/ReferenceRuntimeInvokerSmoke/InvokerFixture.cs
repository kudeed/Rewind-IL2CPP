using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class InvokerFixture
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private readonly Il2CppModel model;
    private readonly ProgramAnalysis analysis;
    private readonly MethodDef caller;
    private readonly Function function;
    private readonly HashSet<GenericParam> own;
    private readonly string mode;
    internal readonly MethodDef Pop;
    internal readonly TypeSig ReturnType, ReceiverType;
    internal int BuildRounds;
    internal bool Settled;

    internal InvokerFixture(string mode)
    {
        this.mode = mode;
        var image = new InvokerImage(mode);
        var md = (MetadataFile)typeof(MetadataFile).GetConstructor(Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Private, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, MetaVersion.V31_1]);
        model = new Il2CppModel(image, md, binary);
        var assembly = new AssemblyModel { Name = "InvokerFixture", ImageName = "InvokerFixture.dll" };
        TypeDef Type(int index, string name, bool generic = false, bool value = false)
        {
            var type = new TypeDef { Index = index, Name = name, Namespace = "Fixture", Assembly = assembly,
                Flags = 1, IsValueType = value };
            type.Sig = model.Sigs.TypeDef(type);
            if (generic) type.GenericParameters = [new GenericParam { Index = index, Position = 0, Name = "T", OwnerType = type }];
            return type;
        }
        TypeDef owner = Type(1, "Owner`1", true), list = Type(2, "List`1", true), stack = Type(3, "Stack`1", true);
        TypeDef markers = Type(4, "Markers"), incompatible = Type(5, "Other"), valueType = Type(6, "Value", value: true);
        TypeSig t = model.Sigs.GenericParam(owner.GenericParameters[0]);
        own = [owner.GenericParameters[0]];
        TypeSig reference = model.Sigs.GenericInst(list, [mode is "open-reference" or "static-context-receiver" ? t : model.Sigs.Primitive(Il2CppTypeEnum.String)]);
        ReturnType = mode == "bare-generic-return" ? t : mode == "value-return" ? model.Sigs.Primitive(Il2CppTypeEnum.I8) : reference;
        ReceiverType = model.Sigs.GenericInst(stack, [ReturnType]);
        TypeSig voidType = model.Sigs.Primitive(Il2CppTypeEnum.Void), intType = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        Pop = new MethodDef { Index = 1, Name = "Pop", DeclaringType = stack, Flags = 6, Address = 0x1800,
            ReturnType = model.Sigs.GenericParam(stack.GenericParameters[0]) };
        if (mode == "foreign-return-owner") Pop.ReturnType = t;
        if (mode == "noncanonical-return-parameter") Pop.ReturnType = model.Sigs.GenericParam(new GenericParam
            { Index = 20, Position = 0, Name = "Foreign", OwnerType = stack });
        var wrong = new MethodDef { Index = 2, Name = "Wrong", DeclaringType = stack, Flags = 6, Address = 0x1804, ReturnType = Pop.ReturnType };
        var neighbour = new MethodDef { Index = 3, Name = "Neighbour", DeclaringType = stack, Flags = 6, Address = 0x1808, ReturnType = intType };
        MethodDef Marker(int index, string name, ulong address) => new() { Index = index, Name = name, Address = address,
            DeclaringType = markers, Flags = MethodDef.Static | 6, ReturnType = voidType };
        MethodDef before = Marker(4, "Before", 0x1810), after = Marker(5, "After", 0x1820);
        bool phi = mode is "phi-return" or "neighbor-snapshot";
        caller = new MethodDef { Index = 6, Name = "Get", DeclaringType = owner, Flags = MethodDef.Static | 6,
            ReturnType = mode == "wrong-caller-return" ? model.Sigs.Primitive(Il2CppTypeEnum.Object) : ReturnType,
            Parameters = [new ParamDef { Position = 0, Type = mode == "wrong-receiver" ? incompatible.Sig : ReceiverType },
                new ParamDef { Position = 1, Type = ReturnType }, new ParamDef { Position = 2, Type = intType }] };
        owner.Methods = [caller]; stack.Methods = [Pop, wrong, neighbour]; markers.Methods = [before, after];
        model.Types = [owner, list, stack, markers, incompatible, valueType]; model.Methods = [Pop, wrong, neighbour, before, after, caller];
        model.MethodsByAddress[before.Address] = [before]; model.MethodsByAddress[after.Address] = [after];
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Private)!.GetValue(model)!;
        void MethodSlot(ulong at, MethodDef method, TypeSig argument)
        {
            var inst = new MethodInst { Method = mode == "wrong-inst-method" && ReferenceEquals(method, Pop) ? wrong : method,
                ClassArguments = [argument] };
            usages[at] = new MetadataUsage(UsageKind.MethodRef, method.Index) { Method = method, MethodInst = inst };
        }
        MethodSlot(0x3000, Pop, ReturnType);
        MethodSlot(0x3008, mode == "wrong-method" ? wrong : Pop,
            mode == "wrong-instantiation" ? model.Sigs.Primitive(Il2CppTypeEnum.Object) : ReturnType);
        MethodSlot(0x3010, neighbour, ReturnType);
        if (mode == "static-context-receiver")
        {
            var pool = new FieldDef { Index = 0, Name = "Pool", DeclaringType = owner, Type = ReceiverType,
                Attrs = FieldDef.Static | 6, Offset = 0 };
            owner.Fields = [pool]; model.Fields = [pool];
            usages[0x3020] = new MetadataUsage(UsageKind.TypeInfo, owner.Index) { Type = model.Sigs.GenericInst(owner, [t]) };
            var ranges = new Dictionary<(string, uint), RgctxItem[]>
            {
                [(owner.Assembly.ImageName, owner.Token)] = [new RgctxItem(RgctxKind.Method, null,
                    new MethodInst { Method = Pop, ClassArguments = [ReturnType] })]
            };
            typeof(Il2CppModel).GetField("_rgctx", Private)!.SetValue(model, ranges);
        }
        analysis = new ProgramAnalysis(model, new RuntimeHelpers());
        var entry = new Block { Id = 0, Start = 0x1000, End = phi ? 0x1040UL : 0x1140UL };
        var main = phi ? new Block { Id = 1, Start = 0x1040, End = 0x1140 } : entry;
        function = new Function { Address = entry.Start, End = 0x1200, Regs = RegisterModel.Arm64, Blocks = [entry] };
        if (phi) function.Blocks.Add(main);
        Node Param(int index)
        {
            Node n = function.NewNode(Op.Param, VT.I64, null); n.Imm = index; function.Params[index] = n; return n;
        }
        Node receiver = Param(0), fallback = Param(1), condition = Param(2), sp = Param(function.Regs.StackPointer);
        Node Constant(long value, VT type = VT.I64) { Node n = function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
        Node Put(Block block, Op op, VT type, ulong pc, params Node[] inputs)
        {
            Node n = function.NewNode(op, type, block, inputs); n.Addr = pc; block.Nodes.Add(n); return n;
        }
        Node Slot(long at) { Node n = function.NewNode(Op.SlotValue, VT.I64, null); n.Imm = at; return n; }
        Node Address(Block block, long offset, ulong pc) => Put(block, Op.Add, VT.I64, pc, sp, Constant(offset));
        Node ReadField(Block block, Node record, long offset, ulong pc) => Put(block, Op.Load, VT.I64, pc,
            offset == 0 ? record : Put(block, Op.Add, VT.I64, pc, record, Constant(offset)));
        void Direct(Block block, MethodDef method, ulong pc)
        {
            Node call = Put(block, Op.Call, VT.None, pc, Constant(0));
            call.Aux = new CallInfo { Target = method.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        }
        void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        if (mode == "static-context-receiver")
            receiver = ReadField(main, ReadField(main, Slot(0x3020), analysis.Klass.StaticFields, 0x10C0), 0, 0x10C4);
        long cell = mode == "positive-cell" ? 8 : -40;
        Node result = mode == "dynamic-cell" ? Put(main, Op.Add, VT.I64, 0x10D0, sp, condition) : Address(main, cell, 0x10D0);
        if (mode is "zero-init" or "nonzero-initialize") Put(main, Op.Store, VT.None, 0x10D4, result, Constant(mode == "zero-init" ? 0 : 7));
        if (mode == "overlapping-write") Put(main, Op.Store, VT.None, 0x10D4, Address(main, cell + 4, 0x10D4), Constant(0, VT.I32));
        if (mode == "escaped-address") Put(main, Op.Store, VT.None, 0x10D4, Address(main, -24, 0x10D4), result);
        if (mode == "native-read-before")
        {
            Node pre = Put(main, Op.Load, VT.I64, 0x10D4, result);
            Put(main, Op.Store, VT.None, 0x10D8, Address(main, -24, 0x10D8), pre);
        }
        Direct(main, before, 0x10E0);
        Node record = Slot(0x3000), infoRecord = Slot(mode is "wrong-method" or "wrong-instantiation" ? 0x3008 : 0x3000);
        if (mode == "static-context-receiver")
        {
            Node ownClass = ReadField(main, Param(3), 32, 0x10E4);
            Node context = ReadField(main, ownClass, analysis.Klass.RgctxData, 0x10E8);
            record = infoRecord = ReadField(main, context, 0, 0x10EC);
        }
        Node code = ReadField(main, record, mode == "wrong-code-field" ? 8 : 0, mode == "static-context-receiver" ? 0x10F0UL : 0x10E8UL);
        Node invokerBase = mode == "rejected-absolute-chain" ? ReadField(main, Constant(0xDEAD0010), 0, 0x10EC) : infoRecord;
        Node invoker = ReadField(main, invokerBase, mode == "wrong-invoker-field" ? 24 : 16,
            mode == "static-context-receiver" ? 0x10F4UL : 0x10F0UL);
        var inputs = new List<Node> { invoker, code, infoRecord, receiver, Constant(mode == "nonempty-table" ? 1 : 0), result };
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 5).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        var captures = new Dictionary<Node, (int Slot, Node Address)>();
        bool snapshotMode = mode is "proven-snapshot" or "unproven-snapshot" or "rewritten-snapshot" or "snapshot-extra-user" or "neighbor-snapshot";
        if (snapshotMode)
        {
            Node address = Address(main, cell, 0x1100);
            Node snapshot = Put(main, Op.Load, VT.I64, 0x1100, address);
            inputs.Add(snapshot); slots.Add(new ArgSlot(ArgSlotKind.Stack, 1)); captures[snapshot] = (1, address);
            if (mode == "rewritten-snapshot") snapshot.In = [Address(main, cell, 0x1100)];
            if (mode == "snapshot-extra-user") Put(main, Op.Store, VT.None, 0x1100, Address(main, -24, 0x1100), snapshot);
        }
        if (mode == "promoted-snapshot")
        {
            Node stackParam = function.NewNode(Op.Param, VT.I64, null); stackParam.Imm = Function.StackParamBase - 48;
            function.StackParams[-48] = stackParam; inputs.Add(stackParam); slots.Add(new(ArgSlotKind.Stack, 0));
        }
        Node invocation = Put(main, Op.Call, VT.None, 0x1100, [.. inputs]);
        var info = new CallInfo { Indirect = true, Slots = slots }; invocation.Aux = info;
        if (mode != "unproven-snapshot")
            typeof(CallInfo).GetField("SpeculativeStackInputs", Private)!.SetValue(info, captures);
        if (mode == "intervening-effect") Direct(main, after, 0x1102);
        Block readBlock = main;
        if (mode == "cross-block-read")
        {
            readBlock = new Block { Id = 1, Start = 0x1140, End = 0x1180 }; function.Blocks.Add(readBlock);
            Edge(main, readBlock); Put(main, Op.Jump, VT.None, 0x1104);
        }
        Node read = Put(readBlock, Op.Load, VT.I64, 0x1104, Address(readBlock, cell, 0x1104));
        if (mode == "native-read-twice")
        {
            Node second = Put(readBlock, Op.Load, VT.I64, 0x1108, result);
            Put(readBlock, Op.Store, VT.None, 0x110C, Address(readBlock, -24, 0x110C), second);
        }
        if (mode == "used-register-result") { read = Put(readBlock, Op.Proj, VT.I64, 0x1104, invocation); read.Imm = CallResult.IntReturn; }
        if (mode == "numeric-result-use") read = Put(readBlock, Op.Add, VT.I64, 0x1108, read, Constant(1));
        Direct(readBlock, after, 0x1120);
        if (mode == "over-budget") for (int i = 0; i < 4096; i++) Put(main, Op.Add, VT.I64, 0x1124, Constant(i), Constant(1));
        if (phi)
        {
            var other = new Block { Id = 2, Start = 0x1140, End = 0x1180 };
            var join = new Block { Id = 3, Start = 0x1180, End = 0x1190 };
            function.Blocks.Add(other); function.Blocks.Add(join);
            Edge(entry, main); Edge(entry, other); Edge(main, join); Edge(other, join);
            Put(entry, Op.Branch, VT.None, 0x1030, Put(entry, Op.CmpNe, VT.I1, 0x1030, condition, Constant(0)));
            Put(main, Op.Jump, VT.None, 0x1130);
            if (mode == "neighbor-snapshot")
            {
                Node neighbourInfo = Slot(0x3010), target = ReadField(other, neighbourInfo, 0, 0x1150);
                Node address = Address(other, cell, 0x1160), snapshot = Put(other, Op.Load, VT.I64, 0x1160, address);
                Node neighbourCall = Put(other, Op.Call, VT.None, 0x1160, target, receiver, neighbourInfo, snapshot);
                var neighbourInfoNode = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.Target, 0),
                    new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.Stack, 1)] };
                neighbourCall.Aux = neighbourInfoNode;
                typeof(CallInfo).GetField("SpeculativeStackInputs", Private)!.SetValue(neighbourInfoNode,
                    new Dictionary<Node, (int Slot, Node Address)> { [snapshot] = (1, address) });
            }
            Put(other, Op.Jump, VT.None, 0x1170);
            Node merged = function.NewNode(Op.Phi, VT.I64, join, read, fallback); join.Phis.Add(merged);
            Put(join, Op.Return, VT.None, 0x1180, merged);
        }
        else Put(readBlock, Op.Return, VT.None, 0x1130, read);
    }

    internal void VerifyRejectedPrepassIsolation(Action<bool, string> check)
    {
        var ownField = typeof(HirBuilder).GetField("OwnParameters", BindingFlags.Static | BindingFlags.NonPublic)!;
        object? previous = ownField.GetValue(null);
        var oldReferences = analysis.Layouts.ReferenceParameters;
        ownField.SetValue(null, own); analysis.Layouts.ReferenceParameters = own;
        try
        {
            var lifted = new LiftedMethod { Method = caller, Function = function, Normalization = new NormalizeResult(),
                Abi = analysis.Abi.For(caller, [], []) };
            var builder = new HirBuilder(analysis, lifted);
            typeof(HirBuilder).GetMethod("BindParameters", Private)!.Invoke(builder, null);
            typeof(HirBuilder).GetField("_cfg", Private)!.SetValue(builder, new Cfg(function));
            var positions = (Dictionary<Node, int>)typeof(HirBuilder).GetField("_position", Private)!.GetValue(builder)!;
            foreach (Block block in function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
            var meanings = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_sem", Private)!.GetValue(builder)!;
            var before = meanings.Cast<System.Collections.DictionaryEntry>().ToDictionary(p => p.Key, p => p.Value);
            var body = (HMethod)typeof(HirBuilder).GetField("_h", Private)!.GetValue(builder)!;
            int locals = body.Locals.Count, problems = body.Problems.Count, notes = body.Notes.Count;
            typeof(HirBuilder).GetMethod("PlanReferenceRuntimeInvokers", Private)!.Invoke(builder, null);
            check(meanings.Count == before.Count && before.All(p => meanings.Contains(p.Key) && ReferenceEquals(meanings[p.Key], p.Value)),
                mode + ": rejected prepass cannot evaluate or replace a future semantic value");
            check(body.Locals.Count == locals && body.Problems.Count == problems && body.Notes.Count == notes && !builder.FrameTypesRefined,
                mode + ": rejected prepass cannot create HIR, diagnostics or a frame-type request");
            var approved = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_referenceInvokerLoads", Private)!.GetValue(builder)!;
            check(approved.Count == 0, mode + ": rejected prepass cannot authorize any MethodInfo+16 load");
        }
        finally { ownField.SetValue(null, previous); analysis.Layouts.ReferenceParameters = oldReferences; }
    }

    internal HMethod Build()
    {
        var field = typeof(HirBuilder).GetField("OwnParameters", BindingFlags.Static | BindingFlags.NonPublic)!;
        object? previous = field.GetValue(null);
        var oldReferences = analysis.Layouts.ReferenceParameters;
        field.SetValue(null, own); analysis.Layouts.ReferenceParameters = own;
        try
        {
            TypeSig[] classes = mode == "static-context-receiver" ? [model.Sigs.GenericParam(caller.DeclaringType.GenericParameters[0])] : [];
            var lifted = new LiftedMethod { Method = caller, Function = function, Normalization = new NormalizeResult(),
                ClassArguments = classes, Abi = analysis.Abi.For(caller, classes, []) };
            IReadOnlyDictionary<int, TypeSig>? frames = mode == "conflicting-frame-type"
                ? new Dictionary<int, TypeSig> { [-40] = model.Sigs.Primitive(Il2CppTypeEnum.I8) } : null;
            var builder = new HirBuilder(analysis, lifted, knownFrameTypes: frames);
            HMethod body = builder.Build(); BuildRounds = 1;
            while (BuildRounds < 4 && (builder.FrameTypesRefined || builder.PhiTypesRefined || builder.DispatchRefined))
            {
                builder = new HirBuilder(analysis, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
                body = builder.Build(); BuildRounds++;
            }
            Settled = !builder.FrameTypesRefined && !builder.PhiTypesRefined && !builder.DispatchRefined;
            return body;
        }
        finally { field.SetValue(null, previous); analysis.Layouts.ReferenceParameters = oldReferences; }
    }
}

internal sealed class InvokerImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal InvokerImage(string mode)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(0x100), mode == "wrong-native-call" ? 0x94000000u : 0xD63F0100u);
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(0x160), 0xD63F0100);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
