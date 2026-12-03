using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var version))
    throw new ArgumentException("Expected the original ARM64 image and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "mixed-contact-phi-original-schema"),
    File.ReadAllBytes(args[1]), version);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var suite = new MixedContactCases(model, analysis);
suite.Run();
Console.WriteLine("MIXED_TYPED_ADDRESS_PHI_PASS original29797+29809 exact44B six8Bloads overlap24/28/36 Concat(high=patch,low=separation) three-incoming frame/NativeArray/frame independent-native-byte-oracle payload41 padding3 preserved-IR negatives nativeLift=0 nativeRecover=0");

sealed record MixedCase(HirBuilder Builder, Function Function, Block Header, Block Join, Block[] IncomingBlocks,
    Node Phi, Node ArrayAddress, Node Buffer, Node LastStore, Node[] Loads, Node Repacked,
    Node[] OriginalJoinNodes, int Frame, int Destination, ulong CopyAddress, TypeSig Contact,
    HVar DestinationVariable, string Mode);

sealed class MixedContactCases
{
    const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    readonly Il2CppModel model;
    readonly ProgramAnalysis analysis;
    readonly TypeSig job;
    readonly TypeSig contact;
    readonly TypeSig integer;
    readonly TypeSig wrongOwner;
    readonly FieldSlot arraySlot;
    readonly FieldSlot wrongArraySlot;
    readonly FieldSlot bufferSlot;
    readonly int[] pieces = [0, 8, 16, 24, 28, 36];
    static void Need(bool value, string why) { if (!value) throw new InvalidDataException(why); }
    static T Read<T>(HirBuilder builder, string name) => (T)typeof(HirBuilder).GetField(name, Hidden)!.GetValue(builder)!;
    static void Set(HirBuilder builder, string name, object value) => typeof(HirBuilder).GetField(name, Hidden)!.SetValue(builder, value);
    static object? Call(HirBuilder builder, string name, params object[] arguments) => typeof(HirBuilder).GetMethod(name, Hidden)!.Invoke(builder, arguments);
    static object Sem(string name, params object[] arguments) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!, arguments)!;

    public MixedContactCases(Il2CppModel metadata, ProgramAnalysis program)
    {
        model = metadata;
        analysis = program;
        job = model.FindType("PhysicsReplicaBench.ShadowStepJob")?.Sig ?? throw new InvalidDataException("Original job missing");
        contact = model.FindType("PhysicsReplicaBench.ShadowBurstContact")?.Sig ?? throw new InvalidDataException("Original contact missing");
        wrongOwner = model.FindType("PhysicsReplicaBench.BurstCachedPoint")?.Sig ?? throw new InvalidDataException("Original cached point missing");
        integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        var layout = analysis.Layouts.Of(contact);
        Need(contact.Key == "D4244" && layout.Known && layout.Size == 44 &&
            layout.Fields.Select(f => f.Offset).SequenceEqual(new[] { 0, 12, 24, 28, 32, 36, 40 }) &&
            layout.Fields.Select(f => f.Size).SequenceEqual(new[] { 12, 12, 4, 4, 4, 4, 1 }) &&
            layout.Fields.Select(f => f.Field.Name).SequenceEqual(new[] { "point", "normal", "separation", "patch", "sourceIndex", "pair", "suppressBounce" }),
            "Exact original44B contact field identity/layout changed; bytes41..43 are padding");
        arraySlot = analysis.Layouts.Of(job).Fields.Single(f => f.Field.Name == "cand");
        wrongArraySlot = analysis.Layouts.Of(job).Fields.Single(f => f.Field.Name == "pts");
        Need(arraySlot.Offset == 0x1af0 && arraySlot.Type is GenericInstSig typed &&
            typed.Definition.ReflectionName == "Unity.Collections.NativeArray\u00601" &&
            typed.Definition.Assembly.Name == "UnityEngine.CoreModule" && typed.Arguments.Single().Key == contact.Key,
            "Actual NativeArray<ShadowBurstContact> field provenance changed");
        bufferSlot = analysis.Layouts.Of(arraySlot.Type).Fields.Single(f => f.Field.Name == "m_Buffer");
        Need(bufferSlot.Offset == 0 && bufferSlot.Type is PointerSig { ElementType.IsVoid: true },
            "Actual original void* NativeArray buffer field changed");
        foreach (var identity in new[] { (29797, "InsertPoint", 0x2615c78UL), (29809, "FullGen", 0x261673cUL) })
        {
            MethodDef method = model.Methods.Single(m => m.Index == identity.Item1);
            Need(method.DeclaringType.Sig.Key == job.Key && method.Name == identity.Item2 && method.Address == identity.Item3,
                "Original contact method identity changed");
        }
    }

    MixedCase Setup(int methodIndex, string mode)
    {
        MethodDef original = model.Methods.Single(m => m.Index == methodIndex);
        int sourceFrame = methodIndex == 29797 ? -384 : -272;
        int destination = methodIndex == 29797 ? -624 : -464;
        ulong copyAddress = methodIndex == 29797 ? 0x2616408UL : 0x2616f00UL;
        if (mode == "nonprivate-frame") sourceFrame = 8;
        if (mode == "overlapping-frame") destination = sourceFrame + 4;
        bool loop = mode is "bounded-cursor" or "duplicate-count-trunc" or "wrong-cursor-step" or "nonzero-cursor-seed" or
            "wide-cursor-count" or "missing-cursor-guard" or "reversed-cursor-guard" or "unsigned-cursor-guard";
        var entry = new Block { Id = 0 };
        var seed = new Block { Id = 1 };
        var header = new Block { Id = 2 };
        var choose = new Block { Id = 3 };
        var frameA = new Block { Id = 4 };
        var directArray = new Block { Id = 5 };
        var frameB = new Block { Id = 6 };
        var join = new Block { Id = 7 };
        var exit = new Block { Id = 8 };
        var function = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, seed, header, choose, frameA, directArray, frameB, join, exit] };
        Node N(Op operation, VT type, Block? block, params Node[] inputs)
        {
            Node node = function.NewNode(operation, type, block, inputs);
            if (block != null) (operation == Op.Phi ? block.Phis : block.Nodes).Add(node);
            return node;
        }
        Node C(long value, VT type = VT.I64) { Node constant = N(Op.Const, type, null); constant.Imm = value; return constant; }
        void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        Node At(Block block, Node root, int offset) => offset == 0 ? root : N(Op.Add, VT.I64, block, root, C(offset));
        var stack = N(Op.Param, VT.I64, null); stack.Imm = function.Regs.StackPointer; function.Params[function.Regs.StackPointer] = stack;
        var self = N(Op.Param, VT.I64, null); self.Imm = 0; function.Params[0] = self;
        var rawCount = N(Op.Param, VT.I64, null); rawCount.Imm = 1; function.Params[1] = rawCount;
        Node count = mode == "wide-cursor-count" ? rawCount : N(Op.Trunc, VT.I32, entry, rawCount);
        Node countForEnd = mode == "duplicate-count-trunc" ? N(Op.Trunc, VT.I32, entry, rawCount) : count;
        Node widened = countForEnd.Type == VT.I64 ? countForEnd : N(Op.ZExt, VT.I64, entry, countForEnd);
        Node end = N(Op.Mul, VT.I64, entry, widened, C(44));
        Node positiveGate = N(mode == "unsigned-cursor-guard" ? Op.CmpLtU : Op.CmpLtS, VT.I1, entry, count, C(1, count.Type));
        if (mode == "missing-cursor-guard") positiveGate = C(0, VT.I1);
        N(Op.Branch, VT.None, entry, positiveGate);
        if (mode == "reversed-cursor-guard") { Edge(entry, seed); Edge(entry, exit); }
        else { Edge(entry, exit); Edge(entry, seed); }
        N(Op.Jump, VT.None, seed); Edge(seed, header);
        var chosenArray = mode == "wrong-native-element" ? wrongArraySlot : arraySlot;
        Node bufferAddress = N(Op.Add, VT.I64, header, self, C(chosenArray.Offset));
        Node buffer = N(Op.Load, VT.I64, header, bufferAddress);
        Node cursor = loop ? N(Op.Phi, VT.I64, header) : C(mode == "constant-cursor44" ? 44 : mode == "misaligned-cursor" ? 1 : mode == "negative-cursor" ? -44 : 0);
        Node arrayAddress = N(Op.Add, VT.I64, header, buffer, cursor);
        N(Op.Branch, VT.None, header, C(1, VT.I1)); Edge(header, frameA); Edge(header, choose);
        N(Op.Branch, VT.None, choose, C(0, VT.I1)); Edge(choose, directArray); Edge(choose, frameB);
        var initStores = new List<Node>();
        void Initialize(Block block, bool missing)
        {
            if (missing) return;
            var loaded = pieces.Select(offset => N(Op.Load, VT.I64, block, At(block, arrayAddress, offset))).ToArray();
            for (int part = 0; part < pieces.Length; part++)
            {
                if (mode == "short-frame-initialization" && part == pieces.Length - 1) continue;
                Node store = N(Op.Store, VT.None, block, At(block, stack, sourceFrame + pieces[part]), loaded[part]);
                store.Addr = copyAddress - 0x100 + checked((ulong)(part * 4));
                initStores.Add(store);
            }
        }
        if (mode == "ancestor-initialization")
        {
            // Header already dominates all three incoming edges. Insert before its branch.
            Node terminator = header.Nodes[^1]; header.Nodes.RemoveAt(header.Nodes.Count - 1);
            Initialize(header, false); header.Nodes.Add(terminator);
        }
        else
        {
            Initialize(frameA, mode is "missing-first-frame-init" or "nondominating-frame-init");
            Initialize(frameB, mode == "missing-second-frame-init");
        }
        if (mode == "frame-write-after-init") N(Op.Store, VT.None, frameA, At(frameA, stack, sourceFrame), C(0));
        if (mode == "unknown-alias-after-init") N(Op.Store, VT.None, frameA, rawCount, C(0));
        if (mode == "call-after-init") { Node effect = N(Op.Call, VT.None, frameA); effect.Aux = new CallInfo { Indirect = true }; }
        if (mode == "frame-padding-observer") N(Op.Load, VT.I8, frameA, At(frameA, stack, sourceFrame + 41));
        Node fromFrameA = N(Op.Add, VT.I64, frameA, stack, C(sourceFrame));
        Node fromFrameB = N(Op.Add, VT.I64, frameB, stack, C(sourceFrame));
        if (mode == "frame-escape") { Node escaped = N(Op.Call, VT.None, frameA, fromFrameA); escaped.Aux = new CallInfo { Indirect = true }; }
        N(Op.Jump, VT.None, frameA); Edge(frameA, join);
        if (mode == "buffer-mutated-on-array-edge")
            N(Op.Store, VT.None, directArray, N(Op.Add, VT.I64, directArray, self, C(chosenArray.Offset)), C(0x2000));
        N(Op.Jump, VT.None, directArray); Edge(directArray, join);
        N(Op.Jump, VT.None, frameB); Edge(frameB, join);
        Node phi = N(Op.Phi, VT.I64, join, fromFrameA, arrayAddress, fromFrameB);
        if (mode == "wrong-predecessor") phi.In = [fromFrameB, arrayAddress, fromFrameA];
        if (mode == "missing-predecessor") phi.In = [fromFrameA, arrayAddress];
        var loads = pieces.Select(offset => N(Op.Load, VT.I64, join, At(join, phi, offset))).ToArray();
        for (int index = 0; index < loads.Length; index++) loads[index].Addr = copyAddress - (index < 4 ? 0x48UL : 0x44UL);
        Node separation = N(Op.Trunc, VT.I32, join, loads[3]);
        Node patch = N(Op.Trunc, VT.I32, join, loads[4]);
        if (mode == "changed-low-lane") separation = N(Op.Xor, VT.I32, join, separation, C(1, VT.I32));
        if (mode == "arithmetic-low-lane") separation = N(Op.Add, VT.I32, join, separation, C(1, VT.I32));
        Node repacked = mode == "swapped-concat-lanes"
            ? N(Op.Concat, VT.I64, join, separation, patch)
            : N(Op.Concat, VT.I64, join, patch, separation);
        if (mode == "intervening-call") { Node effect = N(Op.Call, VT.None, join); effect.Aux = new CallInfo { Indirect = true }; }
        if (mode == "intervening-memory") N(Op.Load, VT.I64, join, rawCount);
        if (mode == "intervening-store") N(Op.Store, VT.None, join, rawCount, C(7));
        if (mode == "intervening-unproved-op") N(Op.DivS, VT.I64, join, rawCount, C(0));
        Node? lastStore = null;
        for (int part = 0; part < pieces.Length; part++)
        {
            if (mode == "missing-tail-store" && part == pieces.Length - 1) continue;
            Node value = part == 3 ? repacked : loads[part];
            if (mode == "short-tail-store" && part == pieces.Length - 1) value = N(Op.Trunc, VT.I32, join, value);
            lastStore = N(Op.Store, VT.None, join, At(join, stack, destination + pieces[part]), value);
            lastStore.Addr = part < 4 ? copyAddress - 12 : copyAddress;
        }
        if (mode == "extra-lane-user") { Node consumer = N(Op.Call, VT.None, join, loads[4]); consumer.Aux = new CallInfo { Indirect = true }; }
        if (mode == "phi-escape") { Node consumer = N(Op.Call, VT.None, join, phi); consumer.Aux = new CallInfo { Indirect = true }; }
        if (mode == "phi-padding-observer") N(Op.Load, VT.I8, join, At(join, phi, 41));
        if (mode == "destination-padding-observer") N(Op.Load, VT.I8, join, At(join, stack, destination + 41));
        if (loop)
        {
            Node next = N(Op.Add, VT.I64, join, cursor, C(mode == "wrong-cursor-step" ? 43 : 44));
            cursor.In = [C(mode == "nonzero-cursor-seed" ? 44 : 0), next];
            Node again = N(Op.CmpNe, VT.I1, join, end, next);
            N(Op.Branch, VT.None, join, again); Edge(join, header); Edge(join, exit);
        }
        else { N(Op.Jump, VT.None, join); Edge(join, exit); }
        if (mode is "destination-phi-padding" or "disjoint-frame-phi-reader")
        {
            int aliasOffset = mode == "disjoint-frame-phi-reader" ? -2048 : destination;
            Node entryTerminator = entry.Nodes[^1]; entry.Nodes.RemoveAt(entry.Nodes.Count - 1);
            Node firstAlias = N(Op.Add, VT.I64, entry, stack, C(aliasOffset)); entry.Nodes.Add(entryTerminator);
            Node joinTerminator = join.Nodes[^1]; join.Nodes.RemoveAt(join.Nodes.Count - 1);
            Node secondAlias = N(Op.Add, VT.I64, join, stack, C(aliasOffset)); join.Nodes.Add(joinTerminator);
            Node selectedAlias = N(Op.Phi, VT.I64, exit, firstAlias, secondAlias);
            N(Op.Load, mode == "disjoint-frame-phi-reader" ? VT.I32 : VT.I8, exit,
                At(exit, selectedAlias, mode == "disjoint-frame-phi-reader" ? 0 : 41));
        }
        if (mode == "destination-indexed-padding")
            N(Op.Load, VT.I8, exit, N(Op.Add, VT.I64, exit, At(exit, stack, destination), rawCount));
        if (mode == "destination-address-escape")
            N(Op.Store, VT.None, exit, rawCount, At(exit, stack, destination));
        N(Op.Return, VT.None, exit);
        if (mode == "inside-eh") { join.Scope = 0; function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = 0x1000 }); }
        var frames = new Dictionary<int, TypeSig> { [destination] = mode == "wrong-destination-owner" ? wrongOwner : contact,
            [sourceFrame + 24] = integer, [sourceFrame + 28] = integer, [sourceFrame + 32] = integer };
        if (mode == "conflicting-frame-view") frames[sourceFrame + 4] = model.Sigs.Primitive(Il2CppTypeEnum.Object);
        var builder = new HirBuilder(analysis, new LiftedMethod { Method = original, Function = function,
            Abi = analysis.Abi.For(original, [], []), Normalization = new NormalizeResult() }, knownFrameTypes: frames);
        Set(builder, "_cfg", new Cfg(function)); Set(builder, "_block", join); Set(builder, "_node", lastStore!);
        foreach (Block block in function.Blocks)
            for (int position = 0; position < block.Nodes.Count; position++) Read<Dictionary<Node, int>>(builder, "_position")[block.Nodes[position]] = position;
        Read<IDictionary>(builder, "_sem")[stack] = Sem("SFrame", 0);
        Read<IDictionary>(builder, "_sem")[self] = mode == "unknown-pointer-origin"
            ? Sem("SVal", new HArg(-1) { Type = model.Sigs.Pointer(model.Sigs.Primitive(Il2CppTypeEnum.Void)) })
            : Sem("SRef", new HArg(-1) { Type = job }, job);
        Read<IDictionary>(builder, "_sem")[rawCount] = Sem("SVal", new HArg(0) { Type = integer });
        TypeSig bufferType = analysis.Layouts.Of(chosenArray.Type).Fields.Single(f => f.Field.Name == "m_Buffer").Type;
        FieldDef actualBuffer = analysis.Layouts.Of(chosenArray.Type).Fields.Single(f => f.Field.Name == "m_Buffer").Field;
        HExpr originalBuffer = new HField
        {
            Object = new HField { Object = new HArg(-1) { Type = job }, Field = chosenArray.Field, DeclaringType = job, Type = chosenArray.Type },
            Field = actualBuffer, DeclaringType = chosenArray.Type, Type = bufferType
        };
        if (mode == "unknown-pointer-origin") originalBuffer = new HArg(1) { Type = bufferType };
        Read<IDictionary>(builder, "_sem")[buffer] = Sem("SVal", originalBuffer);
        HMethod body = Read<HMethod>(builder, "_h");
        var output = new HBlock { Id = 99 }; body.Blocks.Add(output); Set(builder, "_cur", output);
        TypeSig destinationType = frames[destination];
        HVar destinationVariable = (HVar)Call(builder, "FrameVar", destination, destinationType)!;
        if (mode != "unseeded-address-snapshot") Read<HashSet<Node>>(builder, "_materialize").Add(arrayAddress);
        Call(builder, "FindPieceCopies");
        Call(builder, "FindPieceFills");
        return new(builder, function, header, join, [frameA, directArray, frameB], phi, arrayAddress, buffer, lastStore!, loads,
            repacked, join.Nodes.ToArray(), sourceFrame, destination, copyAddress, contact, destinationVariable, mode);
    }

    static string Graph(Function function) => JsonSerializer.Serialize(function.Blocks.Select(block => new
    {
        block.Id, block.Scope, predecessors = block.Preds.Select(p => p.Id).ToArray(), successors = block.Succs.Select(p => p.Id).ToArray(),
        phis = block.Phis.Select(node => new { node.Id, node.Op, node.Type, node.Imm, node.Dead, inputs = node.In.Select(n => n.Id).ToArray() }).ToArray(),
        nodes = block.Nodes.Select(node => new { node.Id, node.Op, node.Type, node.Imm, node.Addr, node.Dead, inputs = node.In.Select(n => n.Id).ToArray() }).ToArray()
    }));
    static string PlanningState(HirBuilder builder) => JsonSerializer.Serialize(new
    {
        frames = Read<Dictionary<int, TypeSig>>(builder, "_frameTypes").OrderBy(p => p.Key).Select(p => new { p.Key, type = p.Value.Key }).ToArray(),
        refined = builder.RefinedFrameTypes.OrderBy(p => p.Key).Select(p => new { p.Key, type = p.Value.Key }).ToArray(),
        builder.FrameTypesRefined,
        frameVars = Read<IDictionary>(builder, "_frameVars").Count,
        phiVars = Read<IDictionary>(builder, "_phiVar").Count,
        mixedPlans = Read<IDictionary>(builder, "_mixedTypedAddressPhis").Count,
        pieceCopies = Read<IDictionary>(builder, "_pieceCopies").Count,
        pieceMembers = Read<HashSet<Node>>(builder, "_pieceMembers").Select(n => n.Id).Order().ToArray(),
        localCount = Read<HMethod>(builder, "_h").Locals.Count
    });

    void Positive(int methodIndex, string mode)
    {
        MixedCase test = Setup(methodIndex, mode);
        string graph = Graph(test.Function);
        Call(test.Builder, "PlanMixedTypedAddressPhis");
        Need(Read<HashSet<Node>>(test.Builder, "_materialize").Contains(test.ArrayAddress),
            "Original NativeArray element address snapshot was incorrectly dematerialized");
        Need(Read<IDictionary>(test.Builder, "_mixedTypedAddressPhis").Contains(test.Phi),
            "Actual original mixed contact-address proof rejected: " + methodIndex + "/" + mode);
        Need(Read<Dictionary<int, TypeSig>>(test.Builder, "_frameTypes").GetValueOrDefault(test.Frame)?.Key == contact.Key,
            "Private frame must acquire exact original44B owner, not a first scalar or same-sized unrelated type");
        // Native planning precedes all phi declarations; do not seed a future
        // cursor HLocal to help the proof. Normal header declaration follows it.
        Call(test.Builder, "DeclarePhis", test.Header);
        Call(test.Builder, "DeclarePhis", test.Join);
        HVar savedAddress = Read<HMethod>(test.Builder, "_h").NewLocal(bufferSlot.Type, "originalElementAddress");
        Read<IDictionary>(test.Builder, "_sem")[test.ArrayAddress] = Sem("SVal", new HLocal(savedAddress) { Type = bufferSlot.Type });
        HVar reference = Read<Dictionary<Node, HVar>>(test.Builder, "_phiVar")[test.Phi];
        Need(reference.Type is ByRefSig byref && byref.ElementType.Key == contact.Key, "Mixed phi must reference complete original contact");
        for (int edge = 0; edge < test.IncomingBlocks.Length; edge++)
        {
            Set(test.Builder, "_block", test.IncomingBlocks[edge]);
            Set(test.Builder, "_node", test.IncomingBlocks[edge].Nodes[^1]);
            var copies = (List<HAssign>)Call(test.Builder, "PhiCopies", test.IncomingBlocks[edge], test.Join)!;
            Need(copies.Count == 1 && copies[0].Target is HLocal target && ReferenceEquals(target.Variable, reference) &&
                copies[0].Value is HAddressOf address && address.Target.Type?.Key == contact.Key,
                "Original edge must bind one address, not read/snapshot/default a contact on the edge");
            HExpr referred = ((HAddressOf)copies[0].Value).Target;
            if (edge == 1) Need(referred is HDeref { Pointer: HConv { Operand: HLocal saved } } && ReferenceEquals(saved.Variable, savedAddress),
                "NativeArray edge must use the original saved SSA address, never reload its owner field or index");
            else Need(referred is HLocal local && local.Type?.Key == contact.Key, "Frame edge must preserve the one complete private local");
        }
        var plans = Read<IDictionary>(test.Builder, "_pieceCopies");
        Need(plans.Contains(test.LastStore), "Six native words and original Concat must form one proven complete copy");
        object piece = plans[test.LastStore]!;
        Need((int)piece.GetType().GetField("Size")!.GetValue(piece)! == 44 &&
            ReferenceEquals(piece.GetType().GetField("From")!.GetValue(piece), test.Phi),
            "Recovered copy must retain the full exact44B source range");
        Set(test.Builder, "_block", test.Join); Set(test.Builder, "_node", test.LastStore);
        HBlock output = Read<HMethod>(test.Builder, "_h").Blocks.Single();
        Call(test.Builder, "EmitPieceCopy", piece);
        HAssign[] assignments = output.Statements.OfType<HAssign>().ToArray();
        Need(assignments.Length == 1 && output.Statements.Count == 1 &&
            assignments[0].Target is HLocal destination && ReferenceEquals(destination.Variable, test.DestinationVariable) &&
            assignments[0].Value is HDeref { Pointer: HLocal selected } && ReferenceEquals(selected.Variable, reference) &&
            assignments[0].Value.Type?.Key == contact.Key && assignments[0].Address == test.CopyAddress,
            "Whole typed assignment must occur at the original completing store, with no new read/order/default helper");
        Need(Read<HashSet<Node>>(test.Builder, "_phiRead").Contains(test.Phi) &&
            Read<HMethod>(test.Builder, "_h").Problems.Count == 0, "Phi liveness or precise typed copy retains a recovery gap");
        Need(Graph(test.Function) == graph && test.Join.Nodes.SequenceEqual(test.OriginalJoinNodes),
            "Planning/emission changed native nodes, Concat, memory order or CFG");
        CheckNativeByteOracle(test);
    }

    // Independent original-word interpreter. It follows the native load/store
    // sequence, including the overlapping store at24 and28; the expected managed
    // observation is the seven original fields (41 bytes), never the3 padding bytes.
    static void CheckNativeByteOracle(MixedCase test)
    {
        for (int incoming = 0; incoming < 3; incoming++)
        for (int sample = 0; sample < 4; sample++)
        {
            byte[] source = Enumerable.Range(0, 44).Select(i => unchecked((byte)(i * 53 + incoming * 71 + sample * 29))).ToArray();
            BinaryPrimitives.WriteUInt32LittleEndian(source.AsSpan(24), new uint[] { 0x80000000, 0x7fc12345, 0xff800000, 0x3f800000 }[sample]);
            source[40] = (byte)(incoming == 2 ? 255 : incoming);
            source[41] = 0xA5; source[42] = 0xE1; source[43] = 0x7F;
            byte[] destination = Enumerable.Repeat((byte)0xCD, 52).ToArray();
            var values = new Dictionary<Node, ulong>();
            int Displacement(Node address, Node root)
            {
                if (ReferenceEquals(address, root)) return 0;
                if (address.Op == Op.Add && address.In.Length == 2 && address.In[1].IsConst)
                    return checked(Displacement(address.In[0], root) + (int)address.In[1].Imm);
                throw new InvalidDataException("Oracle saw an unexpected original address");
            }
            ulong Bits(Node value)
            {
                if (values.TryGetValue(value, out ulong saved)) return saved;
                return value.Op switch
                {
                    Op.Const => value.UImm,
                    Op.Trunc => Bits(value.In[0]) & value.Type.Mask(),
                    Op.Concat => (Bits(value.In[0]) << 32) | (Bits(value.In[1]) & uint.MaxValue),
                    _ => throw new InvalidDataException("Oracle saw a new data operation " + value.Op)
                };
            }
            Node stack = test.Function.Params[test.Function.Regs.StackPointer];
            foreach (Node node in test.OriginalJoinNodes)
            {
                if (node.Op == Op.Load && test.Loads.Contains(node))
                    values[node] = BinaryPrimitives.ReadUInt64LittleEndian(source.AsSpan(Displacement(node.In[0], test.Phi), 8));
                else if (node.Op == Op.Store)
                {
                    int offset = checked(Displacement(node.In[0], stack) - test.Destination);
                    if (node.In[1].Type == VT.I64) BinaryPrimitives.WriteUInt64LittleEndian(destination.AsSpan(offset, 8), Bits(node.In[1]));
                    else throw new InvalidDataException("Positive native oracle changed store width");
                }
            }
            // A typed contact observation follows each original field, without
            // asserting any CLR physical padding layout or suppressingBounce cast.
            int[] fieldOffsets = [0, 12, 24, 28, 32, 36, 40];
            int[] fieldSizes = [12, 12, 4, 4, 4, 4, 1];
            foreach (int field in Enumerable.Range(0, fieldOffsets.Length))
                Need(destination.AsSpan(fieldOffsets[field], fieldSizes[field]).SequenceEqual(source.AsSpan(fieldOffsets[field], fieldSizes[field])),
                    "Original signed-zero/NaN/integer/byte payload differs from the one typed incoming contact");
            Need(destination.AsSpan(44).ToArray().All(b => b == 0xCD), "Original copy wrote beyond44B");
            Need(destination.AsSpan(41, 3).SequenceEqual(source.AsSpan(41, 3)), "Native oracle dropped the original padding words");
        }
    }


    void LeafFootprintCases()
    {
        MixedCase test = Setup(29809, "actual");
        MethodDef method = model.Methods.Single(m => m.Index == 29796);
        const ulong begin = 0x261cf50, end = 0x261d140;
        Need(method.Address == begin && method.Name == "MakeCached", "Original leaf declaration drift");
        var instructions = new A64Instruction[checked((int)((end - begin) / 4))];
        var bytes = new byte[instructions.Length * 4];
        for (int index = 0; index < instructions.Length; index++)
        {
            ulong address = begin + (ulong)index * 4;
            uint word = model.Image.U32(address);
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(index * 4), word);
            instructions[index] = A64Decoder.Decode(word, address);
        }
        Need(Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(bytes)).ToLowerInvariant() ==
            "0a202a4e785d491e2ad3b6a3ef896f665726df64844475d32dbfdb491697bf28",
            "Original124-instruction leaf bytes changed");
        bool Proves(A64Instruction[] input) =>
            (bool)Call(test.Builder, "MixedLeafInstructionsReadDeclaredFields", input, 1, contact)!;
        Need(Proves(instructions), "Original leaf field-only reads were refused");
        // These mutate copies of decoded records for the pure predicate only.
        // They are not executable code, a decoder test, or changes to the image.
        string[] cases = ["padding-read", "pointer-copy", "pointer-replaced", "call",
            "unknown-op", "external-transfer", "backward-transfer", "unknown-vector-kind"];
        foreach (string name in cases)
        {
            var changed = instructions.ToArray();
            var item = changed[0];
            item.Word = 0;
            switch (name)
            {
                case "padding-read":
                    item.Op = A64Op.Ldr; item.Rn = 1; item.Rd = 2; item.Ra = 3;
                    item.Vector = false; item.Size = 1; item.Imm = 41; item.Mode = A64Mode.Offset;
                    break;
                case "pointer-copy":
                    item.Op = A64Op.Orr; item.Rd = 2; item.Rn = A64Instruction.Zr; item.Rm = 1;
                    break;
                case "pointer-replaced":
                    item.Op = A64Op.MovZ; item.Rd = 1;
                    break;
                case "call":
                    item.Op = A64Op.Bl; item.Target = begin;
                    break;
                case "unknown-op":
                    item.Op = A64Op.Invalid;
                    break;
                case "external-transfer":
                    item.Op = A64Op.B; item.Target = end + 4;
                    break;
                case "backward-transfer":
                    item.Op = A64Op.B; item.Target = begin;
                    break;
                case "unknown-vector-kind":
                    item.Op = A64Op.VecOp; item.ElemSize = 4; item.Imm = long.MaxValue;
                    break;
            }
            changed[0] = item;
            Need(!Proves(changed), "Unproved leaf footprint accepted: " + name);
        }
        var tiny = test.Function.NewNode(Op.Load, VT.I1, test.Join, [test.Phi]);
        test.Join.Nodes.Add(tiny);
        var members = new HashSet<Node>();
        Need(!(bool)Call(test.Builder, "MixedCopyBytes", tiny, test.Phi, test.Join, 44, members, Array.Empty<int>(), 0)! &&
            members.Count == 0, "One-bit value was treated as a complete byte");
        Console.WriteLine("MIXED_LEAF_FIELD_FOOTPRINT_PASS original124instructions positive=1 synthetic-negative=8 single-bit-copy-negative=1 no-image-change nativeLift=0 nativeRecover=0");
    }

    public void Run()
    {
        string[] positives = ["actual", "constant-cursor44", "ancestor-initialization", "bounded-cursor", "duplicate-count-trunc",
            "buffer-mutated-on-array-edge", "disjoint-frame-phi-reader", "unseeded-address-snapshot"];
        foreach (int methodIndex in new[] { 29797, 29809 })
            foreach (string mode in positives) Positive(methodIndex, mode);
        string[] negatives =
        [
            "changed-low-lane", "arithmetic-low-lane", "swapped-concat-lanes", "intervening-call", "intervening-memory", "intervening-store", "intervening-unproved-op",
            "extra-lane-user", "phi-escape", "phi-padding-observer", "destination-padding-observer",
            "destination-phi-padding", "destination-indexed-padding", "destination-address-escape",
            "missing-tail-store", "short-tail-store", "missing-first-frame-init", "missing-second-frame-init",
            "short-frame-initialization", "nondominating-frame-init", "frame-write-after-init", "unknown-alias-after-init",
            "call-after-init", "frame-padding-observer", "frame-escape", "wrong-predecessor", "missing-predecessor",
            "nonprivate-frame", "overlapping-frame", "conflicting-frame-view", "wrong-destination-owner",
            "wrong-native-element", "unknown-pointer-origin", "misaligned-cursor", "negative-cursor",
            "wrong-cursor-step", "nonzero-cursor-seed", "wide-cursor-count", "missing-cursor-guard",
            "reversed-cursor-guard", "unsigned-cursor-guard", "inside-eh"
        ];
        foreach (string mode in negatives)
        {
            MixedCase test = Setup(29809, mode);
            string before = PlanningState(test.Builder), graph = Graph(test.Function);
            Call(test.Builder, "PlanMixedTypedAddressPhis");
            Need(!Read<IDictionary>(test.Builder, "_mixedTypedAddressPhis").Contains(test.Phi),
                "Unproved lane/alias/range/initialization/cursor/padding accepted: " + mode);
            Need(before == PlanningState(test.Builder) && graph == Graph(test.Function),
                "Rejected mixed copy mutated native graph, frame owner, locals, phi table or copy plans: " + mode);
        }
        Need(44L * int.MaxValue == 94489280468L && 44L * int.MaxValue < long.MaxValue,
            "Positive int32 count proof no longer bounds the widened byte cursor without overflow");
        LeafFootprintCases();
        Console.WriteLine("MIXED_TYPED_ADDRESS_PHI_CASES positives=" + (positives.Length * 2) + " negatives=" + negatives.Length +
            " original-layout44 payload41 padding3 oracle-cases=" + (positives.Length * 2 * 12));
    }
}
