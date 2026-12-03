using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private static int assertions;
    private static void Check(bool condition, string reason)
    { assertions++; if (!condition) throw new InvalidOperationException(reason); }
    private static object? Invoke(object target, string name, params object?[] args) =>
        target.GetType().GetMethod(name, Instance)!.Invoke(target, args);
    private static object Get(object target, string name) => target.GetType().GetField(name, Instance)!.GetValue(target)!;
    private static void Set(object target, string name, object value) => target.GetType().GetField(name, Instance)!.SetValue(target, value);
    private static object Semantic(string name, params object?[] args) => Activator.CreateInstance(
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!, Instance, null, args, null)!;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x4000];
            Sections.Add(new ImageSection("synthetic", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Instruction(ulong address, uint word) => BitConverter.GetBytes(word).CopyTo(Memory, (int)(address - MemoryBase));
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly MethodDef Method;
        public readonly TypeSig Target, OwnType, Object;
        public readonly Helpers Helpers = new();
        public readonly HelperInfo BoxHelper;
        public const ulong BoxTarget = 0x2000, CopyTarget = 0x2100, FailTarget = 0x2200;
        public Fixture(string kind, bool wrongHelper = false)
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "DynamicBoxFixture", ImageName = "DynamicBoxFixture.dll" };
            TypeDef Type(int index, string name, bool value)
            {
                var type = new TypeDef { Index = index, Token = 0x02000001U + (uint)index, Name = name,
                    Namespace = "Fixture", Assembly = assembly, IsValueType = value,
                    Flags = 1 | TypeDef.Sealed | (value ? TypeDef.SequentialLayout : 0) };
                type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type); return type;
            }
            var owner = Type(0, "Reader`1", false);
            var parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = owner };
            owner.GenericParameters = [parameter]; OwnType = Model.Sigs.GenericParam(parameter);
            var payload = Type(1, "Word", true);
            payload.Fields = [new FieldDef { Index = 0, Token = 0x04000001, Name = "Bits", DeclaringType = payload,
                Type = Model.Sigs.Primitive(Il2CppTypeEnum.U8), Offset = 16, Attrs = 6 }];
            Object = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            Target = kind switch
            {
                "reference" => Model.Sigs.Primitive(Il2CppTypeEnum.String),
                "value" => payload.Sig,
                "word" => Model.Sigs.Primitive(Il2CppTypeEnum.I8),
                _ => OwnType,
            };
            Method = new MethodDef { Index = 0, Token = 0x06000001, Name = "Read", Address = 0x1000,
                DeclaringType = owner, ReturnType = Object, Flags = 6 | MethodDef.Static,
                Slot = MethodDef.InvalidSlot, Parameters = [new ParamDef { Index = 0, Position = 0,
                    Name = "source", Type = Model.Sigs.ByRef(Target) }] };
            owner.Methods = [Method];
            Model.Assemblies = [assembly]; Model.Types = assembly.Types.ToArray();
            Model.Fields = payload.Fields; Model.Methods = [Method]; Model.MethodsByAddress[Method.Address] = [Method];
            BoxHelper = new(HelperKind.Box, wrongHelper ? 3 : 2, false, true, "synthetic_box");
            Helpers.Add(BoxTarget, BoxHelper);
            Helpers.Add(CopyTarget, new(HelperKind.Memcpy, 3, false, true, "synthetic_copy"));
            Helpers.Add(FailTarget, new(HelperKind.StackCheckFail, 0, true, false, "synthetic_stack_failure"));
            Analysis = new ProgramAnalysis(Model, Helpers);
        }
    }

    private sealed class Scene
    {
        public readonly Fixture Fixture;
        public readonly Function Function = new() { Address = 0x1000, End = 0x1400, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1200 };
        public readonly Block Success = new() { Id = 1, Start = 0x1200, End = 0x1300 };
        public readonly Block Failure = new() { Id = 2, Start = 0x1300, End = 0x1400 };
        public readonly NormalizeResult Normalization = new();
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        public readonly Node Sp, SourceParameter, Klass, BoxKlass, Size, Padding, Mask, Allocation, Source;
        public readonly Node BoxCall, Result, GuardStore, GuardBranch, InitialCopy;
        public readonly Node? ParkStore, ParkLoad, PayloadStore, PayloadCopy;
        public HTypeExpr? BoxExpression;
        public readonly int SourceInput;
        private readonly Func<Node, int, bool> _notRetained = static (_, _) => false;
        private IDictionary Semantics => (IDictionary)Get(Builder, "_sem");

        public Scene(string kind = "own", string payload = "", string shape = "", bool lower = true)
        {
            Fixture = new(kind, shape == "helper");
            Function.Blocks = [Entry, Success, Failure];
            Sp = Parameter(Function.Regs.StackPointer);
            Node thread = Parameter(A64Lifter.VarTpidr);
            SourceParameter = Parameter(0); Klass = Parameter(10); BoxKlass = Parameter(11);
            Node saved = Add(Entry, Op.Add, VT.I64, Sp, Constant(-56));
            Node guard = Constant(0x12345678);
            guard.Aux = Activator.CreateInstance(typeof(Function).Assembly.GetType("Rewind.Analysis.Ir.NativeStackGuard", true)!,
                Instance, null, [thread, 0x28], null)!;
            GuardStore = Add(Entry, Op.Store, VT.None, saved, guard);
            Node sizeAddress = Add(Entry, Op.Add, VT.I64, Klass, Constant(Fixture.Analysis.Klass.StackSlotSize));
            Size = Add(Entry, Op.Load, VT.I32, sizeAddress);
            Fixture.Image.Instruction(Size.Addr, 0xB9400000U | ((uint)Fixture.Analysis.Klass.StackSlotSize / 4 << 10));
            Node wide = Add(Entry, Op.ZExt, VT.I64, Size);
            Node baseAddress = Add(Entry, Op.Add, VT.I64, Sp, Constant(-64));
            Node sized = shape == "fake" ? Add(Entry, Op.Add, VT.I64, wide, Constant(16)) : wide;
            Padding = Constant(15); Mask = Constant(0x1FFFFFFF0L);
            Node aligned = Add(Entry, Op.And, VT.I64, Add(Entry, Op.Add, VT.I64, sized, Padding), Mask);
            Allocation = Add(Entry, Op.Sub, VT.I64, baseAddress, aligned);
            InitialCopy = Call(Fixture.CopyTarget, Allocation, SourceParameter, wide);
            if (payload != "")
            {
                Node address = Add(Entry, Op.Add, VT.I64, Sp, Constant(-16));
                if (payload == "direct") PayloadStore = Add(Entry, Op.Store, VT.None, Allocation, address);
                else
                {
                    Node slot = Add(Entry, Op.Add, VT.I64, Sp, Constant(-32));
                    ParkStore = Add(Entry, Op.Store, VT.None, slot, address);
                    if (payload == "copy") PayloadCopy = Call(Fixture.CopyTarget, Allocation, slot, Constant(8));
                    else
                    {
                        ParkLoad = Add(Entry, Op.Load, VT.I64, slot);
                        PayloadStore = Add(Entry, Op.Store, VT.None, Allocation, ParkLoad);
                    }
                }
            }
            Source = shape == "offset" ? Add(Entry, Op.Add, VT.I64, Allocation, Constant(8)) : Allocation;
            BoxCall = Call(Fixture.BoxTarget, BoxKlass, Source);
            var info = (CallInfo)BoxCall.Aux!;
            if (shape == "reordered")
            {
                BoxCall.In = [Source, BoxKlass]; info.Slots.Reverse();
            }
            if (shape == "extra")
            {
                BoxCall.In = [BoxKlass, Source, Sp]; info.Slots.Add(new(ArgSlotKind.IntReg, 2));
            }
            if (shape == "duplicate") info.Slots[0] = new(ArgSlotKind.IntReg, 1);
            SourceInput = shape == "reordered" ? 0 : 1;
            Result = Add(Entry, Op.Proj, VT.I64, BoxCall); Result.Imm = CallResult.IntReturn;
            Node reload = Add(Entry, Op.Load, VT.I64, saved);
            Node mismatch = Add(Entry, Op.CmpNe, VT.I1, guard, reload);
            GuardBranch = Add(Entry, Op.Branch, VT.None, mismatch);
            Entry.Succs = [Failure, Success]; Failure.Preds = [Entry]; Success.Preds = [Entry];
            Add(Success, Op.Return, VT.None, Result);
            Node fail = Add(Failure, Op.Call, VT.None);
            fail.Aux = new CallInfo { Target = Fixture.FailTarget, NoReturn = true };
            Add(Failure, Op.Unreachable, VT.None);

            Builder = new HirBuilder(Fixture.Analysis, new LiftedMethod { Function = Function,
                Method = Fixture.Method, Abi = Fixture.Analysis.Abi.For(Fixture.Method, [Fixture.OwnType], []),
                Normalization = Normalization });
            Hir = (HMethod)Get(Builder, "_h");
            var output = new HBlock { Id = 0 }; Hir.Blocks.Add(output);
            Set(Builder, "_block", Entry); Set(Builder, "_cur", output); Set(Builder, "_cfg", new Cfg(Function));
            var positions = (Dictionary<Node, int>)Get(Builder, "_position");
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
            Semantics[Sp] = Semantic("SFrame", 0);
            Semantics[SourceParameter] = Semantic("SRef", new HArg(0) { Type = Fixture.Target }, Fixture.Target);
            if (shape != "unknown-size") Semantics[Klass] = Semantic("SKlass", Fixture.Target);
            TypeSig boxed = shape == "type" ? Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4) : Fixture.Target;
            Semantics[BoxKlass] = Semantic("SKlass", boxed);
            Invoke(Builder, "PlanDynamicGenericFrames");
            // These malformed geometry cases still get a genuinely successful typed Box lowering.
            // Supplying its managed location is fixture setup, never a synthetic completion ticket
            // or an invented allocation/range proof.
            if (shape is "fake" or "offset" or "unknown-size" or "type")
            {
                HVar local = Hir.NewLocal(boxed, "synthetic");
                Semantics[Source] = Semantic("SRef", new HLocal(local) { Type = boxed }, boxed);
            }
            else Check(Semantics.Contains(Allocation) && Semantics[Allocation]!.GetType().Name == "SRef",
                "The production dynamic-frame planner establishes the whole typed local");
            if (ParkStore != null) Invoke(Builder, "PlanSlot", -32);
            if (lower)
            {
                // Actual production lowering and FinishCall create the ticket. Never call the
                // certificate recorder or populate its dictionary directly in this fixture.
                Invoke(Builder, "EmitHelperCall", BoxCall, Fixture.BoxHelper, false);
                if (Semantics[Result] is { } result && result.GetType().Name == "SVal")
                    BoxExpression = Get(result, "Expr") as HTypeExpr;
                BoxExpression ??= output.Statements.OfType<HAssign>().Select(s => s.Value).OfType<HTypeExpr>().SingleOrDefault(e => e.Op == HTypeOp.Box);
            }
            Invoke(Builder, "PrepareFixedCarrierCaptureProof", _notRetained);
        }

        private Node Parameter(int register)
        {
            Node node = Function.NewNode(Op.Param, VT.I64, null); node.Imm = register; Function.Params[register] = node; return node;
        }
        private Node Constant(long value)
        { Node node = Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node; }
        private Node Add(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs); node.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(node);
            if (op == Op.Load) Fixture.Image.Instruction(node.Addr, type == VT.I32 ? 0xB9400000U : 0xF9400000U);
            if (op == Op.Store) Fixture.Image.Instruction(node.Addr, inputs[1].Type == VT.I32 ? 0xB9000000U : 0xF9000000U);
            return node;
        }
        private Node Call(ulong target, params Node[] inputs)
        {
            Node call = Add(Entry, Op.Call, VT.None, inputs);
            call.Aux = new CallInfo { Target = target, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            return call;
        }
        public bool Aliases(Node call, int input, out Node[] aliases)
        {
            object?[] args = [call, input, null];
            bool found = (bool)Invoke(Builder, "TryBoxSourceCallAliases", args)!;
            aliases = (Node[])args[2]!; return found;
        }
        public bool Bound(Node node, int input, out long upper)
        {
            object?[] args = [node, input, 0L];
            bool found = (bool)Invoke(Builder, "TryDynamicFrameAccess", args)!;
            upper = (long)args[2]!; return found;
        }
        public Node[]? PrivateStore(Node store, long at)
        {
            foreach (string name in new[] { "TryFixedCarrierStore", "TryPointerContainerStore" })
            {
                object?[] args = [store, at, null];
                if ((bool)Invoke(Builder, name, args)!) return (Node[])args[2]!;
            }
            object?[] parked = [store, at, _notRetained, null];
            return (bool)Invoke(Builder, "TryPrivateFramePointerStore", parked)! ? (Node[])parked[3]! : null;
        }
        public bool RemoveGuard(bool boxAliases = true)
        {
            var pipeline = new MethodPipeline(Fixture.Analysis);
            MethodInfo reach = typeof(MethodPipeline).GetMethods(Instance).Single(method =>
                method.Name == "EscapeExtent" && method.GetParameters().Length == 5);
            int Extent(Node node, int input) => (int)reach.Invoke(pipeline,
                [node, input, Function, new Dictionary<int, int>(), Builder])!;
            long? Upper(Node node, int input) => Bound(node, input, out long upper) ? upper : null;
            long? Offset(Node node)
            {
                object?[] args = [node, 0];
                return (bool)Invoke(Builder, "TryProvenFrameOffset", args)! ? (int)args[1]! : null;
            }
            Node[]? Returned(Node call, int input)
            {
                foreach (string name in new[] { "TryFixedCarrierCall", "TryPointerContainerCall" })
                {
                    object?[] args = [call, input, null];
                    if ((bool)Invoke(Builder, name, args)!) return (Node[])args[2]!;
                }
                return boxAliases && Aliases(call, input, out Node[] aliases) ? aliases : null;
            }
            return (bool)Invoke(new Normalizer(Fixture.Analysis), "CompleteStackProtectionChecks", Function,
                Normalization, (Func<Node, int, int>)Extent, (Func<Node, int, long?>)Upper,
                (Func<Node, long, Node[]?>)PrivateStore, (Func<Node, long?>)Offset,
                (Func<Node, int, Node[]?>)Returned)!;
        }
        public void RequireCompletedSource()
        {
            Check(BoxExpression is { Op: HTypeOp.Box } && ReferenceEquals(BoxExpression.Target, Fixture.Target),
                "The real Box helper lowering produced box of the exact managed type");
            Check(Aliases(BoxCall, SourceInput, out Node[] aliases) && aliases.Length == 0,
                "Only the completed source-address role has an empty returned-address alias set");
            Check(Bound(BoxCall, SourceInput, out long upper) && upper == -64,
                "The same completed source reads only its original ordinary whole-T dynamic region");
        }
    }

    private static void ValidSources()
    {
        foreach (string kind in new[] { "own", "reference", "value", "word" })
        {
            var scene = new Scene(kind); scene.RequireCompletedSource();
            Check(!scene.Aliases(scene.BoxCall, 1 - scene.SourceInput, out _),
                "The class argument cannot borrow the source-address contract");
            Check(!scene.RemoveGuard(boxAliases: false), "The whole-T read bound alone does not erase the false returned-address provenance");
            Check(scene.RemoveGuard(), "The actual final normalizer can remove the private saved guard after both independent proofs");
            Check(scene.Normalization.GuardsRemoved == 1 && scene.Entry.Terminator?.Op == Op.Jump &&
                scene.Entry.Succs.SequenceEqual(new[] { scene.Success }), "Only the native failure edge changes");
            Check(!scene.BoxCall.Dead && !scene.InitialCopy.Dead && !scene.GuardStore.Dead,
                "The source copy, Box call and prior memory effects remain");
        }
        var reordered = new Scene(shape: "reordered"); reordered.RequireCompletedSource();
        Check(reordered.SourceInput == 0 && !reordered.Aliases(reordered.BoxCall, 1, out _),
            "The contract follows physical x1 even when input order differs");
        Check(reordered.RemoveGuard(), "Physical slot identity admits the reordered exact source");
    }

    private static void PayloadEscapes()
    {
        foreach (string form in new[] { "direct", "copy", "load-store" })
        {
            var scene = new Scene("word", form); scene.RequireCompletedSource();
            if (scene.ParkStore is { } park)
            {
                Check(((HashSet<Node>)Get(scene.Builder, "_spillStores")).Contains(park),
                    "The actual PlanSlot planner recognizes the original whole pointer park");
                if (scene.ParkLoad is { } load)
                    Check(((Dictionary<Node, int>)Get(scene.Builder, "_spillLoads")).TryGetValue(load, out int at) && at == -16,
                        "The actual reaching-definition proof binds the parked pointer load before its payload store");
                Check(scene.PrivateStore(park, -56) == null,
                    "The complete private parking audit rejects copying or storing its frame pointer into boxed payload");
            }
            if (scene.PayloadStore is { } store)
                Check(scene.Bound(store, 0, out long ceiling) && ceiling == -64,
                    "The payload destination itself is in bounds, so rejection must preserve the separate stored-value audit");
            Check(!scene.RemoveGuard() && scene.GuardBranch.Op == Op.Branch && scene.Normalization.GuardsRemoved == 0,
                "An otherwise valid Box source cannot hide a frame address carried in its payload");
        }
        var unknown = new Scene();
        unknown.RequireCompletedSource();
        ((CallInfo)unknown.BoxCall.Aux!).Target = 0x2300;
        Check(!unknown.Aliases(unknown.BoxCall, unknown.SourceInput, out _) && !unknown.RemoveGuard(),
            "An unknown identity-returning callee never inherits Box's completed source contract");
    }

    private static void AdmissionBoundaries()
    {
        foreach (string shape in new[] { "fake", "offset", "unknown-size", "type", "helper", "extra", "duplicate" })
        {
            var scene = new Scene("word", shape: shape);
            Check(!scene.Aliases(scene.BoxCall, scene.SourceInput, out _), shape + " has no exact completed whole-T source certificate");
            Check(!scene.Bound(scene.BoxCall, scene.SourceInput, out _), shape + " has no new Box dynamic read bound");
            Check(!scene.RemoveGuard() && scene.Normalization.GuardsRemoved == 0, shape + " preserves the native protector");
        }
        var incomplete = new Scene(lower: false);
        Check(incomplete.BoxExpression == null && !incomplete.Aliases(incomplete.BoxCall, incomplete.SourceInput, out _) &&
            !incomplete.Bound(incomplete.BoxCall, incomplete.SourceInput, out _),
            "A Box-shaped helper and object result without actual successful lowering prove neither effect");
        Check(!incomplete.RemoveGuard(), "No completion ticket leaves returned-address provenance conservative");
    }

    private static void SnapshotBoundaries()
    {
        (string Name, Action<Scene> Change)[] cases =
        [
            ("size-mask-constant", s => s.Mask.Imm = -8),
            ("size-padding-constant", s => s.Padding.Imm = 7),
            ("source-parameter-type", s => s.SourceParameter.Type = VT.I32),
            ("stack-parameter-type", s => s.Sp.Type = VT.I32),
            ("allocation-op", s => s.Allocation.Op = Op.Add),
            ("metadata-load-width", s => s.Size.Type = VT.I64),
            ("class-parameter-dead", s => s.Klass.Dead = true),
            ("call-info-object", s => s.BoxCall.Aux = new CallInfo { Target = Fixture.BoxTarget,
                Slots = ((CallInfo)s.BoxCall.Aux!).Slots.ToList() }),
            ("call-target", s => ((CallInfo)s.BoxCall.Aux!).Target = Fixture.CopyTarget),
            ("call-slots", s => ((CallInfo)s.BoxCall.Aux!).Slots.Reverse()),
            ("call-inputs", s => s.BoxCall.In = s.BoxCall.In.Reverse().ToArray()),
            ("helper-identity", s => s.Fixture.Helpers.Add(Fixture.BoxTarget, s.Fixture.BoxHelper with { })),
            ("box-op", s => s.BoxExpression!.Op = HTypeOp.UnboxAny),
            ("box-target", s => s.BoxExpression!.Target = s.Fixture.Object),
            ("box-operand", s => s.BoxExpression!.Operand = new HConst(null, s.Fixture.Target)),
            ("box-result-type", s => s.BoxExpression!.Type = s.Fixture.Target),
            ("source-local-type", s => ((HLocal)s.BoxExpression!.Operand!).Variable.Type = s.Fixture.Object),
            ("function-address", s => s.Function.Address += 4),
            ("register-model", s => s.Function.Regs = RegisterModel.Win64),
            ("parameter-map", s => s.Function.Params.Remove(0)),
            ("stack-parameter-map", s => s.Function.StackParams[-8] = s.SourceParameter),
            ("block-scope", s => s.Entry.Scope = 0),
            ("try-region", s => s.Function.TryRegions.Add(new TryRegionInfo { Index = 0 })),
            ("cfg-edge", s => s.Entry.Succs.Reverse()),
        ];
        foreach (var (name, change) in cases)
        {
            var scene = new Scene(); scene.RequireCompletedSource(); change(scene);
            Check(!scene.Aliases(scene.BoxCall, scene.SourceInput, out _), name + " invalidates the source-address ticket");
            Check(!scene.Bound(scene.BoxCall, scene.SourceInput, out _), name + " invalidates the paired dynamic read bound");
        }
    }

    private static int Main(string[] args)
    {
        const string group = "dynamic-box-frame-effects";
        string? report = null; bool selected = false;
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 >= args.Length) throw new ArgumentException("Missing option value");
            if (args[i] == "--group")
            {
                if (selected || args[i + 1] != group) throw new ArgumentException("Select the single dynamic-box-frame-effects group exactly once");
                selected = true;
            }
            else if (args[i] == "--report")
            {
                if (report != null) throw new ArgumentException("Specify one new report path");
                report = args[i + 1];
            }
            else throw new ArgumentException("Unknown option");
        }
        if (!selected) throw new ArgumentException("Explicit --group dynamic-box-frame-effects is required");
        if (string.IsNullOrWhiteSpace(report)) throw new ArgumentException("A new --report path is required");
        // Claim a fresh report before running the group; an existing receipt is never overwritten.
        using var reportStream = new FileStream(report, FileMode.CreateNew, FileAccess.Write, FileShare.Read);
        using var reportWriter = new StreamWriter(reportStream);
        string? error = null;
        try { ValidSources(); PayloadEscapes(); AdmissionBoundaries(); SnapshotBoundaries(); }
        catch (Exception exception) { error = exception.ToString(); }
        var result = new { group, status = error == null ? "pass" : "fail", assertions, error };
        Console.WriteLine(JsonSerializer.Serialize(result));
        string receipt = JsonSerializer.Serialize(new { suite = "dynamic-box-effects-delta", assertions, groups = new[] { result },
            analysis_binary_sha256 = Hash(typeof(HirBuilder).Assembly.Location),
            core_binary_sha256 = Hash(typeof(Il2CppModel).Assembly.Location), fixture_binary_sha256 = Hash(typeof(Program).Assembly.Location),
            scope = "Synthetic metadata/IR; actual typed helper lowering, dynamic/parking planners and final protector API; no MakeProgram, Lift, Recover or original binaries."
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(receipt); reportWriter.WriteLine(receipt);
        return error == null ? 0 : 1;
    }
}
