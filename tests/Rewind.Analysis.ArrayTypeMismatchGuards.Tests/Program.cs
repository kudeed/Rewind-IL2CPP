using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Synthetic IR only: exercise production normalization and its late stack-protector cleanup.
// The path interpreter checks retained control-flow order, not native or CLR subtype equivalence.
internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private const ulong IsInst = 0x1400, Mismatch = 0x1410, Raise = 0x1420, Bounds = 0x1430,
        StackFail = 0x1440, ReadProbe = 0x1450, MutateField = 0x1460,
        NullFail = 0x1470, IndexFail = 0x1480, DivideFail = 0x1490, CastFail = 0x14A0;
    private static int assertions;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private static int Main(string[] args)
    {
        string? group = null, journal = null, report = null;
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            switch (args[i])
            {
                case "--group": group = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group array-type-mismatch-guards --journal file.jsonl --report file.json");
            }
        }
        if (group != "array-type-mismatch-guards" || journal == null || report == null)
            throw new ArgumentException("One explicit group, journal and new report path are required.");
        if (File.Exists(report)) throw new IOException("The report already exists.");
        var identity = new
        {
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(Normalizer).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location)
        };
        string key = Convert.ToHexStringLower(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(JsonSerializer.Serialize(identity))));
        bool priorPass = false;
        if (File.Exists(journal))
            foreach (string line in File.ReadLines(journal))
            {
                if (string.IsNullOrWhiteSpace(line)) continue;
                using JsonDocument document = JsonDocument.Parse(line);
                JsonElement row = document.RootElement;
                if (row.GetProperty("identity_key").GetString() == key &&
                    row.GetProperty("group").GetString() == group &&
                    row.GetProperty("status").GetString() == "pass") priorPass = true;
            }

        string? error = null;
        if (!priorPass)
            try { GuardPaths(); OrdinaryGuards(); }
            catch (Exception exception) { error = exception.ToString(); }
        var result = new
        {
            identity_key = key, group, status = priorPass ? "skip-pass" : error == null ? "pass" : "fail",
            assertions, error, utc = DateTime.UtcNow.ToString("O")
        };
        string json = JsonSerializer.Serialize(result);
        File.AppendAllText(journal, json + Environment.NewLine);
        Console.WriteLine(json);
        using (var stream = new FileStream(report, FileMode.CreateNew, FileAccess.Write, FileShare.None))
            JsonSerializer.Serialize(stream, new
            {
                suite = "array-type-mismatch-guards", identity, identity_key = key, assertions,
                groups = new[] { result },
                scope = "Explicit array mismatch guards through actual Normalize and late stack-protector cleanup; retained condition, captured inputs and exception order. No native recovery or reflection lowering."
            }, new JsonSerializerOptions { WriteIndented = true });
        return error == null ? 0 : 1;
    }

    private static void Check(bool condition, string message)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(message);
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x5000];
            Sections.Add(new ImageSection("code", 0x1000, 0x4000, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new ImageSection("metadata", 0x5000, 0x1000, SectionFlags.Read));
        }
    }

    private sealed class Fixture
    {
        public readonly ProgramAnalysis Analysis;
        public Fixture()
        {
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            var model = new Il2CppModel(image, metadata, binary);
            var assembly = new AssemblyModel { Name = "ArrayGuardFixture", ImageName = "ArrayGuardFixture.dll" };
            var owner = new TypeDef { Index = 0, Name = "Owner", Namespace = "Fixture", Assembly = assembly,
                Token = 0x02000001, Flags = 1 };
            owner.Sig = model.Sigs.TypeDef(owner);
            model.Assemblies = [assembly]; model.Types = [owner]; model.Methods = []; model.MethodInsts = [];
            assembly.Types.Add(owner);
            var helpers = new Helpers();
            Add(IsInst, HelperKind.IsInst, 2, false, true);
            Add(Mismatch, HelperKind.GetArrayTypeMismatchException, 0, false, true);
            Add(Raise, HelperKind.Throw, 1, true, false);
            Add(Bounds, HelperKind.GetIndexOutOfRangeException, 0, false, true);
            Add(StackFail, HelperKind.StackCheckFail, 0, true, false);
            Add(ReadProbe, HelperKind.None, 1, false, false);
            Add(MutateField, HelperKind.None, 0, false, false);
            Add(NullFail, HelperKind.ThrowNullReference, 0, true, false);
            Add(IndexFail, HelperKind.ThrowIndexOutOfRange, 0, true, false);
            Add(DivideFail, HelperKind.ThrowDivideByZero, 0, true, false);
            Add(CastFail, HelperKind.ThrowInvalidCast, 2, true, false);
            Analysis = new ProgramAnalysis(model, helpers);

            void Add(ulong address, HelperKind kind, int args, bool noReturn, bool returns) =>
                helpers.Add(address, new HelperInfo(kind, args, noReturn, returns, "fixture_" + address.ToString("X")));
        }
    }

    private static Function NewFunction() => new() { Address = 0x2000, End = 0x4000, Regs = RegisterModel.Arm64 };
    private static Block NewBlock(Function fn)
    {
        var block = new Block { Id = fn.Blocks.Count, Start = 0x2000 + (ulong)fn.Blocks.Count * 0x80,
            End = 0x2080 + (ulong)fn.Blocks.Count * 0x80 };
        fn.Blocks.Add(block); return block;
    }
    private static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    private static Node Append(Function fn, Block block, Op op, VT type, params Node[] inputs)
    {
        Node node = fn.NewNode(op, type, block, inputs);
        node.Addr = block.Start + (ulong)block.Nodes.Count * 4;
        block.Nodes.Add(node); return node;
    }
    private static Node Constant(Function fn, long value, VT type = VT.I64)
    {
        Node node = fn.NewNode(Op.Const, type, null); node.Imm = value; return node;
    }
    private static Node Parameter(Function fn, int index, VT type = VT.I64)
    {
        Node node = fn.NewNode(Op.Param, type, null); node.Imm = index; fn.Params[index] = node; return node;
    }
    private static Node Call(Function fn, Block block, ulong target, bool noReturn, params Node[] inputs)
    {
        Node node = Append(fn, block, Op.Call, VT.None, inputs);
        node.Aux = new CallInfo { Target = target, NoReturn = noReturn,
            Slots = Enumerable.Range(0, inputs.Length).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
        return node;
    }
    private static Node Projection(Function fn, Block block, Node call)
    {
        Node node = Append(fn, block, Op.Proj, VT.I64, call); node.Imm = CallResult.IntReturn; return node;
    }
    private static bool Live(Function fn, Node node) =>
        !node.Dead && fn.Blocks.Any(block => block.Nodes.Contains(node) || block.Phis.Contains(node));

    private enum Shape { Direct, EarlyProtector, LateProtector }
    private sealed record Failure(Node Create, Node Raise, Node? Protector);

    private sealed class Graph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = NewFunction();
        public readonly Normalizer Normalizer;
        public readonly Node ArrayOwner, SubjectOwner, Array, Subject, Index, Length;
        public readonly Node Klass, ElementClass, Lookup, LookupResult, TypeCondition, TypeBranch, Store;
        public readonly Node? BoundsBranch, Probe, Mutation;
        public readonly Failure TypeFailure;
        public readonly List<Failure> Failures = [];
        public readonly int FailureSide;
        public readonly Shape Form;
        private readonly Node? threadPointer, savedSlot;
        private readonly Block? stackFailure;
        public NormalizeResult Result = null!;

        public Graph(Shape shape, bool reverse = false, bool bounds = false, bool mutate = false)
        {
            Form = shape; FailureSide = reverse ? 1 : 0;
            Normalizer = new Normalizer(Fixture.Analysis);
            Block entry = NewBlock(Function), type = NewBlock(Function);
            Block? boundsBlock = bounds ? NewBlock(Function) : null;
            Block success = NewBlock(Function);
            ArrayOwner = Parameter(Function, 0); SubjectOwner = Parameter(Function, 1);
            Index = Parameter(Function, 2); Length = Parameter(Function, 3);
            Array = Append(Function, entry, Op.Load, VT.I64,
                Append(Function, entry, Op.Add, VT.I64, ArrayOwner, Constant(Function, 0x80)));
            Subject = Append(Function, entry, Op.Load, VT.I64,
                Append(Function, entry, Op.Add, VT.I64, SubjectOwner, Constant(Function, 0x20)));
            if (shape != Shape.Direct)
            {
                threadPointer = Parameter(Function, A64Lifter.VarTpidr);
                Node sp = Parameter(Function, Function.Regs.StackPointer);
                savedSlot = Append(Function, entry, Op.Add, VT.I64, sp, Constant(Function, -16));
                Node originalGuard = Append(Function, entry, Op.Load, VT.I64,
                    Append(Function, entry, Op.Add, VT.I64, threadPointer, Constant(Function, 0x28)));
                Append(Function, entry, Op.Store, VT.None, savedSlot, originalGuard);
                stackFailure = NewBlock(Function);
                Call(Function, stackFailure, StackFail, true);
                Append(Function, stackFailure, Op.Unreachable, VT.None);
                if (shape == Shape.LateProtector)
                    Probe = Call(Function, entry, ReadProbe, false,
                        Append(Function, entry, Op.Add, VT.I64, sp, Constant(Function, -64)));
            }
            if (mutate) Mutation = Call(Function, entry, MutateField, false);
            Node nullSubject = Append(Function, entry, Op.CmpEq, VT.I1, Subject, Constant(Function, 0));
            Append(Function, entry, Op.Branch, VT.None, nullSubject);
            Edge(entry, boundsBlock ?? success); Edge(entry, type);

            Klass = Append(Function, type, Op.Load, VT.I64, Array);
            ElementClass = Append(Function, type, Op.Load, VT.I64,
                Append(Function, type, Op.Add, VT.I64, Klass, Constant(Function, 0x40)));
            Lookup = Call(Function, type, IsInst, false, Subject, ElementClass);
            LookupResult = Projection(Function, type, Lookup);
            TypeCondition = Append(Function, type, reverse ? Op.CmpNe : Op.CmpEq, VT.I1,
                LookupResult, Constant(Function, 0));
            TypeBranch = Append(Function, type, Op.Branch, VT.None, TypeCondition);
            Block typeFailure = NewBlock(Function);
            TypeFailure = ThrowPath(typeFailure, Mismatch);
            if (reverse) { Edge(type, boundsBlock ?? success); Edge(type, typeFailure); }
            else { Edge(type, typeFailure); Edge(type, boundsBlock ?? success); }

            if (boundsBlock != null)
            {
                Node outside = Append(Function, boundsBlock, Op.CmpLeU, VT.I1, Length, Index);
                BoundsBranch = Append(Function, boundsBlock, Op.Branch, VT.None, outside);
                Block boundsFailure = NewBlock(Function);
                ThrowPath(boundsFailure, Bounds);
                Edge(boundsBlock, boundsFailure); Edge(boundsBlock, success);
            }
            Node offset = Append(Function, success, Op.Add, VT.I64,
                Append(Function, success, Op.Shl, VT.I64, Index, Constant(Function, 3)), Constant(Function, 0x20));
            Node address = Append(Function, success, Op.Add, VT.I64, Array, offset);
            Store = Append(Function, success, Op.Store, VT.None, address, Subject);
            Append(Function, success, Op.Return, VT.None, Index);
        }

        private Failure ThrowPath(Block block, ulong helper)
        {
            Node create = Call(Function, block, helper, false);
            Node exception = Projection(Function, block, create);
            Node? protector = null;
            Block throwing = block;
            if (Form != Shape.Direct)
            {
                Node current = Append(Function, block, Op.Load, VT.I64,
                    Append(Function, block, Op.Add, VT.I64, threadPointer!, Constant(Function, 0x28)));
                Node saved = Append(Function, block, Op.Load, VT.I64, savedSlot!);
                Node corrupt = Append(Function, block, Op.CmpNe, VT.I1, current, saved);
                protector = Append(Function, block, Op.Branch, VT.None, corrupt);
                throwing = NewBlock(Function);
                Edge(block, stackFailure!); Edge(block, throwing);
            }
            Node raise = Call(Function, throwing, Raise, true, exception);
            Append(Function, throwing, Op.Unreachable, VT.None);
            var path = new Failure(create, raise, protector);
            Failures.Add(path); return path;
        }

        public void Run() => Result = Normalizer.Run(Function);
        public bool Complete(int bytes)
        {
            // This models a caller-supplied, exact read extent for one synthetic call. It grants no
            // pointer-store or returned-alias permission and makes no claim about a native callee.
            Func<Node, int, int> extent = (call, input) => ReferenceEquals(call, Probe) && input == 0 ? bytes : -1;
            Func<Node, int, long?> dynamicExtent = (_, _) => null;
            Func<Node, long, Node[]?> parks = (_, _) => null;
            Func<Node, long?> offset = _ => null;
            return (bool)typeof(Normalizer).GetMethod("CompleteStackProtectionChecks", Instance)!
                .Invoke(Normalizer, [Function, Result, extent, dynamicExtent, parks, offset, null])!;
        }
        public void Cleanup() { DeadCode.Run(Function); Normalizer.Cleanup(Function); }
    }

    private static void Retained(Graph graph, string why)
    {
        Check(Live(graph.Function, graph.TypeBranch) && graph.TypeBranch.Op == Op.Branch &&
              ReferenceEquals(graph.TypeBranch.In[0], graph.TypeCondition), why + ": original condition and branch stay");
        Check(Live(graph.Function, graph.Lookup) && Live(graph.Function, graph.LookupResult) &&
              ReferenceEquals(graph.TypeCondition.In[0], graph.LookupResult),
            why + ": the real IsInst result remains used, so unused-lookup removal cannot erase it");
        Check(ReferenceEquals(graph.Lookup.In[0], graph.Subject) && ReferenceEquals(graph.Lookup.In[1], graph.ElementClass) &&
              ReferenceEquals(graph.Klass.In[0], graph.Array), why + ": original captured object and runtime class input stay");
        Check(Live(graph.Function, graph.TypeFailure.Create) && Live(graph.Function, graph.TypeFailure.Raise),
            why + ": both exception creation and explicit throw remain");
        Check(Live(graph.Function, graph.Store) && ReferenceEquals(graph.Store.In[1], graph.Subject) &&
              ReferenceEquals(graph.Store.In[0].In[0], graph.Array), why + ": original store inputs stay");
        Check(graph.Result.Casts.Count == 0, why + ": no invalid-cast fact substitutes for array covariance");
        var uses = DeadCode.Uses(graph.Function);
        Check(uses.TryGetValue(graph.LookupResult, out List<Node>? consumers) && consumers.Contains(graph.TypeCondition),
            why + ": the condition is a live projection consumer");
    }

    private static void GuardPaths()
    {
        foreach (bool reverse in new[] { false, true })
        {
            var direct = new Graph(Shape.Direct, reverse, mutate: true);
            ulong branchAddress = direct.TypeBranch.Addr;
            direct.Run(); Retained(direct, "Direct mismatch guard");
            Check(direct.TypeBranch.Addr == branchAddress && direct.Result.GuardsRemoved == 0,
                "A direct mismatch exclusion neither invents a check nor counts one as removed");
            Check(ReferenceEquals(direct.TypeFailure.Create.Block, direct.TypeFailure.Raise.Block),
                "The direct two-call throw shape really reaches ClassifyThrowBlock");
            Check(Trace(direct, assignable: false, nullSubject: false, index: 0).Status == "ArrayTypeMismatch",
                "A failed direct type check still throws");
            Check(Trace(direct, assignable: false, nullSubject: true, index: 0) is { Status: "return", Lookups: 0, Stores: 1 },
                "The original null bypass reaches the store without evaluating IsInst");

            var early = new Graph(Shape.EarlyProtector, reverse);
            early.Run(); Retained(early, "Early proved protector cleanup");
            Check(early.Result.GuardsRemoved == 1 && early.TypeFailure.Protector!.Op == Op.Jump,
                "Actual initial normalization removes only the proven canary branch");
            Check(ReferenceEquals(early.TypeFailure.Create.Block, early.TypeFailure.Raise.Block),
                "Structural cleanup exposes the same direct mismatch throw and still preserves its guard");

            var late = new Graph(Shape.LateProtector, reverse, bounds: true, mutate: true);
            late.Run(); Retained(late, "Before late protector proof");
            Check(late.Failures.All(path => Live(late.Function, path.Protector!) && path.Protector!.Op == Op.Branch) &&
                  late.BoundsBranch!.Op == Op.Branch, "Unknown read reach keeps both nested failures until the late proof");
            Check(!late.Complete(-1) && !late.Complete(64),
                "Unknown or canary-overlapping reach cannot remove either protector");
            Check(late.Failures.All(path => path.Protector!.Op == Op.Branch),
                "A refused late proof leaves the original nested branches untouched");
            Check(late.Complete(8), "The exact disjoint eight-byte read enables the real late protector pass");
            late.Cleanup(); Retained(late, "After CompleteStackProtectionChecks, DeadCode and Cleanup");
            Check(late.Result.GuardsRemoved == 2 && late.Failures.All(path =>
                      path.Protector!.Op == Op.Jump && ReferenceEquals(path.Create.Block, path.Raise.Block)),
                "Only the two proven canary branches disappear; their exception effects merge in original order");
            Check(Live(late.Function, late.BoundsBranch!) && late.BoundsBranch!.Op == Op.Branch,
                "The structural late cleanup does not silently rerun ordinary guard deletion");
            foreach ((bool assignable, bool nullSubject, long index, string expected, int lookups, int stores) in new[]
            {
                (false, false, 0L, "ArrayTypeMismatch", 1, 0),
                (false, false, 4L, "ArrayTypeMismatch", 1, 0),
                (false, false, -1L, "ArrayTypeMismatch", 1, 0),
                (true, false, 4L, "IndexOutOfRange", 1, 0),
                (true, false, 0L, "return", 1, 1),
                (false, true, 4L, "IndexOutOfRange", 0, 0),
                (false, true, 0L, "return", 0, 1)
            })
            {
                PathResult result = Trace(late, assignable, nullSubject, index);
                Check(result.Status == expected && result.Lookups == lookups && result.Stores == stores,
                    "Retained paths preserve type-before-bounds, unsigned bounds, null bypass and single evaluation");
                if (lookups != 0)
                    Check(result.LookupClass == 0x60100,
                        "Reassigning the source field after capture does not replace the array used for its runtime element class");
            }
            late.Run(); Retained(late, "A later full Normalize sees the now-direct throw");
            Check(!Live(late.Function, late.BoundsBranch!) || late.BoundsBranch!.Op != Op.Branch,
                "A later full pass retains the existing ordinary bounds behavior while preserving the explicit type guard");
        }

        var ordinaryBounds = new Graph(Shape.Direct, bounds: true);
        ordinaryBounds.Run(); Retained(ordinaryBounds, "Direct type guard followed by ordinary bounds");
        Check(ordinaryBounds.Result.GuardsRemoved == 1 &&
              (!Live(ordinaryBounds.Function, ordinaryBounds.BoundsBranch!) || ordinaryBounds.BoundsBranch!.Op != Op.Branch),
            "Only the ordinary bounds guard is removed from the direct combined shape");
    }

    private sealed record PathResult(string Status, int Lookups, int Stores, long LookupClass);

    // Evaluate the already normalized synthetic graph, with an explicit IsInst outcome. This independent
    // path check detects exception-order changes; it does not claim an emitted CLR program or native run.
    private static PathResult Trace(Graph graph, bool assignable, bool nullSubject, long index)
    {
        const long arrayOwner = 0x21000, subjectOwner = 0x22000, oldArray = 0x40000, newArray = 0x50000;
        var values = new Dictionary<Node, long>();
        foreach ((int register, Node parameter) in graph.Function.Params)
            values[parameter] = register switch
            {
                0 => arrayOwner, 1 => subjectOwner, 2 => index, 3 => 4,
                A64Lifter.VarSp => 0x10000, A64Lifter.VarTpidr => 0xF000, _ => 0
            };
        var memory = new Dictionary<long, long>
        {
            [arrayOwner + 0x80] = oldArray, [subjectOwner + 0x20] = nullSubject ? 0 : 0x30000,
            [oldArray] = 0x60000, [0x60040] = 0x60100, [newArray] = 0x70000,
            [0x70040] = 0x70100, [0xF028] = 0x12345678
        };
        var callResults = new Dictionary<Node, long>();
        int lookups = 0, stores = 0;
        long lookupClass = 0;
        long Value(Node node)
        {
            if (values.TryGetValue(node, out long found)) return found;
            long result = node.Op switch
            {
                Op.Const => node.Imm,
                Op.Add => unchecked(Value(node.In[0]) + Value(node.In[1])),
                Op.Shl => unchecked(Value(node.In[0]) << (int)Value(node.In[1])),
                Op.Load => memory[Value(node.In[0])],
                Op.Proj => callResults[node.In[0]],
                Op.CmpEq => Value(node.In[0]) == Value(node.In[1]) ? 1 : 0,
                Op.CmpNe => Value(node.In[0]) != Value(node.In[1]) ? 1 : 0,
                Op.CmpLeU => unchecked((ulong)Value(node.In[0])) <= unchecked((ulong)Value(node.In[1])) ? 1 : 0,
                _ => throw new InvalidOperationException("Unexpected retained expression " + node.Op)
            };
            values[node] = result; return result;
        }
        Block block = graph.Function.Entry;
        for (int step = 0; step < 32; step++)
        {
            Block? next = null;
            foreach (Node node in block.Nodes.Where(n => !n.Dead))
            {
                if (node.Op == Op.Call)
                {
                    ulong target = ((CallInfo)node.Aux!).Target;
                    if (target == IsInst)
                    {
                        lookups++; lookupClass = Value(node.In[1]);
                        long subject = Value(node.In[0]);
                        callResults[node] = assignable ? subject : 0;
                    }
                    else if (target == Mismatch || target == Bounds) callResults[node] = target == Mismatch ? 11 : 12;
                    else if (target == Raise)
                    {
                        string status = Value(node.In[0]) switch
                        {
                            11 => "ArrayTypeMismatch", 12 => "IndexOutOfRange",
                            _ => throw new InvalidOperationException("Unexpected exception object")
                        };
                        return new(status, lookups, stores, lookupClass);
                    }
                    else if (target == MutateField) memory[arrayOwner + 0x80] = newArray;
                    else if (target != ReadProbe) throw new InvalidOperationException("Unexpected retained call");
                }
                else if (node.Op == Op.Store)
                {
                    memory[Value(node.In[0])] = Value(node.In[1]);
                    if (ReferenceEquals(node, graph.Store)) stores++;
                }
                else if (node.Op == Op.Branch) { next = block.Succs[Value(node.In[0]) != 0 ? 0 : 1]; break; }
                else if (node.Op == Op.Jump) { next = block.Succs.Single(); break; }
                else if (node.Op == Op.Return) return new("return", lookups, stores, lookupClass);
                else if (node.Op == Op.Unreachable) throw new InvalidOperationException("Unexpected unreachable path");
                else Value(node);
            }
            block = next ?? throw new InvalidOperationException("Synthetic path has no terminator");
        }
        throw new InvalidOperationException("Synthetic path exceeded its finite block budget");
    }

    private static void OrdinaryGuards()
    {
        foreach ((ulong target, bool cast) in new[] { (NullFail, false), (IndexFail, false), (DivideFail, false), (CastFail, true) })
        {
            var fixture = new Fixture();
            Function fn = NewFunction();
            Block entry = NewBlock(fn), failure = NewBlock(fn), success = NewBlock(fn);
            Node condition = Parameter(fn, 5, VT.I1), subject = Parameter(fn, 0), klass = Parameter(fn, 1);
            Node branch = Append(fn, entry, Op.Branch, VT.None, condition);
            Edge(entry, failure); Edge(entry, success);
            Node call = Call(fn, failure, target, true, cast ? [subject, klass] : []);
            Append(fn, failure, Op.Unreachable, VT.None);
            Append(fn, success, Op.Return, VT.None, subject);
            NormalizeResult result = new Normalizer(fixture.Analysis).Run(fn);
            Check(result.GuardsRemoved == 1 && branch.Op == Op.Jump && !Live(fn, call),
                "Existing null, bounds, divide and invalid-cast guard rules remain active");
            Check(result.Casts.Count == (cast ? 1 : 0), "Only an actual invalid-cast guard creates its original cast fact");
            if (cast)
                Check(ReferenceEquals(result.Casts[0].Object, subject) && ReferenceEquals(result.Casts[0].Klass, klass),
                    "The existing invalid-cast fact keeps its original operands");
        }

        foreach (ulong target in new[] { StackFail, ReadProbe })
        {
            var fixture = new Fixture();
            Function fn = NewFunction();
            Block entry = NewBlock(fn), failure = NewBlock(fn), success = NewBlock(fn);
            Node condition = Parameter(fn, 5, VT.I1);
            Node branch = Append(fn, entry, Op.Branch, VT.None, condition);
            Edge(entry, failure); Edge(entry, success);
            Call(fn, failure, target, true, target == ReadProbe ? [Parameter(fn, 1)] : []);
            Append(fn, failure, Op.Unreachable, VT.None);
            Append(fn, success, Op.Return, VT.None, Parameter(fn, 0));
            NormalizeResult result = new Normalizer(fixture.Analysis).Run(fn);
            Check(result.GuardsRemoved == 0 && Live(fn, branch) && branch.Op == Op.Branch,
                "An unproved stack-check or unknown no-return branch is still not an ordinary implicit guard");
        }
    }
}
