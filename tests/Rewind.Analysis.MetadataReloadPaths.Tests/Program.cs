using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Synthetic CFG/metadata fixtures. No native method is lifted or recovered by this executable.
internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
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
                default: throw new ArgumentException("Use --group metadata-reload-null-paths --journal file.jsonl --report file.json");
            }
        }
        if (group != "metadata-reload-null-paths" || journal == null || report == null)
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
            try { ReloadPaths(); }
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
                suite = "class-metadata-reload-null-paths", identity, identity_key = key, assertions,
                groups = new[] { result },
                scope = "Exact class readiness with one ordinary conditional reload and a retained null sink; no native recovery."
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
        public void Word(ulong address, uint opcode) =>
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(address - MemoryBase), 4), opcode);
        public void SetPointerSize(int size) => PointerSize = size;
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly ProgramAnalysis Analysis;
        public readonly Il2CppModel Model;
        public readonly TypeDef Owner, Other;
        public readonly MethodDef Method, OtherMethod;
        public readonly TypeSig OwnT, ForeignT;
        public readonly Dictionary<(string, uint), RgctxItem[]> Contexts;
        public readonly Helpers Helpers = new();
        public Fixture()
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "ReloadPathFixture", ImageName = "ReloadPathFixture.dll" };
            Owner = new TypeDef { Index = 0, Name = "Owner", Namespace = "Fixture", Assembly = assembly, Token = 0x02000001, Flags = 1 };
            Other = new TypeDef { Index = 1, Name = "Other", Namespace = "Fixture", Assembly = assembly, Token = 0x02000002, Flags = 1 };
            Owner.Sig = Model.Sigs.TypeDef(Owner); Other.Sig = Model.Sigs.TypeDef(Other);
            MethodDef DefineMethod(int index)
            {
                var method = new MethodDef
                {
                    Index = index, Name = index == 0 ? "Read" : "Other", DeclaringType = Owner,
                    Token = 0x06000001U + (uint)index, Flags = 6, Slot = MethodDef.InvalidSlot,
                    ReturnType = Owner.Sig, Parameters = [new ParamDef { Name = "source", Type = Owner.Sig }]
                };
                method.GenericParameters =
                    [new GenericParam { Index = index, Position = 0, Name = "T", IsMethodParameter = true, OwnerMethod = method }];
                return method;
            }
            Method = DefineMethod(0); OtherMethod = DefineMethod(1);
            OwnT = Model.Sigs.GenericParam(Method.GenericParameters[0]);
            ForeignT = Model.Sigs.GenericParam(OtherMethod.GenericParameters[0]);
            Owner.Methods = [Method, OtherMethod];
            Model.Assemblies = [assembly]; Model.Types = [Owner, Other]; Model.Methods = [Method, OtherMethod];
            Model.MethodInsts = []; assembly.Types.AddRange([Owner, Other]);
            Contexts = new()
            {
                [(assembly.ImageName, Method.Token)] =
                    [new(RgctxKind.Type, OwnT, null), new(RgctxKind.Class, OwnT, null)]
            };
            typeof(Il2CppModel).GetField("_rgctx", Instance)!.SetValue(Model, Contexts);
            Helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "known_class_init_slow"));
            Helpers.Add(0x1500, new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "known_null_throw"));
            Analysis = new ProgramAnalysis(Model, Helpers);
            Analysis.Defaults.Slots[0x5000] = Owner; Analysis.Defaults.Slots[0x5010] = Other;
        }
    }

    private static Block NewBlock(Function function)
    {
        var block = new Block
        {
            Id = function.Blocks.Count, Start = 0x1000 + (ulong)function.Blocks.Count * 0x80,
            End = 0x1080 + (ulong)function.Blocks.Count * 0x80
        };
        function.Blocks.Add(block); return block;
    }
    private static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    private static Node Constant(Function function, long value, VT type = VT.I64)
    {
        Node node = function.NewNode(Op.Const, type, null); node.Imm = value; return node;
    }
    private static Node Append(Function function, Block block, Op op, VT type, params Node[] inputs)
    {
        Node node = function.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
    }
    private static Node Parameter(Function function, int index, VT type = VT.I64)
    {
        Node node = function.NewNode(Op.Param, type, null); node.Imm = index; function.Params[index] = node; return node;
    }

    private sealed class Graph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x1000, End = 0x5000, Regs = RegisterModel.Arm64 };
        public readonly Block Entry, Guard, Slow, Join, Failure;
        public readonly Node Ordinary, Klass, FlagAddress, Flag, FastValue, ReloadAddress, Reload, Initialize, Projection;
        public readonly Node Branch, Condition, Mask, Merge, SideUse, NullTest, NullBranch, Throw;
        public readonly Node? MethodAddress;
        public readonly bool OwnGeneric, Nonzero;
        public bool InstallContext = true;
        public TypeSig[]? ContextArguments;
        private ulong nextLoad = 0x1100;

        public Graph(bool ownGeneric = false, bool nonzero = true, bool equalNull = true, bool sharedSink = false)
        {
            OwnGeneric = ownGeneric; Nonzero = nonzero;
            Entry = NewBlock(Function); Guard = NewBlock(Function); Slow = NewBlock(Function);
            Join = NewBlock(Function); Failure = NewBlock(Function);
            Ordinary = Parameter(Function, 1);
            Node firstAddress = Append(Function, Entry, Op.Add, VT.I64, Ordinary, Constant(Function, 0x20));
            FastValue = Load(Entry, VT.I64, firstAddress);
            if (sharedSink)
            {
                Append(Function, Entry, Op.Branch, VT.None, Parameter(Function, 4, VT.I1));
                Edge(Entry, Guard); Edge(Entry, Failure);
            }
            else { Append(Function, Entry, Op.Jump, VT.None); Edge(Entry, Guard); }
            if (ownGeneric)
            {
                MethodAbi abi = Fixture.Analysis.Abi.For(Fixture.Method, [], [Fixture.OwnT]);
                AbiParam hidden = abi.Params.Single(parameter => parameter.Role == ParamRole.MethodInfo);
                if (!abi.Known || hidden.Pass != PassKind.Integer || hidden.Count != 1)
                    throw new InvalidOperationException("The synthetic method requires a known MethodInfo ABI.");
                Node method = Parameter(Function, Function.Regs.IntArgs[Function.Regs.IntRegisterOf(hidden.Position)]);
                MethodAddress = Append(Function, Guard, Op.Add, VT.I64, method, Constant(Function, 0x38));
                Node table = Load(Guard, VT.I64, MethodAddress);
                Node entry = Append(Function, Guard, Op.Add, VT.I64, table, Constant(Function, 8));
                Klass = Load(Guard, VT.I64, entry);
            }
            else Klass = Load(Guard, VT.I64, Constant(Function, 0x5000));
            FlagAddress = Append(Function, Guard, Op.Add, VT.I64, Klass, Constant(Function, Fixture.Analysis.Klass.Bitflags));
            Flag = Load(Guard, VT.I16, FlagAddress);
            Node wide = Append(Function, Guard, Op.ZExt, VT.I32, Flag);
            Mask = Append(Function, Guard, Op.And, VT.I32, wide, Constant(Function, 1, VT.I32));
            Condition = Append(Function, Guard, nonzero ? Op.CmpNe : Op.CmpEq, VT.I1, Mask, Constant(Function, 0, VT.I32));
            Branch = Append(Function, Guard, Op.Branch, VT.None, Condition);
            if (nonzero) { Edge(Guard, Join); Edge(Guard, Slow); }
            else { Edge(Guard, Slow); Edge(Guard, Join); }
            Initialize = Append(Function, Slow, Op.Call, VT.None, Klass);
            Initialize.Aux = new CallInfo { Target = 0x1400, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Projection = Append(Function, Slow, Op.Proj, VT.I64, Initialize); Projection.Imm = CallResult.IntReturn;
            ReloadAddress = Append(Function, Slow, Op.Add, VT.I64, Ordinary, Constant(Function, 0x20));
            Reload = Load(Slow, VT.I64, ReloadAddress);
            NullTest = Append(Function, Slow, equalNull ? Op.CmpEq : Op.CmpNe, VT.I1, Reload, Constant(Function, 0));
            NullBranch = Append(Function, Slow, Op.Branch, VT.None, NullTest);
            if (equalNull) { Edge(Slow, Failure); Edge(Slow, Join); }
            else { Edge(Slow, Join); Edge(Slow, Failure); }
            Merge = Function.NewNode(Op.Phi, VT.I64, Join,
                Join.Preds.Select(predecessor => ReferenceEquals(predecessor, Slow) ? Reload : FastValue).ToArray());
            Join.Phis.Add(Merge);
            SideUse = Append(Function, Join, Op.Select, VT.I64, Condition, Constant(Function, 3), Constant(Function, 7));
            Append(Function, Join, Op.Return, VT.None, Merge);
            Throw = Append(Function, Failure, Op.Call, VT.None);
            Throw.Aux = new CallInfo { Target = 0x1500, NoReturn = true };
            Append(Function, Failure, Op.Unreachable, VT.None);
        }

        public Node Load(Block block, VT type, Node address)
        {
            Node node = Append(Function, block, Op.Load, type, address);
            node.Addr = nextLoad; nextLoad += 4;
            Fixture.Image.Word(node.Addr, type == VT.I16 ? 0x79400000U : 0xF9400000U); return node;
        }
        public Node BeforeTerminator(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs);
            block.Nodes.Insert(block.Nodes.Count - 1, node); return node;
        }
        public Node OtherKlass()
        {
            Node node = BeforeTerminator(Entry, Op.Load, VT.I64, Constant(Function, 0x5010));
            node.Addr = nextLoad; nextLoad += 4; Fixture.Image.Word(node.Addr, 0xF9400000U); return node;
        }
        public void Run()
        {
            var normalizer = new Normalizer(Fixture.Analysis);
            typeof(Normalizer).GetField("_fn", Instance)!.SetValue(normalizer, Function);
            typeof(Normalizer).GetField("_b", Instance)!.SetValue(normalizer, new IrBuilder(Function));
            typeof(Normalizer).GetField("_result", Instance)!.SetValue(normalizer, new NormalizeResult());
            if (OwnGeneric && InstallContext)
            {
                Type contextType = typeof(Normalizer).GetNestedType("MethodContext", BindingFlags.NonPublic)!;
                object context = contextType.GetConstructors(Instance).Single(constructor => constructor.GetParameters().Length == 5)
                    .Invoke([Fixture.Method, Array.Empty<TypeSig>(), ContextArguments ?? [Fixture.OwnT],
                        Fixture.Analysis.Abi.For(Fixture.Method, [], [Fixture.OwnT]), null]);
                typeof(Normalizer).GetField("_methodContext", Instance)!.SetValue(normalizer, context);
            }
            typeof(Normalizer).GetMethod("NormalizeInitializationGuards", Instance)!.Invoke(normalizer, null);
        }
        public bool Folded => Branch.In[0].IsConstValue(Nonzero ? 1 : 0);
    }

    private static void Accepted(Graph graph, string why)
    {
        Node[] inputs = (Node[])graph.Merge.In.Clone(), slow = graph.Slow.Nodes.Where(node => !node.Dead).ToArray(),
            sink = graph.Failure.Nodes.Where(node => !node.Dead).ToArray();
        Block[] preds = graph.Join.Preds.ToArray(), slowEdges = graph.Slow.Succs.ToArray(),
            fastEdges = graph.Guard.Succs.ToArray(), sinkPreds = graph.Failure.Preds.ToArray();
        Node[] nullInputs = (Node[])graph.NullTest.In.Clone();
        graph.Run();
        Check(graph.Folded, why);
        Check(graph.Merge.In.SequenceEqual(inputs) && graph.Join.Preds.SequenceEqual(preds),
            "Every original fast/slow phi value and its edge order is unchanged");
        Check(graph.Slow.Nodes.SequenceEqual(slow) && graph.Failure.Nodes.SequenceEqual(sink),
            "The initializer, ordinary reload, null branch and shared throw sink are preserved");
        Check(graph.Slow.Succs.SequenceEqual(slowEdges) && graph.Guard.Succs.SequenceEqual(fastEdges) &&
            graph.Failure.Preds.SequenceEqual(sinkPreds), "No original CFG edge is replaced or removed by the proof");
        Check(graph.NullTest.In.SequenceEqual(nullInputs) && ReferenceEquals(graph.NullBranch.In[0], graph.NullTest),
            "The ordinary value's null test is not forced to a constant");
        Check(!graph.Reload.Dead && !graph.Initialize.Dead && !graph.Throw.Dead &&
            !ReferenceEquals(graph.FastValue, graph.Reload), "No equality or forwarding claim is made between the two ordinary loads");
        Check(!graph.Flag.Dead && ReferenceEquals(graph.SideUse.In[0], graph.Condition),
            "Only the guard's control use is projected; unrelated packed flag consumers remain");
    }

    private static void ReloadPaths()
    {
        Accepted(new Graph(), "A single exact initializer, ordinary reload and null sink form the owned slow path");
        Accepted(new Graph(equalNull: false), "Nonzero null comparisons select the same original non-null successor");
        Accepted(new Graph(nonzero: false), "The opposite class-ready comparison preserves its original ready edge");
        Accepted(new Graph(sharedSink: true), "A shared existing null sink remains available to its other predecessor");
        Accepted(new Graph(ownGeneric: true), "An incoming MethodInfo and exact own-T Class RGCTX entry use the existing metadata proof");
        Accepted(new Graph(ownGeneric: true, sharedSink: true, equalNull: false),
            "The own-T path also retains the shared sink and reversed ordinary null comparison");
        var commuted = new Graph(); Array.Reverse(commuted.NullTest.In);
        Accepted(commuted, "Equality to a zero pointer can name the zero operand first");
        var reordered = new Graph(); reordered.Join.Preds.Reverse(); Array.Reverse(reordered.Merge.In);
        Accepted(reordered, "Original phi edge ordering may be reversed if the matching values remain paired");
        var different = new Graph(); different.ReloadAddress.In[1] = Constant(different.Function, 0x28);
        Accepted(different, "A slow read is not equated to the fast snapshot even when their addresses differ");
        var direct = new Graph(); direct.Reload.In[0] = direct.Ordinary; direct.Slow.Nodes.Remove(direct.ReloadAddress);
        Accepted(direct, "An already available address does not require a synthesized address expression");

        void Reject(Action<Graph> change, string why, bool generic = false, bool shared = false)
        {
            var graph = new Graph(ownGeneric: generic, sharedSink: shared);
            change(graph); Node condition = graph.Branch.In[0];
            graph.Run();
            Check(!graph.Folded && ReferenceEquals(graph.Branch.In[0], condition), why);
        }
        Reject(g => g.Slow.Scope = 0, "The additional proof does not cross an exception scope");
        Reject(g => g.Function.TryRegions.Add(new TryRegionInfo { Index = 0 }), "Exceptional graphs retain their existing paths");
        Reject(g => g.Slow.Phis.Add(g.Function.NewNode(Op.Phi, VT.I64, g.Slow, g.FastValue)),
            "The slow block cannot introduce a phi");
        Reject(g =>
        {
            Block extra = NewBlock(g.Function); Append(g.Function, extra, Op.Jump, VT.None); Edge(extra, g.Slow);
        }, "The slow block belongs only to the original guard");
        Reject(g => g.NullBranch.Op = Op.Switch, "An arbitrary slow terminator is not a null-check path");
        Reject(g => g.NullTest.Op = Op.CmpLtU, "Only equality or inequality against a null pointer is proved");
        Reject(g => g.NullTest.In[1] = Constant(g.Function, 1), "A nonzero literal is not a null check");
        Reject(g => g.NullTest.In[1] = Constant(g.Function, 0, VT.I32), "The null comparison retains the full pointer width");
        Reject(g => g.NullTest.Block = g.Guard, "The branch comparison is an actual local definition");
        Reject(g => g.NullTest.Dead = true, "A removed comparison does not establish the slow path");
        Reject(g => g.Slow.Succs.Reverse(), "The non-null edge must be the exact original join");
        Reject(g => g.Reload.Type = VT.I32, "A partial load is not the ordinary reference reload");
        Reject(g => g.Reload.Aux = new object(), "An annotated read is not an ordinary reload");
        Reject(g => g.Reload.Addr = 0, "An unbound read lacks an ordinary native load proof");
        Reject(g => g.Fixture.Image.Word(g.Reload.Addr, 0xC8DFFC00U), "An acquire load is not an ordinary reference reload");
        Reject(g => g.Fixture.Image.Word(g.Reload.Addr, 0xF8408C00U), "A writeback load is outside this narrow read proof");
        Reject(g =>
        {
            g.Slow.Nodes.Remove(g.Reload); g.Slow.Nodes.Insert(0, g.Reload);
        }, "An ordinary reload must occur after the exact metadata initializer");
        Reject(g => g.BeforeTerminator(g.Slow, Op.Load, VT.I64, g.Ordinary),
            "Two ordinary reloads are outside this one-value conditional path");
        Reject(g => g.BeforeTerminator(g.Slow, Op.Store, VT.None, g.Ordinary, Constant(g.Function, 1)),
            "No ordinary store can be skipped");
        Reject(g => g.BeforeTerminator(g.Slow, Op.Call, VT.None).Aux = new CallInfo { Target = 0x1600 },
            "No extra call can be skipped");
        Reject(g => g.BeforeTerminator(g.Slow, Op.Add, VT.I64, g.Ordinary, Constant(g.Function, 1)),
            "The path is not generalized to arbitrary unused arithmetic");
        Reject(g => g.BeforeTerminator(g.Join, Op.Add, VT.I64, g.Projection, Constant(g.Function, 1)),
            "The initializer's optional unused return projection cannot escape the owned path");
        Reject(g => g.ReloadAddress.In[1] = Parameter(g.Function, 7), "A dynamic local address calculation remains unproved");
        Reject(g => g.ReloadAddress.Aux = new object(), "An annotated address calculation is not silently generalized");
        Reject(g =>
        {
            g.Slow.Nodes.Remove(g.ReloadAddress); g.Slow.Nodes.Insert(g.Slow.Nodes.IndexOf(g.NullTest), g.ReloadAddress);
        }, "A late address definition cannot supply an earlier reload");
        Reject(g => ((CallInfo)g.Initialize.Aux!).Target = 0x1600, "The initializer is independently identified");
        Reject(g => ((CallInfo)g.Initialize.Aux!).NoReturn = true, "A nonreturning helper cannot supply readiness");
        Reject(g => ((CallInfo)g.Initialize.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1),
            "The helper retains its exact physical one-argument ABI");
        Reject(g => g.Fixture.Helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInit, 1, false, false, "user_cctor")),
            "A user class constructor is not metadata initialization");
        Reject(g => g.Fixture.Helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInitSlow, 2, false, true, "wrong_abi")),
            "An inconsistent helper ABI does not prove readiness");
        Reject(g => g.Initialize.In[0] = g.OtherKlass(), "The helper initializes exactly the class named by the guard");
        Reject(g =>
        {
            Node unknown = Parameter(g.Function, 6); g.FlagAddress.In[0] = unknown; g.Initialize.In[0] = unknown;
        }, "An arbitrary matching pointer has no loaded managed class identity");
        Reject(g => g.Mask.In[1] = Constant(g.Function, 2, VT.I32), "Another class bit does not mean metadata-ready");
        Reject(g => g.FlagAddress.In[1] = Constant(g.Function, g.Fixture.Analysis.Klass.Bitflags + 1),
            "A neighboring field is not initialized-and-no-error");
        Reject(g => g.Fixture.Image.SetPointerSize(4), "A different pointer width is not silently admitted");
        Reject(g => g.InstallContext = false, "An incoming generic descriptor requires its actual method context", generic: true);
        Reject(g => g.ContextArguments = [g.Fixture.ForeignT],
            "A foreign unbound generic argument is not reified by this method", generic: true);
        Reject(g => g.MethodAddress!.In[0] = Parameter(g.Function, 6),
            "An arbitrary incoming register is not the context's MethodInfo pointer", generic: true);
        Reject(g => g.Fixture.Contexts[(g.Fixture.Method.DeclaringType.Assembly.ImageName, g.Fixture.Method.Token)][1] =
                new(RgctxKind.Type, g.Fixture.OwnT, null),
            "A Type entry is not a Class entry", generic: true);

        Reject(g => ((CallInfo)g.Throw.Aux!).Target = 0x1600, "An arbitrary no-return call is not a null-reference sink");
        Reject(g => ((CallInfo)g.Throw.Aux!).NoReturn = false, "The null throw retains its no-return contract");
        Reject(g => ((CallInfo)g.Throw.Aux!).Indirect = true, "An indirect target is not the exact null helper");
        Reject(g => g.Fixture.Helpers.Add(0x1500, new HelperInfo(HelperKind.ThrowIndexOutOfRange, 0, true, false, "other_throw")),
            "Another implicit exception kind is not a null sink");
        Reject(g => g.Fixture.Helpers.Add(0x1500, new HelperInfo(HelperKind.ThrowNullReference, 1, true, false, "wrong_null_abi")),
            "The null helper must have the exact zero-argument contract");
        Reject(g => g.Failure.Scope = 0, "The null sink cannot cross an exception scope");
        Reject(g => g.Failure.Phis.Add(g.Function.NewNode(Op.Phi, VT.I64, g.Failure, g.Reload)),
            "The sink has no unrelated incoming phi value");
        Reject(g => g.BeforeTerminator(g.Failure, Op.Load, VT.I64, g.Ordinary),
            "The existing throw classification alone is insufficient when an additional read exists");
        Reject(g => g.BeforeTerminator(g.Failure, Op.Add, VT.I64, g.Ordinary, Constant(g.Function, 1)),
            "The sink contains only the exact throw and unreachable terminator");
        Reject(g => g.BeforeTerminator(g.Failure, Op.Store, VT.None, g.Ordinary, Constant(g.Function, 1)),
            "An observable store in a failure arm is retained");
        Reject(g => g.Failure.Terminator!.Op = Op.Return, "A returning failure arm is not this proof");
        Reject(g => g.Failure.Terminator!.In = [g.Reload], "A malformed unreachable with operands is not admitted");
        Reject(g => g.Failure.Preds.Add(g.Slow), "Duplicate sink edge entries are not accepted");
        Reject(g => g.Entry.Scope = 0, "Every retained shared sink entrance has the same nonexceptional scope", shared: true);
        Reject(g =>
        {
            Block extra = NewBlock(g.Function); Append(g.Function, extra, Op.Jump, VT.None); Edge(extra, g.Failure);
        }, "A detached unreachable sink predecessor does not establish the shared boundary");
        Reject(g => g.Merge.In = [g.FastValue], "All join phi inputs must keep their original two-edge arity");
        Reject(g => g.Merge.In[0] = Constant(g.Function, 3, VT.I32), "Every original join phi input keeps its width");
        Reject(g => g.Join.Preds.Add(g.Guard), "An unrelated third incoming join edge remains unproved");
    }
}
