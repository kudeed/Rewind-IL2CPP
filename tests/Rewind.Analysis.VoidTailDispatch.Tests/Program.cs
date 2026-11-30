using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private const string Group = "void-tail-dispatch";
    private const string Scope = "Synthetic complete virtual-call meanings, strict void-tail request and existing per-edge SSA split; no native lift or recovery.";
    private static int assertions;
    private static readonly List<string> cases = [];
    private static void Check(bool condition, string message)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(message);
    }
    private static object Get(object value, string name) => value.GetType().GetField(name, Instance)!.GetValue(value)!;
    private static void Set(object value, string name, object data) => value.GetType().GetField(name, Instance)!.SetValue(value, data);
    private static object Meaning(string name, params object?[] arguments) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!,
            Instance, null, arguments, null)!;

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
                default: throw new ArgumentException("Use --group, --journal and --report");
            }
        }
        if (group != Group || journal == null || report == null)
            throw new ArgumentException("The explicit fixture group, journal and new report are required.");
        if (File.Exists(report)) throw new IOException("The report already exists.");
        static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
        var identity = new
        {
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location),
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
            try { RunCases(); }
            catch (Exception exception) { error = exception.ToString(); }
        var result = new
        {
            identity_key = key, group, status = priorPass ? "skip-pass" : error == null ? "pass" : "fail",
            assertions, cases, error, utc = DateTime.UtcNow.ToString("O")
        };
        string json = JsonSerializer.Serialize(result);
        File.AppendAllText(journal, json + Environment.NewLine);
        Console.WriteLine(json);
        using (var stream = new FileStream(report, FileMode.CreateNew, FileAccess.Write, FileShare.None))
            JsonSerializer.Serialize(stream, new { identity, identity_key = key, groups = new[] { result }, scope = Scope },
                new JsonSerializerOptions { WriteIndented = true });
        return error == null ? 0 : 1;
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x2000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x2000, SectionFlags.Read | SectionFlags.Execute));
        }
    }

    private sealed class Fixture
    {
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly TypeDef Contract, Payload;
        public readonly MethodDef Caller, FirstMethod, SecondMethod;
        public readonly Function Function = new() { Address = 0x1000, End = 0x2000, Regs = RegisterModel.Arm64 };
        public readonly Block Entry, Left, Right, Join;
        public readonly Node Receiver, FirstArgument, SecondArgument, FirstCode, SecondCode, FirstInfo, SecondInfo;
        public readonly Node Target, Argument, Descriptor, Tail;
        public readonly HirBuilder Builder;
        public readonly IDictionary Meanings;

        public Fixture(bool callerVoid = true, bool secondVoid = true)
        {
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            var assembly = new AssemblyModel { Name = "VoidTailFixture", ImageName = "VoidTailFixture.dll" };
            TypeDef Define(int index, string name)
            {
                var type = new TypeDef { Index = index, Token = 0x02000001U + (uint)index, Name = name,
                    Namespace = "Fixture", Assembly = assembly, Flags = 1 };
                type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type); return type;
            }
            Contract = Define(0, "Contract"); Payload = Define(1, "Payload");
            TypeSig none = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            TypeSig integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            FirstMethod = Virtual(1, "First", 0, obj, none);
            SecondMethod = Virtual(2, "Second", 1, Payload.Sig, secondVoid ? none : integer);
            Caller = new MethodDef { Index = 0, Token = 0x06000001, Name = "Dispatch", DeclaringType = Contract,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, Address = Function.Address,
                ReturnType = callerVoid ? none : integer, Parameters =
                [
                    new ParamDef { Position = 0, Name = "receiver", Type = Contract.Sig },
                    new ParamDef { Position = 1, Name = "first", Type = obj },
                    new ParamDef { Position = 2, Name = "second", Type = Payload.Sig }
                ] };
            Contract.Methods = [Caller, FirstMethod, SecondMethod];
            Model.Assemblies = [assembly]; Model.Types = [Contract, Payload]; Model.Methods = [Caller, FirstMethod, SecondMethod];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Entry = Block(); Left = Block(); Right = Block(); Join = Block();
            Receiver = Parameter(0); FirstArgument = Parameter(1); SecondArgument = Parameter(2);
            Node condition = Parameter(3, VT.I1);
            Add(Entry, Op.Branch, VT.None, condition); Edge(Entry, Left); Edge(Entry, Right);
            FirstCode = Add(Left, Op.Load, VT.I64, Constant(0x1800));
            FirstInfo = Add(Left, Op.Load, VT.I64, Constant(0x1808));
            Add(Left, Op.Jump, VT.None); Edge(Left, Join);
            SecondCode = Add(Right, Op.Load, VT.I64, Constant(0x1810));
            SecondInfo = Add(Right, Op.Load, VT.I64, Constant(0x1818));
            Add(Right, Op.Jump, VT.None); Edge(Right, Join);
            Target = Phi(Join, FirstCode, SecondCode);
            Argument = Phi(Join, FirstArgument, SecondArgument);
            Descriptor = Phi(Join, FirstInfo, SecondInfo);
            Tail = Add(Join, Op.TailCall, VT.None, Target, Receiver, Argument, Descriptor);
            Tail.Aux = new CallInfo { Indirect = true, Slots =
                [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            Builder = new HirBuilder(Analysis, new LiftedMethod { Function = Function, Method = Caller,
                ClassArguments = [], MethodArguments = [], Normalization = new NormalizeResult(),
                Abi = Analysis.Abi.For(Caller, [], []) });
            Meanings = (IDictionary)Get(Builder, "_sem");
            // These are already independently established ordinary virtual meanings. This boundary
            // fixture exercises their edge correlation and tail handling, not native vtable decoding.
            Meanings[Receiver] = Meaning("SVal", new HArg(0) { Type = Contract.Sig });
            Meanings[FirstArgument] = Meaning("SVal", new HArg(1) { Type = obj });
            Meanings[SecondArgument] = Meaning("SVal", new HArg(2) { Type = Payload.Sig });
            Meanings[FirstCode] = Meaning("SVTable", Receiver, 0, false);
            Meanings[FirstInfo] = Meaning("SVTable", Receiver, 0, true);
            Meanings[SecondCode] = Meaning("SVTable", Receiver, 1, false);
            Meanings[SecondInfo] = Meaning("SVTable", Receiver, 1, true);

            MethodDef Virtual(int index, string name, ushort slot, TypeSig parameter, TypeSig result) =>
                new() { Index = index, Token = 0x06000001U + (uint)index, Name = name, DeclaringType = Contract,
                    Flags = 0x46, Slot = slot, ReturnType = result,
                    Parameters = [new ParamDef { Position = 0, Name = "value", Type = parameter }] };
        }

        public Block Block()
        {
            var block = new Block { Id = Function.Blocks.Count, Scope = -1,
                Start = 0x1000 + (ulong)Function.Blocks.Count * 0x80,
                End = 0x1080 + (ulong)Function.Blocks.Count * 0x80 };
            Function.Blocks.Add(block); return block;
        }
        public static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        public Node Add(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
        }
        public Node Phi(Block block, params Node[] inputs)
        {
            Node node = Function.NewNode(Op.Phi, VT.I64, block, inputs); block.Phis.Add(node); return node;
        }
        public Node Constant(long value)
        {
            Node node = Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node;
        }
        public Node Parameter(int index, VT type = VT.I64)
        {
            Node node = Function.NewNode(Op.Param, type, null); node.Imm = index; Function.Params[index] = node; return node;
        }
        public bool Request()
        {
            Set(Builder, "_cfg", new Cfg(Function));
            var positions = (IDictionary)Get(Builder, "_position");
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++)
                {
                    positions[block.Nodes[i]] = i;
                    block.Nodes[i].Addr = block.Start + (ulong)i * 4;
                }
            typeof(HirBuilder).GetMethod("RequestVirtualCallSplit", Instance)!.Invoke(Builder, [Tail, Target]);
            return Builder.MergedObjects.Contains(Target);
        }
    }

    private static Node Single(Node node)
    {
        var seen = new HashSet<Node>();
        while (node.Op == Op.Phi && node.In.Length == 1 && seen.Add(node)) node = node.In[0];
        return node;
    }

    private static void RunCases()
    {
        var good = new Fixture();
        Check(good.Request(), "A fully bound terminal void-to-void virtual tail requests the existing split");
        ulong address = good.Tail.Addr;
        Block[] entryEdges = good.Entry.Succs.ToArray();
        Check(ClassMerges.SplitAt(good.Function, good.Builder.MergedObjects), "The actual existing SSA splitter accepts the proved terminal block");
        Node[] tails = good.Function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.Op == Op.TailCall).ToArray();
        Check(tails.Length == 2 && tails.All(n => n.Addr == address && n.Block!.Succs.Count == 0 &&
            ReferenceEquals(n.Block.Terminator, n)), "Each original incoming path keeps one terminal tail at the same native position");
        foreach (Node tail in tails)
        {
            Node code = Single(tail.In[0]);
            bool first = ReferenceEquals(code, good.FirstCode);
            Check(first || ReferenceEquals(code, good.SecondCode), "The split chooses a proved code leaf");
            Check(ReferenceEquals(Single(tail.In[1]), good.Receiver) &&
                ReferenceEquals(Single(tail.In[2]), first ? good.FirstArgument : good.SecondArgument) &&
                ReferenceEquals(Single(tail.In[3]), first ? good.FirstInfo : good.SecondInfo),
                "Code, receiver, argument and MethodInfo remain correlated on the same original edge");
        }
        Check(good.Entry.Succs.SequenceEqual(entryEdges) && good.Function.Blocks.SelectMany(b => b.Nodes)
            .All(n => n.Op != Op.Call), "No ordinary call or extra continuation replaces the tail operation");
        Check(!ReferenceEquals(tails[0].Aux, tails[1].Aux) &&
            !ReferenceEquals(((CallInfo)tails[0].Aux!).Slots, ((CallInfo)tails[1].Aux!).Slots),
            "Clones retain independent complete call records and slot lists");
        cases.Add("terminal_void_virtual_tail");

        void Reject(string name, Action<Fixture> mutate, bool callerVoid = true, bool secondVoid = true)
        {
            var f = new Fixture(callerVoid, secondVoid); mutate(f);
            Check(!f.Request() && f.Builder.MergedObjects.Count == 0, name + " must keep its unresolved tail");
            cases.Add(name);
        }
        Reject("nonvoid_caller", _ => { }, callerVoid: false);
        Reject("nonvoid_candidate", _ => { }, secondVoid: false);
        Reject("nonterminal_tail", f => f.Add(f.Join, Op.Return, VT.None));
        Reject("tail_successor", f => { Block exit = f.Block(); f.Add(exit, Op.Return, VT.None); Fixture.Edge(f.Join, exit); });
        Reject("exception_region", f => f.Function.TryRegions.Add(new TryRegionInfo { Index = 0 }));
        Reject("protected_block", f => f.Join.Scope = 0);
        Reject("duplicate_physical_slot", f => ((CallInfo)f.Tail.Aux!).Slots[3] = new(ArgSlotKind.IntReg, 1));
        Reject("wrong_descriptor_slot", f => f.Meanings[f.SecondInfo] = Meaning("SVTable", f.Receiver, 0, true));
        Reject("wrong_descriptor_receiver", f =>
        {
            Node other = f.Parameter(7); f.Meanings[other] = Meaning("SVal", new HArg(7) { Type = f.Contract.Sig });
            f.Meanings[f.SecondInfo] = Meaning("SVTable", other, 1, true);
        });
        Reject("wrong_receiver", f => f.Tail.In[1] = f.FirstArgument);
        Reject("unproved_argument_type", f => f.Meanings[f.SecondArgument] =
            Meaning("SVal", new HArg(2) { Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8) }));
        Reject("missing_virtual_target", f => f.Meanings[f.SecondCode] =
            Meaning("SVal", new HArg(8) { Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I) }));
        Reject("mismatched_phi_arity", f => f.Target.In = [f.FirstCode]);
        Reject("foreign_target_block", f => f.Target.Block = f.Left);
        Reject("no_method_choice", f =>
        {
            f.Meanings[f.SecondCode] = Meaning("SVTable", f.Receiver, 0, false);
            f.Meanings[f.SecondInfo] = Meaning("SVTable", f.Receiver, 0, true);
        });
        Reject("nonreturning_call_record", f => ((CallInfo)f.Tail.Aux!).NoReturn = true);
    }
}
