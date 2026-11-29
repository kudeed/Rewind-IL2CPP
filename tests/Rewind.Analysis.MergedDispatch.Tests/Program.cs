using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using HostRuntime = System.Runtime.CompilerServices.RuntimeHelpers;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
    private static readonly Type SVal = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal")!;
    private static readonly Type SVTable = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVTable")!;
    private static int assertions;
    private static readonly string RunId = Guid.NewGuid().ToString("N");

    private static int Main(string[] args)
    {
        string? report = null, journal = null;
        var selected = new HashSet<string>();
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            if (args[i] == "--group") selected.UnionWith(args[i + 1].Split(','));
            else if (args[i] == "--report") report = args[i + 1];
            else if (args[i] == "--journal") journal = args[i + 1];
            else throw new ArgumentException("Unknown option");
        }
        var groups = new (string Id, Action Run)[]
        {
            ("correlated", CorrelatedPaths), ("result_flow", ResultFlow),
            ("exceptions", Exceptions), ("reject_unsafe", RejectUnsafe)
        };
        if (selected.Except(groups.Select(g => g.Id)).Any()) throw new ArgumentException("Unknown group");
        var results = new List<object>();
        bool failed = false;
        foreach (var group in groups)
        {
            if (selected.Count > 0 && !selected.Contains(group.Id)) continue;
            int before = assertions;
            string? error = null;
            try { group.Run(); }
            catch (Exception ex) { error = ex.ToString(); failed = true; }
            var item = new { run_id = RunId, group = group.Id, status = error == null ? "pass" : "fail", assertions = assertions - before, error };
            results.Add(item);
            string line = JsonSerializer.Serialize(item);
            Console.WriteLine(line);
            if (journal != null) File.AppendAllText(journal, line + Environment.NewLine);
        }
        var summary = new
        {
            suite = "merged-virtual-used-results", run_id = RunId, assertions, groups = results,
            analysis_binary_sha256 = Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(typeof(HirBuilder).Assembly.Location))),
            scope = "New correlated dispatch/result fixtures only; no historical suite, full native export or Unity."
        };
        string json = JsonSerializer.Serialize(summary, new JsonSerializerOptions { WriteIndented = true });
        if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        Console.WriteLine(json);
        return failed ? 1 : 0;
    }

    private static void Check(bool value, string why)
    {
        assertions++;
        if (!value) throw new InvalidOperationException(why);
    }
    private static object Get(object target, string name) => target.GetType().GetField(name, All)?.GetValue(target) ?? target.GetType().GetProperty(name, All)!.GetValue(target)!;
    private static void Set(object target, string name, object value) => target.GetType().GetField(name, All)!.SetValue(target, value);
    private static void Backing(object target, string name, object value) => Set(target, "<" + name + ">k__BackingField", value);
    private static object Sem(Type type, params object[] values) => Activator.CreateInstance(type, All, null, values, null)!;
    private static object? Invoke(object target, string name, params object?[] values)
    {
        MethodInfo method = target.GetType().GetMethods(All).Single(m => m.Name == name && m.GetParameters().Length == values.Length);
        try { return method.Invoke(target, values); }
        catch (TargetInvocationException ex) when (ex.InnerException != null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(ex.InnerException).Throw();
            throw;
        }
    }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image() { Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0; Memory = new byte[16]; }
    }

    // A real initialized HirBuilder/CFG/AAPCS64 model. Seeded semantics stand for the lifter's
    // already recovered virtual entries. Tests execute the production call lowering, then inspect
    // and interpret its emitted control flow instead of reproducing its resolution algorithm.
    private sealed class Fixture
    {
        public readonly SigFactory Sigs = new();
        public readonly Il2CppModel Model;
        public readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0 }, Join;
        public readonly Block[] Arms;
        public readonly Node[] Objects, Targets, Descriptors;
        public readonly MethodDef[] Methods;
        public readonly Node TargetPhi, ReceiverPhi, DescriptorPhi, Call, Result;
        public readonly HirBuilder Builder;
        public readonly IDictionary Meanings;
        public readonly HMethod Hir;
        public readonly HVar Receiver, Which;
        public readonly bool WithArgument;

        public Fixture(int armCount = 2, Il2CppTypeEnum returned = Il2CppTypeEnum.String, bool argument = false)
        {
            WithArgument = argument;
            var image = new Image();
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null, [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = (Il2CppModel)HostRuntime.GetUninitializedObject(typeof(Il2CppModel));
            Backing(Model, "Image", image); Backing(Model, "Binary", binary); Backing(Model, "Sigs", Sigs);
            Backing(Model, "MethodsByAddress", new Dictionary<ulong, List<MethodDef>>());
            Backing(Model, "InstsByAddress", new Dictionary<ulong, List<MethodInst>>());
            Set(Model, "_typesByName", new Dictionary<string, TypeDef>(StringComparer.Ordinal));
            Model.Types = []; Model.Methods = []; Model.MethodInsts = [];
            Model.Assemblies = []; Model.Fields = []; Model.Parameters = []; Model.GenericParams = [];
            Arms = Enumerable.Range(0, armCount).Select(i => new Block { Id = i + 1 }).ToArray();
            Join = new Block { Id = armCount + 1, Scope = 0 };
            Function.Blocks.Add(Entry); Function.Blocks.AddRange(Arms); Function.Blocks.Add(Join);
            foreach (var arm in Arms) { Edge(Entry, arm); Edge(arm, Join); }
            Objects = new Node[armCount]; Targets = new Node[armCount]; Descriptors = new Node[armCount];
            Methods = new MethodDef[armCount];
            for (int i = 0; i < armCount; i++)
            {
                TypeDef owner = Type("Receiver" + i);
                var method = new MethodDef
                {
                    Index = i, Name = i == 0 ? "FriendlyName" : "TypeName" + i, Slot = 0,
                    DeclaringType = owner, Flags = MethodDef.Virtual | MethodDef.NewSlot,
                    ReturnType = Sigs.Primitive(returned)
                };
                if (argument) method.Parameters = [new ParameterDef { Name = "value", Type = Sigs.Primitive(Il2CppTypeEnum.I4) }];
                owner.Methods = [method];
                owner.VTable = [((uint)UsageKind.MethodDef << 29) | ((uint)i << 1)];
                Methods[i] = method; Model.Methods = [..Model.Methods, method];
                Objects[i] = Function.NewNode(Op.Param, VT.I64, Arms[i]);
                Targets[i] = Add(Arms[i], Op.Load, VT.I64, Objects[i]);
                Descriptors[i] = Add(Arms[i], Op.Load, VT.I64, Objects[i]);
                Add(Arms[i], Op.Jump, VT.None);
            }
            TargetPhi = Merge(Targets); ReceiverPhi = Merge(Objects); DescriptorPhi = Merge(Descriptors);
            Node argumentNode = Function.NewNode(Op.Param, VT.I64, Entry);
            Call = Add(Join, Op.Call, VT.None, argument
                ? [TargetPhi, ReceiverPhi, argumentNode, DescriptorPhi]
                : [TargetPhi, ReceiverPhi, DescriptorPhi]);
            Call.Addr = 0x1234;
            Call.Aux = new CallInfo
            {
                Indirect = true,
                Slots = argument
                    ? [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)]
                    : [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)]
            };
            Result = Add(Join, Op.Proj, VT.I64, Call); Result.Imm = CallResult.IntReturn;
            Add(Join, Op.Return, VT.None, Result);
            var caller = new MethodDef
            {
                Name = "Probe", DeclaringType = Type("Caller"), ReturnType = Sigs.Primitive(returned),
                Flags = MethodDef.Static, Slot = MethodDef.InvalidSlot
            };
            var layouts = new LayoutCalculator(Model);
            var abi = new Aapcs64Abi(Model, layouts);
            var program = (ProgramAnalysis)HostRuntime.GetUninitializedObject(typeof(ProgramAnalysis));
            Backing(program, "Model", Model); Backing(program, "Layouts", layouts); Backing(program, "Abi", abi);
            Backing(program, "Helpers", new Helpers()); Backing(program, "Context", new ModelCodeContext(Model));
            var lifted = new LiftedMethod { Method = caller, Function = Function, Abi = abi.For(caller, [], []), Normalization = new NormalizeResult() };
            Builder = new HirBuilder(program, lifted,
                new Dictionary<Node, TypeSig> { [ReceiverPhi] = Sigs.Primitive(Il2CppTypeEnum.Object) },
                knownDispatch: new Dictionary<Node, MethodDef[]> { [TargetPhi] = Methods });
            Set(Builder, "_cfg", new Cfg(Function));
            Meanings = (IDictionary)Get(Builder, "_sem");
            for (int i = 0; i < armCount; i++)
            {
                Meanings[Objects[i]] = Sem(SVal, new HArg(i) { Type = Methods[i].DeclaringType.Sig });
                Meanings[Targets[i]] = Sem(SVTable, Objects[i], 0, false);
                Meanings[Descriptors[i]] = Sem(SVTable, Objects[i], 0, true);
            }
            Meanings[argumentNode] = Sem(SVal, new HArg(99) { Type = Sigs.Primitive(Il2CppTypeEnum.I4) });
            var positions = (Dictionary<Node, int>)Get(Builder, "_position");
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
            Set(Builder, "_block", Join); Set(Builder, "_node", Call);
            Hir = (HMethod)Get(Builder, "_h");
            var start = new HBlock { Id = 0, Scope = Join.Scope }; Hir.Blocks.Add(start);
            Set(Builder, "_cur", start);
            Invoke(Builder, "DeclarePhis", Join);
            Receiver = ((HLocal)Get(Meanings[ReceiverPhi]!, "Expr")).Variable;
            Which = ((HLocal)Get(Meanings[TargetPhi]!, "Expr")).Variable;
        }

        private TypeDef Type(string name)
        {
            var t = new TypeDef { Index = Model.Types.Length, Name = name, Assembly = new AssemblyModel { Name = "Fixture" } };
            t.Sig = Sigs.TypeDef(t); Model.Types = [..Model.Types, t]; return t;
        }
        private static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        public Node Add(Block block, Op op, VT type, params Node[] inputs)
        {
            var node = Function.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
        }
        private Node Merge(Node[] inputs)
        {
            Node node = Function.NewNode(Op.Phi, VT.I64, Join, inputs); Join.Phis.Add(node); return node;
        }
        public bool Proves()
        {
            object?[] args = [Call, TargetPhi, Methods, null, null];
            return (bool)Invoke(Builder, "MergedResultDispatch", args)!;
        }
        public HVar Lower()
        {
            Invoke(Builder, "EmitIndirectCall", Call, false);
            HExpr value = (HExpr)Get(Meanings[Result]!, "Expr");
            Check(value is HLocal, "used call result is represented by a local at the join");
            Check(Hir.Problems.Count == 0, "proved dispatch introduces no recovery problem");
            return ((HLocal)value).Variable;
        }
        public void RefreshUses()
        {
            Set(Builder, "_uses", DeadCode.Uses(Function));
            var positions = (Dictionary<Node, int>)Get(Builder, "_position");
            for (int i = 0; i < Join.Nodes.Count; i++) positions[Join.Nodes[i]] = i;
        }
    }

    private sealed record ReceiverValue(int Arm);
    private sealed class Machine(Fixture fixture, int chosen, HVar result, bool throws = false)
    {
        public readonly Dictionary<HVar, object?> Values = new() { [fixture.Which] = chosen, [fixture.Receiver] = new ReceiverValue(chosen) };
        public readonly List<(int Method, int Receiver, object? Argument)> Calls = [];
        private object? Eval(HExpr expression) => expression switch
        {
            HConst c => c.Value,
            HLocal l => Values[l.Variable],
            HArg { Index: 99 } => 37,
            HTypeExpr { Op: HTypeOp.CastClass, Operand: { } operand } cast => Cast(cast, Eval(operand)),
            HCompare { Op: HCompareOp.Eq } compare => Equals(Eval(compare.Left), Eval(compare.Right)),
            HCall call => Call(call),
            _ => throw new NotSupportedException(expression.GetType().Name)
        };
        private static object? Cast(HTypeExpr cast, object? value)
        {
            if (value is not ReceiverValue receiver || cast.Target.Definition?.Name != "Receiver" + receiver.Arm)
                throw new InvalidCastException("lowering selected a receiver from a different native edge");
            return value;
        }
        private object? Call(HCall call)
        {
            var receiver = (ReceiverValue)Eval(call.This!)!;
            object? argument = call.Arguments.Length == 0 ? null : Eval(call.Arguments[0]);
            Calls.Add((call.Method.Index, receiver.Arm, argument));
            if (throws) throw new ApplicationException("selected native call threw");
            return call.Method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.String }
                ? call.Method.Name + "@" + receiver.Arm
                : 100 + call.Method.Index + (argument is int number ? number : 0);
        }
        public object? Run()
        {
            HBlock block = fixture.Hir.Blocks[0];
            for (int fuel = 0; fuel < 20; fuel++)
            {
                HBlock? next = null;
                foreach (HStmt statement in block.Statements)
                {
                    switch (statement)
                    {
                        case HAssign { Target: HLocal target } assign:
                            Values[target.Variable] = Eval(assign.Value); break;
                        case HJump jump: next = jump.Target; break;
                        case HBranch branch: next = (bool)Eval(branch.Condition)! ? branch.WhenTrue : branch.WhenFalse; break;
                        case HSwitch sw:
                            int which = Convert.ToInt32(Eval(sw.Value));
                            next = which < sw.Targets.Length ? sw.Targets[which] : sw.Default; break;
                        case HEval eval: Eval(eval.Expression); break;
                        default: throw new NotSupportedException(statement.GetType().Name);
                    }
                }
                if (next == null) return Values[result];
                block = next;
            }
            throw new InvalidOperationException("lowered CFG did not terminate");
        }
    }

    private static void CorrelatedPaths()
    {
        var f = new Fixture();
        Check(f.Proves(), "two correlated virtual paths with a string result prove");
        HVar result = f.Lower();
        for (int i = 0; i < 2; i++)
        {
            var vm = new Machine(f, i, result);
            Check(Equals(vm.Run(), f.Methods[i].Name + "@" + i), "selected string result survives the join");
            Check(vm.Calls.Count == 1 && vm.Calls[0].Method == i && vm.Calls[0].Receiver == i,
                "one call uses the exact receiver belonging to that target");
        }
        Check(f.Hir.Blocks.All(b => b.Scope == f.Join.Scope), "all synthetic blocks preserve the exception scope");
        Check(!f.Builder.ChosenCalls.ContainsKey(f.Call), "different callees do not publish a single-callee ABI fact");
        Check(!((IDictionary)Get(f.Builder, "ProvenIndirectCalls")).Contains(f.Call), "no single-target proof is fabricated");
    }

    private static void ResultFlow()
    {
        var f = new Fixture(3, Il2CppTypeEnum.I4, argument: true);
        Check(f.Proves(), "three correlated integer-result paths with arguments prove");
        HVar result = f.Lower();
        Check(f.Hir.Blocks[0].Statements.Single() is HSwitch, "three-way dispatch retains distinct arms");
        for (int i = 0; i < 3; i++)
        {
            var vm = new Machine(f, i, result);
            object? actual = vm.Run();
            Check(Equals(actual, 137 + i), "the selected integer result and argument are preserved");
            Check(vm.Calls.Count == 1 && Equals(vm.Calls[0].Argument, 37), "argument use does not duplicate a call");
            Check(Equals(vm.Values[result], actual), "repeated consumers read one stored result");
        }
        Check(f.Hir.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
            .Count(a => a.Target is HLocal local && ReferenceEquals(local.Variable, result)) == 3,
            "every dispatch arm initializes the same join result exactly once");
    }

    private static void Exceptions()
    {
        var f = new Fixture();
        HVar result = f.Lower();
        foreach (int arm in new[] { 0, 1 })
        {
            var vm = new Machine(f, arm, result, throws: true);
            bool threw = false;
            try { vm.Run(); } catch (ApplicationException) { threw = true; }
            Check(threw, "the original selected call exception escapes the arm");
            Check(vm.Calls.Count == 1 && vm.Calls[0].Method == arm, "throwing dispatch does not call another arm");
            Check(!vm.Values.ContainsKey(result), "throwing dispatch cannot reach or initialize the result join");
        }
    }

    private static void RejectUnsafe()
    {
        void Reject(Action<Fixture> change, string why)
        {
            var f = new Fixture(); change(f);
            Check(!f.Proves(), why);
        }
        Reject(f => Array.Reverse(f.ReceiverPhi.In), "crossed receiver and target edges reject");
        Reject(f => Array.Reverse(f.DescriptorPhi.In), "crossed MethodInfo and target edges reject");
        Reject(f => Set(f.Meanings[f.Descriptors[0]]!, "Slot", 1), "a different hidden virtual slot rejects");
        Reject(f => f.ReceiverPhi.Block = f.Entry, "an unrelated receiver merge rejects");
        Reject(f => f.DescriptorPhi.In = [f.Descriptors[0]], "incomplete MethodInfo paths reject");
        Reject(f => f.TargetPhi.In = [f.Targets[0]], "incomplete target paths reject");
        Reject(f => ((CallInfo)f.Call.Aux!).Slots[2] = new(ArgSlotKind.IntReg, 0), "duplicate ABI input slots reject");
        Reject(f => ((CallInfo)f.Call.Aux!).NoReturn = true, "a nonreturning native call cannot create a result join");
        Reject(f => f.Methods[1].ReturnType = f.Sigs.Primitive(Il2CppTypeEnum.I4), "different return signatures reject");
        Reject(f =>
        {
            f.Add(f.Join, Op.Add, VT.I64, f.TargetPhi, f.TargetPhi); f.RefreshUses();
        }, "a code pointer used as data cannot become a selector");
        Reject(f =>
        {
            Node extra = f.Function.NewNode(Op.Proj, VT.I64, f.Join, f.Call); extra.Imm = CallResult.IntReturn2;
            f.Join.Nodes.Insert(2, extra);
            f.Join.Nodes[^1].In = [f.Result, extra]; f.RefreshUses();
        }, "a second used native return register rejects");
        Check(!new Fixture(returned: Il2CppTypeEnum.R8).Proves(), "split floating return remains outside scalar proof");
        var byref = new Fixture();
        foreach (var method in byref.Methods) method.ReturnType = byref.Sigs.ByRef(byref.Sigs.Primitive(Il2CppTypeEnum.I4));
        Check(!byref.Proves(), "managed byref result is not treated as a value result");
    }
}
