using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

internal static class Program
{
    private static int _checks, _positive, _negative, _lifts, _runtime;
    private const string Lost = "a value kept in a callee-saved register is used after a caught exception";

    private static void Main(string[] args)
    {
        if (args.Contains("--interface-transport-only")) { InterfaceTransportCases.Run(); return; }
        if (args.Contains("--v18-frame-landing-prefix-only")) { FrameLandingPrefixCases.Run(); return; }
        foreach (var variant in new[] { (Register: (byte)23, Root: 0x1000UL, Split: false),
                     (Register: (byte)24, Root: 0x4000UL, Split: true), (Register: (byte)27, Root: 0x8000UL, Split: false) })
        {
            var fixture = new NativeCase(variant.Register, variant.Root, variant.Split);
            var result = fixture.Pipeline(function =>
            {
                object cell = Cell(function, fixture.Register);
                Check(Current(cell, out string why), "actual full LiftCore seals exact per-throw state: " + why);
                Node address = Field<Node>(cell, "Address"), read = Property<Node>(cell, "Read");
                Check(address.Op == Op.Idiom && address.Imm == (long)IdiomKind.ExceptionScalarAddress &&
                    read.Op == Op.Load && read.Type == VT.I32 && ReferenceEquals(read.In.Single(), address),
                    "private state is an explicit non-frame identity with one low-word landing read");
                Node[] stores = Captures(function, cell);
                Check(stores.Length == fixture.Calls.Length + 1 && stores.All(s => s.Aux == null),
                    "all seven throwing calls have independent captures without HandlerSave deletion permission");
                Check(stores.Select(s => s.Addr).ToHashSet().SetEquals(fixture.Calls.Append(fixture.Cold)),
                    "capture PCs exactly match all original protected calls including the explicit null throw");
                Check(!function.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead && n.Op == Op.Idiom &&
                    n.Imm == (long)IdiomKind.LostRegister && n.Aux is int r && r == fixture.Register),
                    "the registered scalar gets the proved landing value, not an unused extra witness");
            });
            if (result.Body.Problems.Count != 0) Console.WriteLine(HirPrinter.Print(result.Body));
            Check(result.Body.Problems.Count == 0, "complete pipeline has no recovery diagnostic: " + string.Join(";", result.Body.Problems));
            Check(result.Body.TryRegions.Count == 1, "full HIR retains the original exception region");
            Check(Current(Cell(result.Lifted.Function, fixture.Register), out string current),
                "certificate survives the actual production pass order: " + current);
            Check(result.Body.Blocks.SelectMany(b => b.Statements).Count(s => s.Address == fixture.Cold && s is HThrow) == 1,
                "the original null-throw statement remains at its original PC");
            Check(result.Body.FrameTypes.Count == 0, "private exception state never invents a physical stack slot");
            _runtime += Emitted.Verify(fixture, result.Body);
            _lifts += fixture.FullLifts; _positive++;
        }

        NativeBoundary("full-width handler consumer", f => f.Image.Put(f.Result, NativeCase.Move(0, f.Register, true)));
        NativeBoundary("high-bit handler test", f =>
        {
            ulong target = f.Result + 12;
            f.Image.Put(f.Result, 0xB6080000u | ((uint)((target - f.Result) >> 2) & 0x3fff) << 5 | f.Register);
            f.Image.Put(f.Result + 4, NativeCase.Move(0, f.Register, false)); f.Image.Put(f.Result + 8, 0xD65F03C0u);
            f.Image.Put(target, NativeCase.Constant(0, 0)); f.Image.Put(target + 4, 0xD65F03C0u);
        });
        NativeBoundary("exception-object prefix is not a scalar source", f =>
            f.Image.Put(f.Pads[0], NativeCase.Move(f.Register, 0, false)));
        NativeBoundary("secondary memory effect retained", f => f.Image.Put(f.Pads[0], NativeCase.Store(f.Register, 19)),
            plannerRefusal: true);
        NativeBoundary("secondary call effect retained", f => f.Image.Put(f.Pads[0], NativeCase.Branch(f.Pads[0], f.WorkTarget, true)),
            plannerRefusal: true, retainedSecondaryCall: true);
        NativeBoundary("secondary end-catch retained", f => f.Image.Put(f.Pads[0], NativeCase.Branch(f.Pads[0], f.EndCatch, true)),
            plannerRefusal: true);
        NativeBoundary("wrong catch selector is not a shared scalar region", f =>
        {
            int index = f.Table.CallSites.FindIndex(s => s.Start == f.Calls[1]);
            f.Table.CallSites[index] = new(f.Calls[1], f.Calls[1] + 4, f.Pads[0], 1, 2);
        }, plannerRefusal: true);
        NativeBoundary("overlapping throw ownership", f =>
            f.Table.CallSites.Add(new(f.Calls[0], f.Calls[0] + 4, f.Pad, 1, 1)), allowPlannerRefusal: true);
        HirBoundary("unbound incoming register stays unknown", f => f.Image.Put(f.Root + 8, NativeCase.Move(f.Register, 6, false)));
        HirBoundary("reference receiver cannot become a low-word scalar", f => f.Image.Put(f.Root + 8, NativeCase.Move(f.Register, 0, true)));

        Changed("native bytes", (f, _, _) => f.Image.Put(f.Root + 8, NativeCase.Load(f.Register, 20)));
        Changed("native function limit", (f, _, _) => f.Code.Limit += 4);
        Changed("original LSDA pad", (f, _, _) =>
        {
            int index = f.Table.CallSites.FindIndex(s => s.Start == f.Calls[0]);
            f.Table.CallSites[index] = new(f.Calls[0], f.Calls[0] + 4, f.Pads[0], 1, 1);
        });
        Changed("catch region identity", (_, fn, _) => fn.TryRegions[0].Funclet += 4);
        Changed("final call target", (_, fn, cell) =>
            ((CallInfo)CallAfter(fn, Captures(fn, cell)[0]).Aux!).Target += 4);
        Changed("capture moved after its throwing call", (_, fn, cell) =>
        {
            Node store = Captures(fn, cell)[0], call = CallAfter(fn, store);
            Block block = store.Block!; block.Nodes.Remove(store); block.Nodes.Insert(block.Nodes.IndexOf(call) + 1, store);
        });
        Changed("capture scalar changed", (_, fn, cell) =>
        {
            Node store = Captures(fn, cell)[0];
            Node other = fn.NewNode(Op.Const, VT.I32, null); other.Imm = 1234; store.In[1] = other;
        });
        Changed("private address substituted", (_, fn, cell) =>
        {
            Node store = Captures(fn, cell)[0], old = store.In[0];
            Node copy = fn.NewNode(old.Op, old.Type, null); copy.Imm = old.Imm; copy.Aux = old.Aux;
            store.In[0] = copy;
        });
        Changed("additional same-scope throwing call", (f, fn, cell) =>
        {
            Node store = Captures(fn, cell)[0], original = CallAfter(fn, store);
            Node call = fn.NewNode(Op.Call, VT.None, store.Block, original.In);
            call.Addr = f.Calls[0] + 1; call.Aux = new CallInfo { Target = f.WorkTarget, Slots = [.. ((CallInfo)original.Aux!).Slots] };
            store.Block!.Nodes.Insert(store.Block.Nodes.IndexOf(store), call);
        });
        Changed("private address escapes through a call", (_, fn, cell) =>
        {
            Node store = Captures(fn, cell)[0], call = CallAfter(fn, store);
            call.In = call.In.Append(Field<Node>(cell, "Address")).ToArray();
        });
        Changed("dead call replaced by a throwing instruction", (_, fn, cell) =>
        {
            Node store = Captures(fn, cell)[0], call = CallAfter(fn, store);
            call.Dead = true;
            Node replacement = fn.NewNode(Op.Call, VT.None, call.Block, call.In);
            replacement.Addr = call.Addr; replacement.Aux = call.Aux;
            call.Block!.Nodes.Insert(call.Block.Nodes.IndexOf(call) + 1, replacement);
        });
        Changed("dead is not a no-throw contract", (_, fn, cell) =>
            CallAfter(fn, Captures(fn, cell)[0]).Dead = true);
        Changed("load moved past an original effect", (_, fn, cell) =>
        {
            Node load = NativeLoads(cell).Single(), firstStore = Captures(fn, cell).OrderBy(s => s.Addr).First();
            Node call = CallAfter(fn, firstStore);
            load.Block!.Nodes.Remove(load); load.Block = call.Block;
            call.Block!.Nodes.Insert(call.Block.Nodes.IndexOf(call) + 1, load);
        });
        Changed("load moved past a new memory write", (_, fn, cell) =>
        {
            Node load = NativeLoads(cell).Single(); Block block = load.Block!;
            Node value = fn.NewNode(Op.Const, VT.I32, null); value.Imm = 999;
            Node store = fn.NewNode(Op.Store, VT.None, block, load.In[0], value); store.Addr = load.Addr;
            block.Nodes.Insert(block.Nodes.IndexOf(load), store);
        });
        Changed("nested scope identity", (_, fn, _) => fn.TryRegions[0].Outer = 1);
        Changed("landing scope changed", (_, _, cell) => Property<Node>(cell, "Read").Block!.Scope = -1);

        FrameLandingPrefixCases.Run();
        Console.WriteLine($"EXCEPTION_SCALAR_STATE_PASS positive={_positive} negative={_negative} full_lifts={_lifts} runtime={_runtime} checks={_checks}");
    }

    private static void NativeBoundary(string name, Action<NativeCase> change,
        bool plannerRefusal = false, bool allowPlannerRefusal = false, bool retainedSecondaryCall = false)
    {
        var fixture = new NativeCase(); change(fixture);
        Function? function = fixture.Lift(); _lifts += fixture.FullLifts;
        if (retainedSecondaryCall && function != null)
        {
            object? cell = Cells(function).FirstOrDefault(c => Field<int>(c, "Register") == fixture.Register);
            bool refused = cell == null || !Current(cell, out _);
            bool held = cell != null || function.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead && n.Op == Op.Idiom &&
                n.Imm == (long)IdiomKind.LostRegister && n.Aux is int r && r == fixture.Register);
            ulong pc = fixture.Pads[0];
            Node[] effects = function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead &&
                n.Op == Op.Call && n.Addr == pc && n.Aux is CallInfo info && info.Target == fixture.WorkTarget).ToArray();
            Node? protectedCall = function.Blocks.SelectMany(b => b.Nodes).SingleOrDefault(n =>
                !n.Dead && n.Op == Op.Call && n.Addr == fixture.Calls[1]);
            var reachable = new HashSet<Block>();
            var pending = new Stack<Block>(); pending.Push(function.Entry);
            while (pending.TryPop(out Block? block))
                if (reachable.Add(block)) foreach (Block next in block.Succs) pending.Push(next);
            bool retained = fixture.Image.U32(pc) == NativeCase.Branch(pc, fixture.WorkTarget, true) &&
                effects.Length == 1 && effects[0].Block is { } handler && reachable.Contains(handler) &&
                protectedCall?.Block is { Scope: >= 0 } body && (body.Scope & 1) == 0 &&
                handler.Scope == body.Scope + 1;
            if (!refused || !held || !retained) BoundaryEvidence(name, fixture, function);
            Check(refused && held && retained,
                name + ": original PC/target effect must remain reachable in its handler and scalar proof must refuse");
        }
        else if (plannerRefusal || function == null && allowPlannerRefusal)
        {
            bool refused = function == null && !string.IsNullOrWhiteSpace(fixture.LiftFailure);
            if (!refused) BoundaryEvidence(name, fixture, function);
            Check(refused, name + ": native planner explicitly refuses");
        }
        else
        {
            Check(function != null, name + ": complete native graph remains available: " + fixture.LiftFailure);
            object? cell = Cells(function!).FirstOrDefault(c => Field<int>(c, "Register") == fixture.Register);
            Check(cell == null || !Current(cell, out _), name + ": scalar exception proof stays refused");
            Check(function!.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead && n.Op == Op.Idiom &&
                n.Imm == (long)IdiomKind.LostRegister && n.Aux is int r && r == fixture.Register) || cell != null,
                name + ": the unresolved original register remains represented");
        }
        _negative++;
    }

    private static void BoundaryEvidence(string name, NativeCase fixture, Function? function)
    {
        Console.WriteLine("EXCEPTION_SCALAR_BOUNDARY_EVIDENCE " + System.Text.Json.JsonSerializer.Serialize(new
        {
            name, planner_failure = fixture.LiftFailure, function_returned = function != null,
            native_prefix_pc = $"0x{fixture.Pads[0]:X}", native_prefix_word = $"{fixture.Image.U32(fixture.Pads[0]):X8}",
            expected_call_target = $"0x{fixture.WorkTarget:X}", original_call = $"0x{fixture.Calls[1]:X}",
            problems = function?.Problems.ToArray(),
            regions = function?.TryRegions.Select(r => new { r.Index, r.Outer, funclet = $"0x{r.Funclet:X}" }).ToArray(),
            blocks = function?.Blocks.Select(b => new
            {
                b.Id, b.Scope, start = $"0x{b.Start:X}", end = $"0x{b.End:X}",
                predecessors = b.Preds.Select(p => p.Id).ToArray(), successors = b.Succs.Select(s => s.Id).ToArray(),
                calls = b.Nodes.Where(n => !n.Dead && n.Op is Op.Call or Op.TailCall).Select(n => new
                { pc = $"0x{n.Addr:X}", op = n.Op.ToString(), target = n.Aux is CallInfo info ? $"0x{info.Target:X}" : null }).ToArray(),
                lost = b.Nodes.Where(n => !n.Dead && n.Op == Op.Idiom && n.Imm == (long)IdiomKind.LostRegister)
                    .Select(n => n.Aux).ToArray()
            }).ToArray(),
            cells = function == null ? null : Cells(function).Select(cell =>
            {
                bool current = Current(cell, out string why);
                return new { register = Field<int>(cell, "Register"), current, why };
            }).ToArray()
        }));
    }

    private static void HirBoundary(string name, Action<NativeCase> change)
    {
        var fixture = new NativeCase(); change(fixture);
        var result = fixture.Pipeline(); _lifts += fixture.FullLifts;
        Check(result.Body.Problems.Contains(Lost), name + ": typed production HIR retains the original LostRegister diagnostic");
        _negative++;
    }

    private static void Changed(string name, Action<NativeCase, Function, object> change)
    {
        var fixture = new NativeCase();
        Function function = fixture.Lift() ?? throw new InvalidOperationException("baseline refused: " + fixture.LiftFailure);
        _lifts += fixture.FullLifts;
        object cell = Cell(function, fixture.Register);
        Check(Current(cell, out string before), name + ": baseline really sealed before mutation: " + before);
        change(fixture, function, cell);
        Check(!Current(cell, out _), name + ": changed real production certificate cannot be consumed");
        _negative++;
    }

    private static Node CallAfter(Function function, Node store) => function.Blocks.SelectMany(b => b.Nodes)
        .Single(n => !n.Dead && n.Op == Op.Call && n.Addr == store.Addr);
    private static object[] Cells(Function function) => function.Blocks.SelectMany(b => b.Nodes)
        .SelectMany(n => n.In).Select(n => n.Aux).Where(a => a?.GetType().FullName == "Rewind.Analysis.Ir.ExceptionScalarState")
        .Cast<object>().Distinct().ToArray();
    private static object Cell(Function function, int register) => Cells(function).Single(c => Field<int>(c, "Register") == register);
    private static Node[] Captures(Function function, object cell) => function.Blocks.SelectMany(b => b.Nodes)
        .Where(n => !n.Dead && n.Op == Op.Store && n.In.Length == 2 && ReferenceEquals(n.In[0], Field<Node>(cell, "Address"))).ToArray();
    private static IEnumerable<Node> NativeLoads(object cell) => Property<IEnumerable<Node>>(cell, "NativeLoads");
    private static T Field<T>(object value, string name) => (T)value.GetType().GetField(name, NativeCase.Hidden)!.GetValue(value)!;
    private static T Property<T>(object value, string name) => (T)value.GetType().GetProperty(name, NativeCase.Hidden)!.GetValue(value)!;
    private static bool Current(object cell, out string reason)
    {
        object?[] args = [null];
        bool current = (bool)cell.GetType().GetMethod("Current", NativeCase.Hidden)!.Invoke(cell, args)!;
        reason = (string?)args[0] ?? "unknown"; return current;
    }
    internal static void Check(bool condition, string message)
    { _checks++; if (!condition) throw new InvalidOperationException(message); }
}
