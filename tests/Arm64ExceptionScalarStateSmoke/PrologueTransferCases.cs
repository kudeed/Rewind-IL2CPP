using System.Collections;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class PrologueTransferCases
{
    private const BindingFlags HiddenStatic = BindingFlags.Static | BindingFlags.NonPublic;
    private const string Lost = "a value kept in a callee-saved register is used after a caught exception";
    private static int _checks, _positive, _negative, _lifts, _runtime;

    internal static void Run()
    {
        Case? original = null, framed = null;
        foreach (bool allocatedFrame in new[] { false, true })
        foreach (int stores in new[] { 2, 4 })
        {
            var fixture = new Case(stores, allocatedFrame);
            fixture.Lift();
            fixture.CheckMoved("after single production Lift");
            HMethod body = fixture.Finish();
            fixture.CheckMoved("after complete BuildCore");
            if (body.Problems.Count != 0) Console.WriteLine(HirPrinter.Print(body));
            Check(body.Problems.Count == 0 && body.TryRegions.Count == 1 &&
                !HirPrinter.Print(body).Contains("__undefined"),
                stores + " original stack words: final catch consumes its actual scalar state");
            Check(!fixture.Function.Blocks.Contains(fixture.Gate) &&
                !ReferenceEquals(fixture.Gate, fixture.Branch.Block),
                "the real normalizer merges the original gate into its same-scope predecessor");
            // The unchanged original native oracle checks all six work calls,
            // four pad constants, the explicit null throw, and normal return.
            _runtime += Emitted.Verify(fixture.Native, body);
            _lifts += fixture.Native.FullLifts; _positive++;
            if (allocatedFrame) framed ??= fixture; else original ??= fixture;
        }

        Case c = original!;
        Changed(c, "same object address offset changed", f =>
        {
            Node address = f.PrefixStores.Last().In[0];
            Check(address.Op == Op.Add && address.In[1].IsConst, "actual later stack word has an offset node");
            Node offset = address.In[1]; long old = offset.Imm; offset.Imm += 8;
            return () => offset.Imm = old;
        });
        Changed(c, "original stack source changed", f =>
        {
            Node store = f.PrefixStores[0], old = store.In[1];
            Node value = f.Function.NewNode(Op.Const, old.Type, null); value.Imm = 3; store.In[1] = value;
            return () => store.In[1] = old;
        });
        Changed(c, "fresh equal store input container", f =>
        { Node store = f.PrefixStores[0]; Node[] old = store.In; store.In = [.. old]; return () => store.In = old; });
        Changed(c, "original store PC changed", f =>
        { Node store = f.PrefixStores[0]; ulong old = store.Addr; store.Addr += 4; return () => store.Addr = old; });
        Changed(c, "moved memory effect omitted", f =>
        {
            Node store = f.PrefixStores[0]; Block block = store.Block!; int at = block.Nodes.IndexOf(store);
            block.Nodes.RemoveAt(at); return () => block.Nodes.Insert(at, store);
        });
        Changed(c, "two original stack writes exchanged", f =>
        {
            Node first = f.PrefixStores[0], second = f.PrefixStores[1]; Block block = first.Block!;
            int a = block.Nodes.IndexOf(first), b = block.Nodes.IndexOf(second);
            Check(ReferenceEquals(second.Block, block) && a >= 0 && b > a,
                "the two original stores have their native effect order before mutation");
            block.Nodes[a] = second; block.Nodes[b] = first;
            return () => { block.Nodes[a] = first; block.Nodes[b] = second; };
        });
        Changed(c, "extra memory write before the gate", f =>
        {
            Block gate = f.Branch.Block!; Node store = f.PrefixStores[0];
            Node extra = f.Function.NewNode(Op.Store, VT.None, gate, store.In); extra.Addr = store.Addr;
            gate.Nodes.Insert(gate.Nodes.IndexOf(f.Branch), extra); return () => gate.Nodes.Remove(extra);
        });
        Changed(c, "extra call before the gate", f =>
        {
            Block gate = f.Branch.Block!;
            Node call = f.Function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Call && n.Addr == f.Native.Calls[0]);
            Node extra = f.Function.NewNode(Op.Call, VT.None, gate, call.In); extra.Aux = call.Aux; extra.Addr = call.Addr;
            gate.Nodes.Insert(gate.Nodes.IndexOf(f.Branch), extra); return () => gate.Nodes.Remove(extra);
        });
        Changed(c, "additional path enters the body without the prefix", f =>
        {
            Block body = f.Load.Block!;
            var other = new Block { Id = f.Function.Blocks.Count, Start = body.Start, End = body.Start, Scope = f.GateScope };
            Node jump = f.Function.NewNode(Op.Jump, VT.None, other); other.Nodes.Add(jump);
            other.Succs.Add(body); body.Preds.Add(other); f.Function.Blocks.Add(other);
            return () => { f.Function.Blocks.Remove(other); body.Preds.Remove(other); };
        });
        Changed(c, "gate exception scope changed", f =>
        { Block gate = f.Branch.Block!; int old = gate.Scope; gate.Scope = 0; return () => gate.Scope = old; });
        Changed(c, "handler entry changed", f =>
        { Block gate = f.Branch.Block!; Block old = gate.Succs[0]; gate.Succs[0] = f.Load.Block!; return () => gate.Succs[0] = old; });
        Changed(c, "native load moved after the first throwing call", f =>
        {
            Node call = f.Function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Call && n.Addr == f.Native.Calls[0]);
            Block from = f.Load.Block!, to = call.Block!; int old = from.Nodes.IndexOf(f.Load);
            from.Nodes.Remove(f.Load); f.Load.Block = to; to.Nodes.Insert(to.Nodes.IndexOf(call) + 1, f.Load);
            return () => { to.Nodes.Remove(f.Load); f.Load.Block = from; from.Nodes.Insert(old, f.Load); };
        });
        Changed(c, "fresh gate branch cannot replace its original anchor", f =>
        {
            Block gate = f.Branch.Block!; int at = gate.Nodes.IndexOf(f.Branch);
            Node other = f.Function.NewNode(f.Branch.Op, f.Branch.Type, gate, f.Branch.In); other.Addr = f.Branch.Addr;
            gate.Nodes[at] = other; return () => gate.Nodes[at] = f.Branch;
        });

        Case e = framed!;
        Changed(e, "external address has another pointer root", f =>
        {
            Node address = f.EntryStackAddress!, old = address.In[0];
            Node other = f.Function.Params.Values.First(n => !ReferenceEquals(n, old) && n.Type == VT.I64);
            address.In[0] = other; return () => address.In[0] = old;
        });
        Changed(e, "external stack offset changed", f =>
        { Node offset = f.EntryStackAddress!.In[1]; long old = offset.Imm; offset.Imm += 16; return () => offset.Imm = old; });
        Changed(e, "external address input container replaced", f =>
        { Node address = f.EntryStackAddress!; Node[] old = address.In; address.In = [.. old]; return () => address.In = old; });
        Changed(e, "entry stack definition moved after an actual memory effect", f =>
        {
            Node address = f.EntryStackAddress!; Block entry = address.Block!; int old = entry.Nodes.IndexOf(address);
            entry.Nodes.Remove(address); entry.Nodes.Insert(entry.Nodes.IndexOf(f.PrefixStores[0]) + 1, address);
            return () => { entry.Nodes.Remove(address); entry.Nodes.Insert(old, address); };
        });
        Changed(e, "original function entry gains a predecessor", f =>
        {
            Block entry = f.EntryStackAddress!.Block!;
            var other = new Block { Id = f.Function.Blocks.Count, Start = entry.Start, End = entry.Start, Scope = -1 };
            other.Nodes.Add(f.Function.NewNode(Op.Jump, VT.None, other));
            other.Succs.Add(entry); entry.Preds.Add(other); f.Function.Blocks.Add(other);
            return () => { f.Function.Blocks.Remove(other); entry.Preds.Remove(other); };
        });
        Changed(e, "unlisted native-style incoming edge cannot bypass entry ownership", f =>
        {
            Block entry = f.EntryStackAddress!.Block!, from = f.Load.Block!;
            from.Succs.Add(entry); return () => from.Succs.RemoveAt(from.Succs.Count - 1);
        });
        Changed(e, "external definition crosses into the protected scope", f =>
        {
            Node address = f.EntryStackAddress!; Block from = address.Block!, to = f.Load.Block!;
            int old = from.Nodes.IndexOf(address); from.Nodes.Remove(address); to.Nodes.Insert(0, address); address.Block = to;
            return () => { to.Nodes.Remove(address); address.Block = from; from.Nodes.Insert(old, address); };
        });
        Changed(e, "entry definition belongs to an exception handler", f =>
        { Block entry = f.EntryStackAddress!.Block!; int old = entry.Scope; entry.Scope = 1; return () => entry.Scope = old; });

        PrepareEntryBoundaries();

        foreach (bool partial in new[] { false, true })
        {
            var fixture = new Case(4);
            fixture.Lift(f =>
            {
                Node[] prefix = partial ? f.Prefix.Take(Array.IndexOf(f.Prefix, f.PrefixStores[0]) + 1).ToArray() : f.Prefix;
                Move(prefix, f.Gate, f.Load.Block!);
            });
            bool current = Current(fixture.State, out string why);
            Check(!current, (partial ? "partial" : "complete") + " unrecorded physical move remains refused: " + why);
            HMethod body = fixture.Finish();
            Check(body.Problems.Contains(Lost) && HirPrinter.Print(body).Contains("__undefined"),
                "unrecorded move reaches the real final catch as held, not an accepted scalar local");
            _lifts += fixture.Native.FullLifts; _negative++;
        }

        AtomicPublication();
        AtomicPublication(allocatedFrame: true);
        Console.WriteLine($"EXCEPTION_SCALAR_PROLOGUE_TRANSFER_PASS positive={_positive} negative={_negative} " +
            $"full_lifts={_lifts} runtime={_runtime} checks={_checks}; original_game_recovery_credit=0");
    }

    private static void Changed(Case fixture, string name, Func<Case, Action> change)
    {
        Check(Current(fixture.State, out _), name + ": genuine completed prefix certificate is current before mutation");
        Action restore = change(fixture);
        try { Check(!Current(fixture.State, out _), name + ": final Current refuses the changed dependency"); }
        finally { restore(); }
        Check(Current(fixture.State, out _), name + ": restoring original objects restores the same certificate");
        _negative++;
    }

    private static void AtomicPublication(bool allocatedFrame = false)
    {
        var fixture = new Case(2, allocatedFrame);
        Function fn = fixture.Native.Lift() ?? throw new InvalidOperationException(fixture.Native.LiftFailure);
        fixture.RecordOriginal(fn);
        MethodInfo prepare = fixture.State.GetType().GetMethod("PreparePrologueTransfer", HiddenStatic)!;
        object? transaction = prepare.Invoke(null, [fn, fixture.Gate, fixture.Load.Block!, fixture.Prefix]);
        Check(transaction != null, "real sealed prefix prepares an actual transfer transaction");
        Move(fixture.Prefix, fixture.Gate, fixture.Load.Block!);
        Node store = fixture.PrefixStores[0];
        Node extra = fn.NewNode(Op.Store, VT.None, fixture.Gate, store.In); extra.Addr = store.Addr;
        fixture.Gate.Nodes.Insert(fixture.Gate.Nodes.IndexOf(fixture.Branch), extra);
        bool committed = (bool)transaction!.GetType().GetMethod("Commit", NativeCase.Hidden)!.Invoke(transaction, null)!;
        Check(!committed, "an unexpected extra effect aborts publication after the physical move");
        fixture.Gate.Nodes.Remove(extra);
        var orders = (IEnumerable)transaction!.GetType().GetField("_orders", NativeCase.Hidden)!.GetValue(transaction)!;
        Check(orders.Cast<object>().All(order => ((ICollection)order.GetType()
                .GetField("_prologueTransfers", NativeCase.Hidden)!.GetValue(order)!).Count == 0),
            "failed commit publishes no partial load-order certificate");
        Check(!Current(fixture.State, out _), "removing the later fault cannot invent an unpublished transfer");
        _lifts += fixture.Native.FullLifts; _negative++;
    }

    private static void PrepareEntryBoundaries()
    {
        // These are the actual sealed native graph and original transaction
        // entry point, before any certificate is published. They distinguish
        // initial admissibility from the separate post-capture mutations.
        var fixture = new Case(4, allocatedFrame: true);
        Function fn = fixture.Native.Lift() ?? throw new InvalidOperationException(fixture.Native.LiftFailure);
        fixture.RecordOriginal(fn);
        Node address = fixture.EntryStackAddress!; Block entry = address.Block!;
        MethodInfo prepare = fixture.State.GetType().GetMethod("PreparePrologueTransfer", HiddenStatic)!;
        object? Prepare() => prepare.Invoke(null, [fn, fixture.Gate, fixture.Load.Block!, fixture.Prefix]);
        Check(Prepare() != null, "original SUB SP definition prepares before any adverse graph mutation");
        void Refuse(string name, Func<Action> change)
        {
            Action restore = change();
            try { Check(Prepare() == null, name + ": preparation rejects and publishes no transaction"); }
            finally { restore(); }
            Check(Prepare() != null, name + ": original entry proof is restorable without changing the scalar witness");
            _negative++;
        }
        Refuse("external Add not rooted at original SP", () =>
        {
            Node old = address.In[0]; address.In[0] = fn.Params.Values.First(n => !ReferenceEquals(n, old) && n.Type == VT.I64);
            return () => address.In[0] = old;
        });
        Refuse("external definition follows an effect", () =>
        {
            Node store = fixture.PrefixStores[0];
            Node extra = fn.NewNode(Op.Store, VT.None, entry, fn.Params[fn.Regs.StackPointer], store.In[1]);
            extra.Addr = store.Addr; entry.Nodes.Insert(entry.Nodes.IndexOf(address), extra);
            return () => entry.Nodes.Remove(extra);
        });
        Refuse("entry has an ordinary incoming edge", () =>
        {
            Block from = fixture.Load.Block!; from.Succs.Add(entry); entry.Preds.Add(from);
            return () => { from.Succs.RemoveAt(from.Succs.Count - 1); entry.Preds.Remove(from); };
        });
        Refuse("external definition is in an exception scope", () =>
        { int old = entry.Scope; entry.Scope = 1; return () => entry.Scope = old; });
        _lifts += fixture.Native.FullLifts;
    }

    private static void Move(IEnumerable<Node> prefix, Block gate, Block body)
    {
        int at = gate.Nodes.Count - 1;
        foreach (Node node in prefix) { body.Nodes.Remove(node); node.Block = gate; gate.Nodes.Insert(at++, node); }
    }

    private sealed class Case
    {
        internal readonly NativeCase Native;
        private readonly MethodPipeline _pipeline;
        private readonly int _words;
        private readonly bool _allocatedFrame;
        internal readonly ulong StatePc;
        internal LiftedMethod? Lifted;
        internal Function Function => Lifted?.Function ?? Native.Actual!;
        internal object State = null!;
        internal Node Load = null!, Branch = null!, Entry = null!;
        internal Node? EntryStackAddress;
        internal Block Gate = null!;
        internal int GateScope;
        internal Node[] Prefix = [], PrefixStores = [];
        private Action<Case>? _beforePasses;

        internal Case(int words, bool allocatedFrame = false)
        {
            _words = words; _allocatedFrame = allocatedFrame;
            Native = new NativeCase(register: words == 2 ? (byte)23 : (byte)24);
            TypeSig word = Native.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            Native.Work.Parameters = [.. Native.Work.Parameters, .. Enumerable.Range(0, words)
                .Select(i => new ParamDef { Position = 3 + i, Name = "stackWord" + i, Type = Native.Model.Sigs.ByRef(word) })];
            // These declared ref arguments keep each original native stack
            // word observable to the same effectful calls. No fake frame or
            // known-phi type is injected into the lifted graph.
            if (allocatedFrame)
            {
                Native.Image.Put(Native.Root, 0xD10203FFu); // SUB SP,SP,#128, before all memory effects
                Native.Image.Put(Native.Root + 4, NativeCase.Move(19, 0, true));
                Native.Image.Put(Native.Root + 8, NativeCase.Move(20, 1, false));
                Native.Image.Put(Native.Root + 12, NativeCase.Branch(Native.Root + 12, Native.Body));
                foreach (ulong exit in new[] { Native.Normal, Native.Result })
                {
                    Native.Image.Put(exit, 0x910203FFu); // ADD SP,SP,#128 on both normal and caught exits
                    Native.Image.Put(exit + 4, NativeCase.Move(0, Native.Register, false));
                    Native.Image.Put(exit + 8, 0xD65F03C0u);
                }
            }
            else
            {
                Native.Image.Put(Native.Root + 8, NativeCase.Branch(Native.Root + 8, Native.Body));
                Native.Image.Put(Native.Root + 12, 0xD503201Fu);
            }
            for (ulong pc = Native.Body; pc < Native.Cold; pc += 4) Native.Image.Put(pc, 0xD503201Fu);
            ulong at = Native.Body;
            for (int pair = 0; pair < words / 2; pair++)
            {
                // The four-store allocated form deliberately uses the same
                // original SP address twice; both native writes are retained.
                int offsetWords = allocatedFrame ? 0 : pair * 2;
                Native.Image.Put(at, 0xA9007FFFu | (uint)offsetWords << 15); at += 4;
            } // STP XZR,XZR,[SP,#offset]
            StatePc = at; Native.Image.Put(at, NativeCase.Load(Native.Register, 19)); at += 4;
            for (int site = 0; site < Native.Calls.Length; site++)
            {
                if (site is 1 or 2)
                {
                    Native.Image.Put(at, site == 1 ? 0x12800000u | Native.Register : NativeCase.Constant(Native.Register, 7)); at += 4;
                    Native.Image.Put(at, NativeCase.Store(Native.Register, 19)); at += 4;
                }
                Native.Image.Put(at, NativeCase.Constant(0, site)); at += 4;
                Native.Image.Put(at, NativeCase.Move(1, 20, false)); at += 4;
                Native.Image.Put(at, NativeCase.Move(2, 19, true)); at += 4;
                for (int index = 0; index < words; index++)
                {
                    int offset = (allocatedFrame ? index % 2 : index) * 8;
                    Native.Image.Put(at, 0x91000000u | (uint)offset << 10 | 31u << 5 | (uint)(3 + index)); at += 4;
                }
                Native.Calls[site] = at; Native.Image.Put(at, NativeCase.Branch(at, Native.WorkTarget, true)); at += 4;
                if (site == 0)
                {
                    Native.Image.Put(at, 0x7100001Fu | 9u << 10 | 20u << 5); at += 4;
                    Native.Image.Put(at, NativeCase.Conditional(at, Native.Cold, 0)); at += 4;
                }
            }
            Native.Image.Put(at, NativeCase.Branch(at, Native.Normal));
            Native.Table.CallSites.Clear();
            var sites = Native.Calls.Select((pc, site) => new CallSite(site == 0 ? Native.Body : pc, pc + 4,
                site is >= 1 and <= 4 ? Native.Pads[site - 1] : Native.Pad, 1, 1))
                .Append(new CallSite(Native.Cold, Native.Cold + 4, Native.Pad, 1, 1)).OrderBy(x => x.Start);
            ulong cursor = Native.Root;
            foreach (CallSite site in sites)
            {
                if (cursor < site.Start) Native.Table.CallSites.Add(new(cursor, site.Start, 0, 0, 0));
                Native.Table.CallSites.Add(site); cursor = site.End;
            }
            Native.Table.CallSites.Add(new(cursor, Native.End, 0, 0, 0));
            _pipeline = new MethodPipeline(Native.Analysis);
            typeof(MethodPipeline).GetField("_lifter", NativeCase.Hidden)!.SetValue(_pipeline, new Lifter(this));
        }

        internal void Lift(Action<Case>? beforePasses = null)
        { _beforePasses = beforePasses; Lifted = _pipeline.Lift(Native.Caller); }

        internal HMethod Finish()
        {
            try { return (HMethod)typeof(MethodPipeline).GetMethod("BuildCore", NativeCase.Hidden)!.Invoke(_pipeline, [Lifted!])!; }
            catch (TargetInvocationException error) when (error.InnerException != null)
            { System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(error.InnerException).Throw(); throw; }
        }

        internal void RecordOriginal(Function fn)
        {
            State = fn.Blocks.SelectMany(b => b.Nodes).SelectMany(n => n.In).Select(n => n.Aux)
                .Where(a => a?.GetType().FullName == "Rewind.Analysis.Ir.ExceptionScalarState").Cast<object>().Distinct().Single();
            Load = fn.Blocks.SelectMany(b => b.Nodes).Single(n => !n.Dead && n.Op == Op.Load && n.Type == VT.I32 && n.Addr == StatePc);
            Gate = fn.TryGates().Single(x => ReferenceEquals(x.Gate.Succs[1], Load.Block)).Gate;
            Branch = Gate.Terminator!; Entry = Branch.In[0]; GateScope = Gate.Scope;
            Block body = Load.Block!; Prefix = body.Nodes.Take(body.Nodes.IndexOf(Load)).Where(n => !n.Dead).ToArray();
            PrefixStores = Prefix.Where(n => n.Op == Op.Store).ToArray();
            Check(PrefixStores.Length == _words && PrefixStores.All(s => s.Addr >= Native.Body && s.Addr < StatePc),
                "actual decoder/lifter produces the original two/four native stack words before the scalar load");
            if (_allocatedFrame)
            {
                Node sp = fn.Params[fn.Regs.StackPointer];
                EntryStackAddress = PrefixStores[0].In[0];
                Check(EntryStackAddress is { Op: Op.Add, Type: VT.I64, In.Length: 2 } &&
                    ReferenceEquals(EntryStackAddress.In[0], sp) && EntryStackAddress.In[1].IsConst &&
                    EntryStackAddress.In[1].Imm == -128 && ReferenceEquals(EntryStackAddress.Block, fn.Entry) &&
                    !Prefix.Contains(EntryStackAddress),
                    "the native SUB SP supplies an existing original-entry address outside the moved prefix");
                Check(PrefixStores.Count(s => ReferenceEquals(s.In[0], EntryStackAddress)) == _words / 2,
                    "multiple native prefix writes reuse the same original entry stack-address object");
            }
            Check(Current(State, out string why), "raw native SSA Seal is current before real TryPrologues: " + why);
        }

        internal void CheckMoved(string phase)
        {
            bool current = Current(State, out string why);
            if (!current) Console.WriteLine("EXCEPTION_SCALAR_PROLOGUE_FAILURE " + JsonSerializer.Serialize(new {
                phase, why, stores = _words, extra_lift_build_recover = 0,
                original_gate_present = Function.Blocks.Contains(Gate),
                original_load = new { Load.Id, pc = $"0x{Load.Addr:X}", block = Load.Block?.Id, Load.Dead },
                gate_nodes = Branch.Block?.Nodes.Take(64).Select(n => new { n.Id, op = n.Op.ToString(),
                    pc = $"0x{n.Addr:X}", n.Dead, inputs = n.In.Select(x => x.Id).ToArray() }).ToArray(),
                prefix_nodes = Prefix.Select(n => new { n.Id, op = n.Op.ToString(), block = n.Block?.Id, n.Dead }).ToArray()
            }));
            Check(current, phase + ": exact prefix transfer keeps every original throw-point state current: " + why);
            Check(ReferenceEquals(Branch.In.Single(), Entry) && ReferenceEquals(Branch.Block!.Terminator, Branch),
                phase + ": the real original TryEntry and Branch identities remain the gate anchors");
            Block currentGate = Branch.Block!;
            Check(PrefixStores.All(s => !s.Dead && ReferenceEquals(s.Block, currentGate) &&
                currentGate.Nodes.IndexOf(s) < currentGate.Nodes.IndexOf(Branch)),
                phase + ": every original stack write remains before the original exception gate");
            Check(Load.Op == Op.Load && Load.Type == VT.I32 && Load.Addr == StatePc &&
                !ReferenceEquals(Load.Block, Branch.Block), phase + ": original scalar memory read stays after the gate");
        }

        private sealed class Lifter(Case fixture) : IMachineLifter
        {
            public IReadOnlyDictionary<string, int> UnsupportedCounts { get; } = new Dictionary<string, int>();
            public Function Lift(ulong start)
            {
                Check(start == fixture.Native.Root, "pipeline requests only the fixture's original native body");
                Function fn = fixture.Native.Lift() ?? throw new InvalidOperationException(fixture.Native.LiftFailure);
                fixture.RecordOriginal(fn); fixture._beforePasses?.Invoke(fixture); return fn;
            }
        }
    }

    private static bool Current(object cell, out string reason)
    {
        object?[] args = [null];
        bool current = (bool)cell.GetType().GetMethod("Current", NativeCase.Hidden)!.Invoke(cell, args)!;
        reason = (string?)args[0] ?? "unknown"; return current;
    }
    private static void Check(bool condition, string message) { _checks++; Program.Check(condition, message); }
}
