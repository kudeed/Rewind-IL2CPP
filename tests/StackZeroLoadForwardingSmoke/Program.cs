using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;

internal static class Program
{
    internal static int Checks;
    internal static void Check([System.Diagnostics.CodeAnalysis.DoesNotReturnIf(false)] bool condition, string message)
    { Checks++; if (!condition) throw new InvalidOperationException(message); }

    private static int Main()
    {
        int positive = 0, negative = 0, freshness = 0, builders = 0, runtime = 0;
        foreach (string mode in new[] { "cross-block-quad", "same-block-quad", "protected-scope", "nested-scope" })
        {
            var f = new Fixture(sameBlock: mode == "same-block-quad");
            if (mode is "protected-scope" or "nested-scope")
            {
                f.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1 });
                int scope = 0;
                if (mode == "nested-scope")
                { f.Function.TryRegions.Add(new TryRegionInfo { Index = 1, Outer = 0 }); scope = 2; }
                foreach (Block b in f.Function.Blocks) b.Scope = scope;
            }
            string before = f.Function.Dump(); var found = f.Find();
            Check(found.Count == 3 && Enumerable.Range(0, 3).All(i => ReferenceEquals(found[f.Loads[i]], f.Stores[i])),
                mode + ": each zero read is tied to its own nearest exact word writer");
            Check(!found.Contains(f.Loads[3]), mode + ": the fourth nonzero reference word is not inferred zero");
            Check(before == f.Function.Dump() && f.Stores.All(n => !n.Dead), mode + ": read-only proof preserves the original MIR");
            positive++;
        }

        void No(string name, Action<Fixture> change)
        {
            var f = new Fixture(); change(f);
            Check(!f.Find().Contains(f.Loads[0]), name + ": refuses the zero forwarding proof");
            negative++;
        }
        No("wrong architecture", f => f.Image.Architecture(CpuArch.X64));
        No("wrong pointer width", f => f.Image.Width(4));
        No("wrong register model", f => f.Function.Regs = RegisterModel.Win64);
        No("missing canonical SP", f => f.Function.Params.Remove(31));
        No("wrong SP param identity", f => f.Stack.Imm = 30);
        No("SP wrong width", f => f.Stack.Type = VT.I32);
        No("load wrong width", f => f.Loads[0].Type = VT.I32);
        No("load annotation", f => f.Loads[0].Aux = new object());
        No("load absent from owning block", f => f.Success.Nodes.Remove(f.Loads[0]));
        No("load stale block", f => f.Loads[0].Block = f.Entry);
        No("duplicated live node", f => f.Success.Nodes.Insert(0, f.Loads[0]));
        No("nonzero closest write", f => f.Stores[0].In[1] = f.Constant(1));
        No("I32 zero is not an I64 write", f => f.Stores[0].In[1] = f.Constant(0, VT.I32));
        No("store annotation", f => f.Stores[0].Aux = new object());
        No("store value-returning shape", f => f.Stores[0].Type = VT.I64);
        No("store absent", f => f.Entry.Nodes.Remove(f.Stores[0]));
        No("load unaligned address", f => f.Loads[0].In[0].In[1] = f.Constant(-95));
        No("load in caller area", f => f.Loads[0].In[0].In[1] = f.Constant(8));
        No("load outside bounded frame", f => f.Loads[0].In[0].In[1] = f.Constant(-0x100008));
        No("different nearest writer offset", f => f.Stores[0].In[0].In[1] = f.Constant(-104));
        No("different address base", f => f.Loads[0].In[0].In[0] = f.Tracking);
        No("load acquire native instruction", f => f.Image.Word(0x1020, 0xC8DFFFE0u));
        No("store release native instruction", f => f.Image.Word(0x1010, 0xC89FFFE0u));
        No("load writeback", f => f.Image.Word(0x1020, 0xACC107E0u));
        No("store writeback", f => f.Image.Word(0x1010, 0xAD8107E0u));
        No("native non-SP address", f => f.Image.Word(0x1020, 0xAD410000u));
        No("native narrow access", f => f.Image.Word(0x1020, 0xB94023E0u));
        No("native missing address", f => f.Loads[0].Addr = 0);
        No("native outside function", f => f.Loads[0].Addr = 0x1800);
        No("unknown call after writer", f => f.InsertBeforeBranch(Op.Call, VT.None, new CallInfo { Target = 0x1900 }));
        No("unmodeled operation after writer", f => f.InsertBeforeBranch(Op.Idiom, VT.I64));
        No("memory read annotation after writer", f => f.InsertBeforeBranch(Op.Load, VT.I64, new object(), f.Stores[0].In[0]));
        No("unknown alias store", f => f.InsertBeforeBranch(Op.Store, VT.None, null, f.Tracking, f.Constant(0)));
        No("overlapping narrower store", f => f.InsertBeforeBranch(Op.Store, VT.None, null, f.Stores[0].In[0], f.Constant(0, VT.I32)));
        No("non-SP load in window", f => f.InsertBeforeBranch(Op.Load, VT.I64, null, f.Tracking));
        No("native atomic effect in window", f =>
        {
            f.Image.Word(0x1014, 0xC8DFFFE8u);
            f.InsertBeforeBranch(Op.Load, VT.I64, null, f.Stores[0].In[0]);
        });
        No("stale cached predecessor", f => f.Success.Preds.Clear());
        No("additional cached predecessor", f => f.Success.Preds.Add(f.Failure));
        No("additional actual incoming edge", f => f.Failure.Succs.Add(f.Success));
        No("duplicate outgoing edge", f => f.Entry.Succs.Add(f.Success));
        No("external block successor", f => f.Entry.Succs.Add(new Block()));
        No("duplicated function block", f => f.Function.Blocks.Add(f.Success));
        No("self loop bypasses initial writer", f =>
        {
            f.Entry.Succs.Remove(f.Success); f.Success.Succs.Add(f.Success);
            f.Success.Preds.Clear(); f.Success.Preds.Add(f.Success);
        });
        No("crosses EH scope", f =>
        { f.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1 }); f.Success.Scope = 0; });
        No("invalid EH scope", f => { f.Entry.Scope = 40; f.Success.Scope = 40; });
        No("cyclic EH scope", f =>
        {
            f.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = 0 }); f.Entry.Scope = 0; f.Success.Scope = 0;
        });
        No("exception gate is not ordinary branch", f =>
        {
            Node condition = f.Function.NewNode(Op.Idiom, VT.I1, f.Entry); condition.Imm = (long)IdiomKind.TryEntry; condition.Aux = 0;
            f.Entry.Nodes.Insert(f.Entry.Nodes.IndexOf(f.Branch), condition); f.Branch.In = [condition];
        });
        No("unbounded search", f =>
        { for (int i = 0; i < 65; i++) f.InsertBeforeBranch(Op.Add, VT.I64, null, f.Tracking, f.Constant(i)); });
        No("terminator hidden behind another live node", f => f.Put(f.Entry, Op.Add, VT.I64, 0x101C, f.Tracking, f.Constant(4)));
        No("nonterminal predecessor", f => f.Entry.Nodes.Remove(f.Branch));
        No("conditional without I1 condition", f => f.Branch.In = [f.Tracking]);
        No("annotated predecessor terminator", f => f.Branch.Aux = new object());

        foreach (bool native in new[] { false, true })
        {
            var f = new Fixture(); Check(f.Find().Contains(f.Loads[0]), "fresh baseline accepted");
            if (native) f.Image.Word(0x1010, 0xD503201Fu); else f.Stores[0].In[1] = f.Constant(0x1234);
            Check(!f.Find().Contains(f.Loads[0]), "repeated proof reads current native/MIR state without a stale witness cache");
            freshness++;
        }

        foreach (int lane in Enumerable.Range(0, 4))
        foreach (bool sameBlock in new[] { false, true })
        {
            var f = new Fixture(lane, sameBlock); Node[] writers = f.Stores.Concat(f.CopyStores).ToArray();
            Node originalTracking = f.Tracking; HMethod body = f.NormalizeAndBuild();
            Check(f.Loads.Take(3).All(n => n.Dead), "normal Structure/Cleanup invokes the production rule for all three zero words");
            Check(writers.All(n => !n.Dead && f.Function.Blocks.Any(b => b.Nodes.Contains(n))),
                "normalization retains every original writer including the nonzero tracking word");
            Check(ReferenceEquals(f.Stores[3].In[1], originalTracking), "the fourth source word keeps its original SSA reference");
            Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0,
                "complete typed HIR has no fallback: " + string.Join(";", body.Problems));
            Check(!HirPrinter.Print(body).Contains("__struct_bits", StringComparison.Ordinal), "no numeric reinterpretation of a managed reference");
            builders++; runtime += Runtime.Verify(f, body, sameBlock);
        }
        Console.WriteLine($"StackZeroLoadForwardingSmoke positive={positive} negative={negative} freshness={freshness} builders={builders} whole_runtime={runtime} checks={Checks}");
        return 0;
    }
}
