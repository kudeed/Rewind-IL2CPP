using System.Collections;
using System.Numerics;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly List<string> cases = [];
    private static object Get(object target, string field) => target.GetType().GetField(field, All)!.GetValue(target)!;
    private static void Set(object target, string field, object value) => target.GetType().GetField(field, All)!.SetValue(target, value);
    private static object? Invoke(object target, string method, params object?[] args) =>
        target.GetType().GetMethod(method, All)!.Invoke(target, args);
    private static object Meaning(HExpr expression) => Activator.CreateInstance(
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, All, null, [expression], null)!;
    private static void Check(bool condition, string reason)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(reason);
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        }
    }

    private sealed class Fixture
    {
        public readonly Function Function = new() { Address = 0x1000, End = 0x1400, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        public readonly Block Header = new() { Id = 1, Start = 0x1100, End = 0x1200 };
        public readonly Block Body = new() { Id = 2, Start = 0x1200, End = 0x1300 };
        public readonly Block Exit = new() { Id = 3, Start = 0x1300, End = 0x1400 };
        public readonly Node Counter, Product, BoundRead, Bound, Next, Comparison, Branch;
        public readonly HirBuilder Builder;
        public readonly HVar SavedProduct, LaterCounter;
        public readonly TypeSig I8;

        public Fixture()
        {
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            var model = new Il2CppModel(image, metadata, binary);
            var assembly = new AssemblyModel { Name = "InductionFixture", ImageName = "InductionFixture.dll" };
            var owner = new TypeDef { Index = 0, Token = 0x02000001, Assembly = assembly,
                Namespace = "Fixture", Name = "Counter", Flags = 1 };
            owner.Sig = model.Sigs.TypeDef(owner); assembly.Types.Add(owner);
            I8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            var method = new MethodDef { Index = 0, Token = 0x06000001, Name = "Read",
                DeclaringType = owner, Address = Function.Address, ReturnType = I8,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot };
            owner.Methods = [method]; model.Assemblies = [assembly]; model.Types = [owner]; model.Methods = [method];
            var analysis = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());

            Function.Blocks.AddRange([Entry, Header, Body, Exit]);
            Entry.Succs.Add(Header); Header.Preds.AddRange([Entry, Body]);
            Header.Succs.Add(Body); Body.Preds.Add(Header);
            Body.Succs.AddRange([Header, Exit]); Exit.Preds.Add(Body);
            Add(Entry, Op.Jump, VT.None);
            Counter = Function.NewNode(Op.Phi, VT.I64, Header); Header.Phis.Add(Counter);
            Product = Add(Header, Op.Mul, VT.I64, Counter, Constant(12));
            Add(Header, Op.Jump, VT.None);
            BoundRead = Add(Body, Op.Load, VT.I32, Constant(0x1800));
            Bound = Add(Body, Op.SExt, VT.I64, BoundRead);
            Next = Add(Body, Op.Add, VT.I64, Counter, Constant(1));
            Comparison = Add(Body, Op.CmpLtS, VT.I1, Next, Bound);
            Branch = Add(Body, Op.Branch, VT.None, Comparison);
            Add(Exit, Op.Return, VT.None, Constant(0));
            Counter.In = [Constant(0), Next];
            Builder = new HirBuilder(analysis, new LiftedMethod { Function = Function, Method = method,
                ClassArguments = [], MethodArguments = [], Normalization = new NormalizeResult(),
                Abi = analysis.Abi.For(method, [], []) });
            HMethod hir = (HMethod)Get(Builder, "_h");
            SavedProduct = hir.NewLocal(I8, "savedProduct");
            LaterCounter = hir.NewLocal(I8, "counterAfterMutation");
            var meanings = (IDictionary)Get(Builder, "_sem");
            // Model a real prior materialization: the quotient must consume this saved product.
            // This fixture does not claim to exercise DecideMaterialization itself.
            meanings[Product] = Meaning(new HLocal(SavedProduct) { Type = I8 });
            meanings[Counter] = Meaning(new HLocal(LaterCounter) { Type = I8 });
            ((ISet<Node>)Get(Builder, "_materialize")).Add(Product);
            Refresh();
        }

        public Node Constant(long value)
        {
            Node node = Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node;
        }
        public Node Add(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
        }
        public void Refresh()
        {
            Set(Builder, "_cfg", new Cfg(Function));
            var positions = (IDictionary)Get(Builder, "_position");
            positions.Clear();
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++)
                {
                    positions[block.Nodes[i]] = i;
                    block.Nodes[i].Addr = block.Start + (ulong)i * 4;
                }
        }
        public bool Proved()
        {
            object?[] args = [Counter, 0, null];
            return (bool)typeof(HirBuilder).GetMethod("TryBoundedIndexPhi", All)!.Invoke(Builder, args)!;
        }
        public (BigInteger Low, BigInteger High) Range(bool unsigned) => Range(Counter, unsigned);
        public (BigInteger Low, BigInteger High) Range(Node value, bool unsigned)
        {
            object range = Invoke(Builder, "NativeIndexRange", value, unsigned, 0)!;
            return ((BigInteger)range.GetType().GetProperty("Low")!.GetValue(range)!,
                (BigInteger)range.GetType().GetProperty("High")!.GetValue(range)!);
        }
        public HExpr? Scaled(long elementSize = 12, long scale = 1) => (HExpr?)Invoke(Builder, "ScaledIndex", Product, scale, elementSize);
    }

    private static void Positive(string name, Action<Fixture>? change = null, BigInteger? expectedHigh = null, long elementSize = 12)
    {
        var f = new Fixture(); f.Product.In[1] = f.Constant(elementSize); change?.Invoke(f); f.Refresh();
        string original = f.Function.Dump();
        Check(f.Proved(), name + " must have a grounded exact-edge induction");
        BigInteger high = expectedHigh ?? int.MaxValue;
        foreach (bool unsigned in new[] { false, true })
        {
            var range = f.Range(unsigned);
            Check(range.Low == 0 && range.High == high, name + " supplies the conservative full-iteration bound");
        }
        HExpr? expression = f.Scaled(elementSize);
        Check(expression is HBinary { Op: HBinaryOp.Div, Left: HConv { Kind: HConvKind.I8,
            Operand: HLocal local }, Right: HConst { Value: long divisor } } &&
            ReferenceEquals(local.Variable, f.SavedProduct) && divisor == elementSize,
            name + " must divide the actual saved native product, never reread the changing counter");
        Check(f.Function.Dump() == original, name + " must leave all native operations and control-flow edges intact");
        cases.Add(name);
    }

    private static void Reject(string name, Action<Fixture> change)
    {
        var f = new Fixture(); change(f); f.Refresh();
        string original = f.Function.Dump();
        Check(!f.Proved(), name + " must remain unproved");
        Check(f.Function.Dump() == original, name + " must not repair or rewrite malformed evidence");
        cases.Add(name);
    }

    private static void ArithmeticStillRejectsWrapping()
    {
        var f = new Fixture();
        f.Product.In[1] = f.Constant(long.MaxValue);
        Check(f.Proved(), "the small counter itself remains bounded");
        Check(f.Scaled(3) == null, "a bounded counter does not justify an overflowing native multiplication");
        f.Product.In[1] = f.Constant(10);
        Check(f.Scaled() == null, "a bounded counter does not manufacture a missing stride factor");
        cases.Add("retained_native_overflow_and_divisibility_guards");
    }

    private static void MultipleGuardedBackedges(Fixture f)
    {
        var second = new Block { Id = 4, Start = 0x1500, End = 0x1600 };
        f.Function.Blocks.Add(second);
        f.Header.Terminator!.Op = Op.Branch;
        Node condition = f.Function.NewNode(Op.Const, VT.I1, null); condition.Imm = 1;
        f.Header.Terminator.In = [condition];
        f.Header.Succs.Add(second); second.Preds.Add(f.Header);
        second.Succs.AddRange([f.Header, f.Exit]); f.Header.Preds.Add(second); f.Exit.Preds.Add(second);
        Node next = f.Add(second, Op.Add, VT.I64, f.Counter, f.Constant(1));
        Node comparison = f.Add(second, Op.CmpLeS, VT.I1, next, f.Constant(1000));
        f.Add(second, Op.Branch, VT.None, comparison);
        f.Counter.In = [f.Counter.In[0], f.Next, next];
    }

    private static void HeaderGuard(Fixture f)
    {
        // The saved multiplication deliberately precedes the guard. Its bound must include
        // the final header visit, not only the iterations which execute the body.
        f.Header.Nodes.Remove(f.Header.Terminator!);
        foreach (Node node in new[] { f.BoundRead, f.Bound, f.Comparison, f.Branch })
        {
            f.Body.Nodes.Remove(node); node.Block = f.Header; f.Header.Nodes.Add(node);
        }
        f.Comparison.Op = Op.CmpLeS;
        f.Comparison.In = [f.Bound, f.Counter];
        f.Header.Succs.Clear(); f.Header.Succs.AddRange([f.Exit, f.Body]);
        f.Body.Succs.Clear(); f.Body.Succs.Add(f.Header);
        f.Exit.Preds.Clear(); f.Exit.Preds.Add(f.Header);
        f.Add(f.Body, Op.Jump, VT.None);
    }

    private static void HeaderGuardCases()
    {
        BigInteger signedHigh = (BigInteger)int.MaxValue + 1;
        BigInteger unsignedHigh = (BigInteger)uint.MaxValue + 1;
        Positive("header_false_strict_upper_bound", HeaderGuard, signedHigh, 40);
        Positive("header_false_inclusive_upper_bound", f => {
            HeaderGuard(f); f.Comparison.Op = Op.CmpLtS;
        }, signedHigh);
        Positive("header_true_strict_upper_bound", f => {
            HeaderGuard(f); f.Header.Succs.Reverse(); f.Comparison.In = [f.Counter, f.Bound];
            f.Comparison.Op = Op.CmpLtS;
        }, signedHigh);
        Positive("header_true_inclusive_upper_bound", f => {
            HeaderGuard(f); f.Header.Succs.Reverse(); f.Comparison.In = [f.Counter, f.Bound];
        }, signedHigh);
        Positive("header_unsigned_bound", f => {
            HeaderGuard(f); f.Bound.Op = Op.ZExt; f.Comparison.Op = Op.CmpLeU;
        }, unsignedHigh);
        Positive("header_commuted_increment", f => {
            HeaderGuard(f); f.Next.In = [f.Next.In[1], f.Counter];
        }, signedHigh);
        Positive("header_seed_above_loop_bound", f => {
            HeaderGuard(f); f.Counter.In[0] = f.Constant(uint.MaxValue);
        }, uint.MaxValue);
        Positive("header_bound_memory_changes_in_body", f => {
            HeaderGuard(f);
            Node value = f.Constant(0); value.Type = VT.I32;
            Node store = f.Function.NewNode(Op.Store, VT.None, f.Body, f.BoundRead.In[0], value);
            f.Body.Nodes.Insert(0, store);
        }, signedHigh);

        Reject("header_lower_bound_arm", f => { HeaderGuard(f); f.Header.Succs.Reverse(); });
        Reject("header_guard_of_next_not_current", f => {
            HeaderGuard(f); f.Comparison.In[1] = f.Next;
        });
        Reject("header_guard_of_different_phi", f => {
            HeaderGuard(f);
            Node other = f.Function.NewNode(Op.Phi, VT.I64, f.Header, f.Counter.In);
            f.Header.Phis.Add(other); f.Comparison.In[1] = other;
        });
        Reject("header_unknown_64bit_bound", f => {
            HeaderGuard(f); f.Bound.Op = Op.Param; f.Bound.In = [];
        });
        Reject("header_limit_exceeds_32bits", f => {
            HeaderGuard(f); f.Comparison.In[0] = f.Constant((long)uint.MaxValue + 1);
        });
        Reject("header_unsigned_negative_extension", f => {
            HeaderGuard(f); f.Comparison.Op = Op.CmpLeU;
        });
        Reject("header_wrong_bound_width", f => { HeaderGuard(f); f.Bound.Type = VT.I32; });
        Reject("header_bound_defined_after_comparison", f => {
            HeaderGuard(f); f.Header.Nodes.Remove(f.Bound);
            f.Header.Nodes.Insert(f.Header.Nodes.IndexOf(f.Branch), f.Bound);
        });
        Reject("header_equality_guard", f => { HeaderGuard(f); f.Comparison.Op = Op.CmpEq; });
        Reject("header_missing_branch", f => { HeaderGuard(f); f.Branch.Op = Op.Jump; f.Branch.In = []; });
        Reject("header_guard_bypass_entry", f => {
            HeaderGuard(f);
            Node condition = f.Function.NewNode(Op.Const, VT.I1, null); condition.Imm = 1;
            f.Entry.Terminator!.Op = Op.Branch; f.Entry.Terminator.In = [condition];
            f.Entry.Succs.Add(f.Body); f.Body.Preds.Add(f.Entry);
        });
        Reject("header_nonreciprocal_body_entry", f => { HeaderGuard(f); f.Body.Preds.Clear(); });
        Reject("header_duplicate_body_entry", f => { HeaderGuard(f); f.Body.Preds.Add(f.Header); });
        Reject("header_body_crosses_scope", f => { HeaderGuard(f); f.Body.Scope = 0; });
        Reject("header_nonunit_step", f => { HeaderGuard(f); f.Next.In[1] = f.Constant(2); });
        // Formerly refused solely because it had two body blocks. The complete
        // header-region proof now establishes its unique guarded entrance.
        Positive("header_two_body_blocks_proved", f => {
            HeaderGuard(f);
            var bridge = new Block { Id = 4, Start = 0x1500, End = 0x1600 };
            f.Function.Blocks.Add(bridge);
            f.Header.Succs[1] = bridge; bridge.Preds.Add(f.Header); bridge.Succs.Add(f.Body);
            f.Body.Preds[0] = bridge; f.Add(bridge, Op.Jump, VT.None);
        }, signedHigh);
    }

    private static Block RegionBlock(Fixture f)
    {
        int id = f.Function.Blocks.Max(block => block.Id) + 1;
        var block = new Block { Id = id, Start = 0x1500 + (ulong)id * 0x100, End = 0x1600 + (ulong)id * 0x100 };
        f.Function.Blocks.Add(block);
        f.Function.End = Math.Max(f.Function.End, block.End);
        return block;
    }

    private static List<Block> HeaderRegion(Fixture f, int count = 3, bool conditionalLatch = true, bool unsigned = true)
    {
        HeaderGuard(f);
        if (unsigned) { f.Bound.Op = Op.ZExt; f.Comparison.Op = Op.CmpLeU; }
        var region = new List<Block> { f.Body };
        while (region.Count < count)
        {
            Block first = region[0], before = RegionBlock(f);
            f.Header.Succs[1] = before; before.Preds.Add(f.Header); before.Succs.Add(first);
            first.Preds[first.Preds.IndexOf(f.Header)] = before;
            f.Add(before, Op.Jump, VT.None); region.Insert(0, before);
        }
        if (conditionalLatch)
        {
            Node terminator = f.Body.Terminator!;
            Node unrelatedLimit = f.Constant(17);
            Node independent = f.Function.NewNode(Op.CmpNe, VT.I1, f.Body, f.Next, unrelatedLimit);
            f.Body.Nodes.Insert(f.Body.Nodes.Count - 1, independent);
            terminator.Op = Op.Branch; terminator.In = [independent];
            f.Body.Succs.Add(f.Exit); f.Exit.Preds.Add(f.Body);
        }
        return region;
    }

    private static List<Block> HeaderDiamond(Fixture f)
    {
        List<Block> region = HeaderRegion(f, count: 2);
        Block split = region[0], left = RegionBlock(f), right = RegionBlock(f);
        Node choice = f.Function.NewNode(Op.Const, VT.I1, null); choice.Imm = 1;
        split.Terminator!.Op = Op.Branch; split.Terminator.In = [choice];
        split.Succs.Clear(); split.Succs.AddRange([left, right]);
        left.Preds.Add(split); right.Preds.Add(split);
        left.Succs.Add(f.Body); right.Succs.Add(f.Body);
        f.Body.Preds.Clear(); f.Body.Preds.AddRange([left, right]);
        f.Add(left, Op.Jump, VT.None); f.Add(right, Op.Jump, VT.None);
        return [split, left, right, f.Body];
    }

    private static Node AdditionalHeaderLatch(Fixture f)
    {
        List<Block> region = HeaderRegion(f, count: 2);
        Block split = region[0], second = RegionBlock(f);
        Node choice = f.Function.NewNode(Op.Const, VT.I1, null); choice.Imm = 1;
        split.Terminator!.Op = Op.Branch; split.Terminator.In = [choice];
        split.Succs.Add(second); second.Preds.Add(split);
        second.Succs.AddRange([f.Header, f.Exit]); f.Header.Preds.Add(second); f.Exit.Preds.Add(second);
        Node next = f.Add(second, Op.Add, VT.I64, f.Counter, f.Constant(1));
        Node test = f.Add(second, Op.CmpNe, VT.I1, next, f.Constant(23));
        f.Add(second, Op.Branch, VT.None, test);
        f.Counter.In = [.. f.Counter.In, next];
        return next;
    }

    private static void HeaderRegionCases()
    {
        BigInteger signedHigh = (BigInteger)int.MaxValue + 1;
        BigInteger unsignedHigh = (BigInteger)uint.MaxValue + 1;
        Positive("header_region_linear_jump_latch", f => HeaderRegion(f, conditionalLatch: false), unsignedHigh, 24);
        Positive("header_region_independent_ne_latch", f => HeaderRegion(f), unsignedHigh, 24);
        Positive("header_region_signed_bound", f => HeaderRegion(f, unsigned: false), signedHigh);
        Positive("header_region_false_latch_edge", f => {
            HeaderRegion(f); f.Body.Succs.Reverse();
        }, unsignedHigh);
        Positive("header_region_independent_latch_equality", f => {
            HeaderRegion(f); f.Body.Terminator!.In[0].Op = Op.CmpEq;
        }, unsignedHigh);
        Positive("header_region_diamond", f => HeaderDiamond(f), unsignedHigh, 24);
        Positive("header_region_internal_cycle", f => {
            List<Block> region = HeaderRegion(f);
            Block repeat = region[1], entry = region[0];
            Node choice = f.Function.NewNode(Op.Const, VT.I1, null); choice.Imm = 1;
            repeat.Terminator!.Op = Op.Branch; repeat.Terminator.In = [choice];
            repeat.Succs.Add(entry); entry.Preds.Add(repeat);
        }, unsignedHigh);
        Positive("header_region_multiple_independent_latches", f => AdditionalHeaderLatch(f), unsignedHigh);
        Positive("header_region_93_blocks", f => HeaderRegion(f, count: 93), unsignedHigh, 24);
        Positive("header_region_128_block_budget", f => HeaderRegion(f, count: 128), unsignedHigh);
        Positive("header_region_bound_memory_can_change", f => {
            List<Block> region = HeaderDiamond(f);
            Node word = f.Constant(0); word.Type = VT.I32;
            Node store = f.Function.NewNode(Op.Store, VT.None, region[1], f.BoundRead.In[0], word);
            region[1].Nodes.Insert(0, store);
        }, unsignedHigh);
        Positive("header_region_captured_add_shift_stride", f => {
            HeaderRegion(f);
            Node shift = f.Function.NewNode(Op.Shl, VT.I64, f.Header, f.Counter, f.Constant(1));
            Node triple = f.Function.NewNode(Op.Add, VT.I64, f.Header, f.Counter, shift);
            f.Header.Nodes.InsertRange(f.Header.Nodes.IndexOf(f.Product), [shift, triple]);
            f.Product.Op = Op.Shl; f.Product.In = [triple, f.Constant(3)];
        }, unsignedHigh, 24);

        Reject("header_region_over_budget", f => HeaderRegion(f, count: 129));
        Reject("header_region_exit_returns_without_header", f => {
            List<Block> region = HeaderRegion(f);
            f.Exit.Terminator!.Op = Op.Jump; f.Exit.Terminator.In = [];
            f.Exit.Succs.Add(region[1]); region[1].Preds.Add(f.Exit);
            Check(new Cfg(f.Function).Dominates(f.Header, f.Body),
                "the exit-reentry counterexample passes header dominance but not a current-iteration guarded-entry proof");
        });
        Reject("header_region_external_bypass", f => {
            List<Block> region = HeaderRegion(f);
            Node choice = f.Function.NewNode(Op.Const, VT.I1, null); choice.Imm = 1;
            f.Entry.Terminator!.Op = Op.Branch; f.Entry.Terminator.In = [choice];
            f.Entry.Succs.Add(region[1]); region[1].Preds.Add(f.Entry);
        });
        Reject("header_region_missing_incoming_pred_hides_exit", f => {
            List<Block> region = HeaderRegion(f);
            f.Exit.Terminator!.Op = Op.Jump; f.Exit.Terminator.In = [];
            f.Exit.Succs.Add(region[1]); // Deliberately absent from region[1].Preds.
        });
        Reject("header_region_unlisted_phi_backedge", f => {
            HeaderRegion(f);
            f.Exit.Terminator!.Op = Op.Jump; f.Exit.Terminator.In = [];
            f.Exit.Succs.Add(f.Header); // Deliberately absent from Header.Preds/Counter.In.
        });
        Reject("header_region_missing_outgoing_reciprocal_edge", f => {
            List<Block> region = HeaderRegion(f);
            region[1].Preds.Remove(region[0]);
        });
        Reject("header_region_duplicate_successor", f => {
            List<Block> region = HeaderRegion(f); region[0].Succs.Add(region[1]);
        });
        Reject("header_region_duplicate_predecessor", f => {
            List<Block> region = HeaderRegion(f); region[1].Preds.Add(region[0]);
        });
        Reject("header_region_foreign_block", f => {
            List<Block> region = HeaderRegion(f); f.Function.Blocks.Remove(region[1]);
        });
        Reject("header_region_unreachable_incoming_block", f => {
            List<Block> region = HeaderRegion(f); Block outside = RegionBlock(f);
            f.Add(outside, Op.Jump, VT.None); outside.Succs.Add(region[1]); region[1].Preds.Add(outside);
        });
        Reject("header_region_exception_scope", f => {
            List<Block> region = HeaderRegion(f); region[1].Scope = 0;
        });
        Reject("header_region_declared_eh", f => {
            HeaderRegion(f); f.Function.TryRegions.Add(new TryRegionInfo { Index = 0 });
        });
        Reject("header_region_implicit_try_gate", f => {
            List<Block> region = HeaderRegion(f); Block gate = region[0];
            Node condition = f.Function.NewNode(Op.Idiom, VT.I1, gate); condition.Imm = (long)IdiomKind.TryEntry; condition.Aux = 0;
            gate.Nodes.Insert(gate.Nodes.Count - 1, condition);
            gate.Terminator!.Op = Op.Branch; gate.Terminator.In = [condition];
            gate.Succs.Add(f.Exit); f.Exit.Preds.Add(gate);
        });
        Reject("header_region_unknown_terminator", f => {
            List<Block> region = HeaderRegion(f); region[0].Terminator!.Op = Op.Switch;
        });
        Reject("header_region_dead_terminator", f => {
            List<Block> region = HeaderRegion(f); region[0].Terminator!.Dead = true;
        });
        Reject("header_region_detached_terminator", f => {
            List<Block> region = HeaderRegion(f); region[0].Terminator!.Block = f.Header;
        });
        Reject("header_region_extra_live_terminator", f => {
            List<Block> region = HeaderRegion(f);
            Node extra = f.Function.NewNode(Op.Jump, VT.None, region[0]); region[0].Nodes.Insert(0, extra);
        });
        Reject("header_region_latch_condition_wrong_width", f => {
            HeaderRegion(f); f.Body.Terminator!.In[0].Type = VT.I64;
        });
        Reject("header_region_no_ordering_bound", f => {
            HeaderRegion(f); f.Comparison.Op = Op.CmpNe;
        });
        Reject("header_region_only_lower_bound", f => {
            HeaderRegion(f); f.Header.Succs.Reverse();
        });
        Reject("header_region_unknown_full_width_limit", f => {
            HeaderRegion(f); f.Bound.Op = Op.Load; f.Bound.In = [f.Constant(0x1810)];
        });
        Reject("header_region_unsigned_negative_extension", f => {
            HeaderRegion(f); f.Bound.Op = Op.SExt;
        });
        Reject("header_region_other_latch_not_unit_increment", f => {
            Node second = AdditionalHeaderLatch(f); second.In[1] = f.Constant(2);
        });
        Reject("header_region_other_latch_not_current_phi", f => {
            Node second = AdditionalHeaderLatch(f);
            Node another = f.Function.NewNode(Op.Phi, VT.I64, f.Header, f.Counter.In);
            f.Header.Phis.Add(another); second.In[0] = another;
        });

        // Independent native-width oracle includes the conservative final header
        // value 2^32; the proof must not pretend the body-only bound is global.
        foreach (ulong counter in new ulong[] { 0, 1, int.MaxValue, uint.MaxValue, (ulong)uint.MaxValue + 1 })
        {
            ulong nativeTriple = unchecked(counter + (counter << 1));
            ulong savedOffset = unchecked(nativeTriple << 3);
            Check(savedOffset / 24 == counter && savedOffset <= (ulong)long.MaxValue,
                "the original captured add/shift byte offset remains an exact nonwrapping whole-element stride");
        }
        cases.Add("header_region_final_visit_native_width_oracle");
    }

    private static (Fixture Fixture, Node Read, Node Wide, Node Offset, Node Translated, HVar Saved) Translation()
    {
        var f = new Fixture();
        Node read = f.Function.NewNode(Op.Load, VT.I32, f.Header, f.Constant(0x1808));
        Node wide = f.Function.NewNode(Op.ZExt, VT.I64, f.Header, read);
        Node offset = f.Function.NewNode(Op.Add, VT.I64, f.Header, wide, f.Constant(32));
        Node translated = f.Function.NewNode(Op.Add, VT.I64, f.Header, offset, f.Constant(-32));
        f.Header.Nodes.InsertRange(0, [read, wide, offset, translated]);
        f.Product.In[0] = translated;
        TypeSig u8 = (TypeSig)Get(f.Builder, "_ulong");
        HVar saved = ((HMethod)Get(f.Builder, "_h")).NewLocal(u8, "savedUnsignedProduct");
        ((IDictionary)Get(f.Builder, "_sem"))[f.Product] = Meaning(new HLocal(saved) { Type = u8 });
        f.Refresh();
        return (f, read, wide, offset, translated, saved);
    }

    private static void UnsignedTranslationCases()
    {
        void PositiveTranslation(string name, Action<Fixture, Node, Node, Node, Node>? change = null,
            ulong expectedLow = 0, ulong expectedHigh = uint.MaxValue)
        {
            var (f, read, wide, offset, translated, saved) = Translation();
            change?.Invoke(f, read, wide, offset, translated); f.Refresh();
            string before = f.Function.Dump();
            var range = f.Range(translated, true);
            Check(range.Low == expectedLow && range.High == expectedHigh, name + " exact bounded native result");
            Check(f.Scaled() is HBinary { Op: HBinaryOp.DivUn, Left: HConv { Kind: HConvKind.U8,
                Operand: HLocal local }, Right: HConst { Value: long divisor } } &&
                ReferenceEquals(local.Variable, saved) && divisor == 12,
                name + " consumes the saved original unsigned multiplication, without rebuilding operands");
            Check(f.Function.Dump() == before, name + " preserves arithmetic and original control flow");
            cases.Add(name);
        }
        void RejectedTranslation(string name, Action<Fixture, Node, Node, Node, Node> change,
            bool signedQuotientProved = false)
        {
            var (f, read, wide, offset, translated, saved) = Translation();
            change(f, read, wide, offset, translated); f.Refresh();
            string before = f.Function.Dump();
            Check(!(bool)Invoke(f.Builder, "AlwaysMultiple", f.Product, 12L, true,
                new HashSet<(Node, long, bool)>(), 0)!,
                name + " cannot justify unsigned division of a possibly wrapped native product");
            HExpr? quotient = f.Scaled();
            Check(signedQuotientProved
                ? quotient is HBinary { Op: HBinaryOp.Div,
                    Left: HConv { Kind: HConvKind.I8, Operand: HConv { Kind: HConvKind.U8, Operand: HLocal local } } } &&
                    ReferenceEquals(local.Variable, saved)
                : quotient == null,
                name + " requires an independent full-width signed proof before a signed quotient is allowed");
            Check(f.Function.Dump() == before, name + " leaves original operations unchanged");
            cases.Add(name);
        }

        PositiveTranslation("unsigned_captured_add_then_negative_offset");
        PositiveTranslation("unsigned_commuted_negative_offset", (f, read, wide, offset, translated) =>
            translated.In = [translated.In[1], translated.In[0]]);
        PositiveTranslation("unsigned_nonzero_result_range", (f, read, wide, offset, translated) =>
            offset.In[1] = f.Constant(40), 8, (ulong)uint.MaxValue + 8);
        PositiveTranslation("unsigned_byte_source", (f, read, wide, offset, translated) =>
            read.Type = VT.I8, 0, byte.MaxValue);
        PositiveTranslation("unsigned_short_source", (f, read, wide, offset, translated) =>
            read.Type = VT.I16, 0, ushort.MaxValue);
        RejectedTranslation("unsigned_offset_can_underflow", (f, read, wide, offset, translated) =>
            offset.In[1] = f.Constant(31), signedQuotientProved: true);
        RejectedTranslation("unsigned_unknown_full_width_source", (f, read, wide, offset, translated) => {
            wide.Op = Op.Load; wide.In = [f.Constant(0x1810)];
        });
        RejectedTranslation("unsigned_negative_sign_extension", (f, read, wide, offset, translated) =>
            wide.Op = Op.SExt, signedQuotientProved: true);
        RejectedTranslation("unsigned_unknown_offset_value", (f, read, wide, offset, translated) => {
            Node unknown = f.Function.NewNode(Op.Load, VT.I64, f.Header, f.Constant(0x1810));
            f.Header.Nodes.Insert(f.Header.Nodes.IndexOf(translated), unknown);
            translated.In[1] = unknown;
        });
        RejectedTranslation("unsigned_minimum_signed_offset", (f, read, wide, offset, translated) =>
            translated.In[1] = f.Constant(long.MinValue));
        RejectedTranslation("unsigned_original_product_overflow", (f, read, wide, offset, translated) =>
            f.Product.In[1] = f.Constant(long.MaxValue));
        RejectedTranslation("unsigned_missing_stride_factor", (f, read, wide, offset, translated) =>
            f.Product.In[1] = f.Constant(10));

        // Independent unchecked native-width arithmetic at the unsigned 32-bit boundaries.
        // This is an oracle for the fixture input domain, not a replacement for the range proof.
        var (native, _, _, _, result, _) = Translation();
        var proved = native.Range(result, true);
        foreach (uint input in new uint[] { 0, 1, int.MaxValue, (uint)int.MaxValue + 1, uint.MaxValue })
        {
            ulong offset = unchecked((ulong)input + 32UL);
            ulong actual = unchecked(offset + (ulong)-32L);
            ulong product = unchecked(actual * 12UL);
            Check(actual == input && actual >= proved.Low && actual <= proved.High,
                "unsigned translation preserves the independently evaluated native bits");
            Check(product / 12UL == input, "the actual captured product has not overflowed");
        }
        cases.Add("unsigned_translation_native_width_oracle");
    }

    private static (Fixture Fixture, Node Seed, Node Left, Node Right, HVar Saved) SignedNumerator()
    {
        var f = new Fixture();
        Node read = f.Function.NewNode(Op.Load, VT.I32, f.Entry, f.Constant(0x1808));
        Node wide = f.Function.NewNode(Op.ZExt, VT.I64, f.Entry, read);
        Node seed = f.Function.NewNode(Op.Shl, VT.I64, f.Entry, wide, f.Constant(32));
        f.Entry.Nodes.InsertRange(0, [read, wide, seed]);
        f.Counter.In[0] = seed;
        f.Next.In[1] = f.Constant(1L << 32);
        Node left = f.Function.NewNode(Op.ShrS, VT.I64, f.Header, f.Counter, f.Constant(31));
        Node right = f.Function.NewNode(Op.ShrS, VT.I64, f.Header, f.Counter, f.Constant(32));
        f.Header.Nodes.InsertRange(0, [left, right]);
        f.Product.Op = Op.Add; f.Product.In = [left, right];
        TypeSig u8 = (TypeSig)Get(f.Builder, "_ulong");
        HVar saved = ((HMethod)Get(f.Builder, "_h")).NewLocal(u8, "savedUnsignedNumerator");
        ((IDictionary)Get(f.Builder, "_sem"))[f.Product] = Meaning(new HLocal(saved) { Type = u8 });
        f.Refresh();
        return (f, seed, left, right, saved);
    }

    private static bool Multiple(Fixture f, bool unsigned) => (bool)Invoke(f.Builder,
        "AlwaysMultiple", f.Product, 3L, unsigned, new HashSet<(Node, long, bool)>(), 0)!;

    private static void SignedNumeratorCases()
    {
        var (f, _, _, _, saved) = SignedNumerator();
        string before = f.Function.Dump();
        Check(!Multiple(f, true) && Multiple(f, false),
            "native arithmetic shifts supply an exact signed multiple, not an unsigned multiple");
        Check(f.Scaled(24, 8) is HBinary { Op: HBinaryOp.Div,
            Left: HConv { Kind: HConvKind.I8, Operand: HConv { Kind: HConvKind.U8, Operand: HLocal local } },
            Right: HConst { Value: long divisor } } && ReferenceEquals(local.Variable, saved) && divisor == 3,
            "signed interpretation consumes the same original saved 64 bits");
        Check(f.Function.Dump() == before, "signed quotient leaves original shifts, sum and captures intact");
        cases.Add("saved_full_width_signed_numerator");

        foreach (int input in new[] { int.MinValue, -1, 0, 1, int.MaxValue })
        {
            long nativeCarrier = unchecked((long)((ulong)(uint)input << 32));
            long nativeSum = (nativeCarrier >> 31) + (nativeCarrier >> 32);
            ulong captured = unchecked((ulong)nativeSum);
            long actualIndex = unchecked((long)captured) / 3L;
            Check(actualIndex == input, "signed quotient matches the independently evaluated native bits");
            Check(unchecked(actualIndex * 24L) == unchecked(nativeSum * 8L),
                "managed element addressing preserves the original native byte offset");
        }
        cases.Add("signed_numerator_native_width_oracle");

        void RejectSigned(string name, Action<Fixture, Node, Node, Node> change)
        {
            var (fixture, seed, left, right, _) = SignedNumerator();
            change(fixture, seed, left, right); fixture.Refresh();
            string original = fixture.Function.Dump();
            Check(fixture.Scaled(24, 8) == null, name + " must retain the exact divisibility obligation");
            Check(fixture.Function.Dump() == original, name + " must preserve unproved native values");
            cases.Add(name);
        }
        RejectSigned("signed_unproved_low_zero_bits", (fixture, seed, left, right) =>
            fixture.Counter.In[0] = seed.In[0]);
        RejectSigned("signed_shift_of_distinct_source", (fixture, seed, left, right) => {
            Node other = fixture.Function.NewNode(Op.Load, VT.I64, fixture.Header, fixture.Constant(0x1810));
            fixture.Header.Nodes.Insert(fixture.Header.Nodes.IndexOf(right), other); right.In[0] = other;
        });
        RejectSigned("signed_mixed_shift_signs", (fixture, seed, left, right) => right.Op = Op.ShrU);
        RejectSigned("signed_nondivisible_shift_coefficients", (fixture, seed, left, right) =>
            right.In[1] = fixture.Constant(29));
        RejectSigned("signed_added_nonmultiple", (fixture, seed, left, right) => {
            Node added = fixture.Function.NewNode(Op.Add, VT.I64, fixture.Header, right, fixture.Constant(1));
            fixture.Header.Nodes.Insert(fixture.Header.Nodes.IndexOf(fixture.Product), added);
            fixture.Product.In[1] = added;
        });
        RejectSigned("signed_overflowing_original_product", (fixture, seed, left, right) => {
            fixture.Product.Op = Op.Mul; fixture.Product.In = [fixture.Counter, fixture.Constant(3)];
        });

        // A narrower unsigned saved value is zero-extended by WideIndexValue. Reinterpreting
        // that widened value as I8 is not the same as sign-extending its original I32 bits.
        var (narrow, _, _, _, _) = SignedNumerator();
        Node read8 = narrow.Function.NewNode(Op.Load, VT.I8, narrow.Header, narrow.Constant(0x1818));
        Node signed32 = narrow.Function.NewNode(Op.SExt, VT.I32, narrow.Header, read8);
        Node three = narrow.Constant(3); three.Type = VT.I32;
        narrow.Header.Nodes.InsertRange(0, [read8, signed32]);
        narrow.Product.Op = Op.Mul; narrow.Product.Type = VT.I32; narrow.Product.In = [signed32, three];
        TypeSig u4 = (TypeSig)Get(narrow.Builder, "_uint");
        HVar narrowSaved = ((HMethod)Get(narrow.Builder, "_h")).NewLocal(u4, "savedNarrowNumerator");
        ((IDictionary)Get(narrow.Builder, "_sem"))[narrow.Product] = Meaning(new HLocal(narrowSaved) { Type = u4 });
        narrow.Refresh();
        Check(!Multiple(narrow, true) && Multiple(narrow, false),
            "narrow fixture independently has a signed-only divisibility proof");
        Check(narrow.Scaled(24, 8) == null, "I32 saved bits cannot use the full-width signed fallback");
        cases.Add("signed_fallback_rejects_narrow_native_width");
    }

    private static void Main(string[] args)
    {
        if (args is ["--group", "header-guarded-regions"])
        {
            HeaderRegionCases();
            Console.WriteLine(JsonSerializer.Serialize(new { passed = true, group = "header-guarded-regions", assertions, cases,
                scope = "complete guarded predecessor regions; original phi, captures, overflow and control edges retained" }));
            return;
        }
        if (args.Length != 0 && args is not ["--group", "bounded-index-phis"])
            throw new ArgumentException("Use no arguments, --group bounded-index-phis, or --group header-guarded-regions.");
        Positive("signed_length_backedge");
        Positive("signed_inclusive", f => f.Comparison.Op = Op.CmpLeS);
        Positive("commuted_unit_increment", f => f.Next.In = [f.Next.In[1], f.Counter]);
        Positive("unsigned_zero_extended_length", f => { f.Bound.Op = Op.ZExt; f.Comparison.Op = Op.CmpLtU; }, uint.MaxValue);
        Positive("unsigned_inclusive", f => { f.Bound.Op = Op.ZExt; f.Comparison.Op = Op.CmpLeU; }, uint.MaxValue);
        Positive("false_arm_upper_bound", f => {
            f.Comparison.In = [f.Bound, f.Next];
            f.Body.Succs.Reverse();
        });
        Positive("false_arm_strict_upper_bound", f => {
            f.Comparison.Op = Op.CmpLeS; f.Comparison.In = [f.Bound, f.Next];
            f.Body.Succs.Reverse();
        });
        Positive("entry_larger_than_loop_bound", f => f.Counter.In[0] = f.Constant(uint.MaxValue), uint.MaxValue);
        Positive("all_backedges_independently_bounded", MultipleGuardedBackedges);
        ArithmeticStillRejectsWrapping();
        HeaderGuardCases();
        UnsignedTranslationCases();
        SignedNumeratorCases();

        Reject("negative_initial_value", f => f.Counter.In[0] = f.Constant(-1));
        Reject("initial_value_may_wrap", f => f.Counter.In[0] = f.Constant(long.MaxValue));
        Reject("unknown_initial_value", f => {
            Node unknown = f.Function.NewNode(Op.Param, VT.I64, f.Entry);
            f.Entry.Nodes.Insert(0, unknown); f.Counter.In[0] = unknown;
        });
        Reject("no_real_seed", f => f.Counter.In[0] = f.Next);
        Reject("direct_self_cycle", f => f.Counter.In[1] = f.Counter);
        Reject("nonunit_step", f => f.Next.In[1] = f.Constant(2));
        Reject("zero_step", f => f.Next.In[1] = f.Constant(0));
        Reject("negative_step", f => f.Next.In[1] = f.Constant(-1));
        Reject("subtraction_recurrence", f => f.Next.Op = Op.Sub);
        Reject("guard_reads_previous_iteration", f => f.Comparison.In[0] = f.Counter);
        Reject("guard_reads_different_next_ssa", f => {
            Node other = f.Function.NewNode(Op.Add, VT.I64, f.Body, f.Counter, f.Constant(1));
            f.Body.Nodes.Insert(f.Body.Nodes.IndexOf(f.Comparison), other); f.Comparison.In[0] = other;
        });
        Reject("lower_bound_arm", f => f.Body.Succs.Reverse());
        Reject("unbounded_64bit_limit", f => { f.Bound.Op = Op.Param; f.Bound.In = []; });
        Reject("too_large_limit", f => f.Comparison.In[1] = f.Constant((long)uint.MaxValue + 1));
        Reject("unsigned_negative_extension", f => f.Comparison.Op = Op.CmpLtU);
        Reject("nonordering_guard", f => f.Comparison.Op = Op.CmpNe);
        Reject("no_guard_on_backedge", f => { f.Branch.Op = Op.Jump; f.Branch.In = []; f.Body.Succs.Remove(f.Exit); });
        Reject("dead_phi", f => f.Counter.Dead = true);
        Reject("detached_phi", f => f.Header.Phis.Clear());
        Reject("duplicate_phi", f => f.Header.Phis.Add(f.Counter));
        Reject("wrong_phi_arity", f => f.Counter.In = [f.Counter.In[0]]);
        Reject("wrong_incoming_width", f => f.Counter.In[0].Type = VT.I32);
        Reject("wrong_scope", f => f.Body.Scope = 0);
        Reject("dead_increment", f => f.Next.Dead = true);
        Reject("detached_increment", f => f.Body.Nodes.Remove(f.Next));
        Reject("dead_comparison", f => f.Comparison.Dead = true);
        Reject("detached_comparison", f => f.Body.Nodes.Remove(f.Comparison));
        Reject("comparison_before_increment", f => {
            f.Body.Nodes.Remove(f.Next); f.Body.Nodes.Insert(f.Body.Nodes.IndexOf(f.Branch), f.Next);
        });
        Reject("bound_defined_after_guard", f => {
            f.Body.Nodes.Remove(f.Bound); f.Body.Nodes.Insert(f.Body.Nodes.IndexOf(f.Branch), f.Bound);
        });
        Reject("backedge_node_from_other_block", f => f.Next.Block = f.Entry);
        Reject("unreachable_backedge", f => f.Header.Succs.Clear());
        Reject("missing_function_membership", f => f.Function.Blocks.Remove(f.Header));
        Reject("nonreciprocal_backedge", f => f.Body.Succs[0] = f.Exit);
        Reject("duplicate_predecessor", f => f.Header.Preds[0] = f.Body);
        Console.WriteLine(JsonSerializer.Serialize(new { passed = true, assertions, cases,
            scope = "bounded native counter range and saved product division; all original loop, overflow and index capture obligations retained" }));
    }
}
