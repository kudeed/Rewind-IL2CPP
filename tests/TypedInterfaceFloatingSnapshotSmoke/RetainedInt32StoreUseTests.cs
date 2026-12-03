using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;

internal static partial class Program
{
    private sealed class I32StoreFixture
    {
        internal required Node Load, Source, Store, Destination, Offset, Stack;
        internal Node? Bits, Other, Compare, Select, Converted, Phi;
    }

    private static (Context Context, I32StoreFixture Values) WithI32Store(
        bool computed = false, bool captureLoad = false, bool phi = false)
    {
        I32StoreFixture? values = null;
        Context context = Make((f, fp) =>
        {
            Node stack = f.Function.NewNode(Op.Param, VT.I64, null);
            stack.Imm = 31; f.Function.Params.Add(31, stack);
            Node address = f.Insert(f.Klass, Op.Const, VT.I64); address.Imm = 0x9000;
            Node load = f.Insert(f.Klass, Op.Load, VT.I32, address); load.Addr = 0x10008;
            Node source = load;
            Node? bits = null, other = null, compare = null, select = null, converted = null;
            if (computed)
            {
                bits = f.Insert(f.Klass, Op.BitsToF, VT.F32, load); bits.Addr = 0x1000C;
                other = f.Insert(f.Klass, Op.Const, VT.F32); other.Imm = 0x7FC01234; other.Addr = 0x1000C;
                compare = f.Insert(f.Klass, Op.FCmpLt, VT.I1, bits, other); compare.Addr = 0x10010;
                select = f.Insert(f.Klass, Op.Select, VT.F32, compare, bits, other); select.Addr = 0x10014;
                converted = f.Insert(f.Klass, Op.FToBits, VT.I32, select); converted.Addr = 0x10014;
                source = captureLoad ? load : converted;
            }
            Node offset = f.Insert(f.Klass, Op.Const, VT.I64); offset.Imm = -160; offset.Addr = 0x10018;
            Node destination = f.Insert(f.Klass, Op.Add, VT.I64, stack, offset); destination.Addr = 0x10018;
            Node store = f.Insert(f.Klass, Op.Store, VT.None, destination, converted ?? load);
            store.Addr = 0x1001C;
            Node? cycle = null;
            if (phi)
            {
                cycle = f.Function.NewNode(Op.Phi, VT.I32, f.Header);
                cycle.In = [source, cycle]; f.Header.Phis.Add(cycle);
            }
            fp[0] = cycle ?? source;
            values = new I32StoreFixture
            {
                Load = load, Source = source, Store = store, Destination = destination, Offset = offset, Stack = stack,
                Bits = bits, Other = other, Compare = compare, Select = select, Converted = converted, Phi = cycle,
            };
        });
        return (context, values ?? throw new InvalidOperationException("I32 Store fixture was not populated."));
    }

    private static void RunRetainedInt32StoreUses(ref int positive, ref int negative)
    {
        foreach (var (name, computed, captureLoad, phi, bits) in new[]
        {
            ("direct-original-i32-load", false, false, false, 0x7FC01234L),
            ("original-float-bit-result", true, false, false, 0x7FC01234L),
            ("load-through-compare-select-store", true, true, false, 0x7FC01234L),
            ("retained-source-with-snapshot-phi-cycle", true, true, true, 0x80000000L),
        })
        {
            var (context, v) = WithI32Store(computed, captureLoad, phi);
            // The alternate bit pattern is changed before recapturing; both values
            // remain raw original constants, never evaluated/folded by this proof.
            if (v.Other != null) v.Other.Imm = bits;
            Accepted(context, name);
            TypedInterfaceFloatingSnapshot proof = TypedInterfaceFloatingSnapshot.CaptureSuccessfulInvocation(
                context.Function, context.Call, context.Fixture.Invoke, context.Abi)
                ?? throw new InvalidOperationException(name + ": full successful snapshot");
            Node[] retained = v.Source.Block!.Nodes
                .SkipWhile(n => !ReferenceEquals(n, v.Load)).TakeWhile(n => !ReferenceEquals(n, v.Store))
                .Append(v.Store).ToArray();
            Node[][] inputs = retained.Select(n => n.In).ToArray();
            ulong[] addresses = retained.Select(n => n.Addr).ToArray();
            Node[] effects = context.Function.Blocks.SelectMany(b => b.Nodes)
                .Where(n => n.Op is Op.Call or Op.Store || n.IsTerminator).ToArray();
            Check(TypedInterfaceFloatingSnapshot.Trim(context.Function, [proof]) == 16,
                name + ": the independently retained I32 capture joins the fifteen pure lanes");
            DeadCode.Run(context.Function);
            Check(retained.All(n => !n.Dead) &&
                retained.Select(n => n.In).SequenceEqual(inputs) &&
                retained.Select(n => n.Addr).SequenceEqual(addresses),
                name + ": every source/load/float operation/address/store retains original identity and inputs");
            Check(effects.All(n => !n.Dead), name + ": original effects remain DCE roots");
            Check(v.Source.Block!.Nodes.IndexOf(v.Load) < v.Source.Block.Nodes.IndexOf(v.Store) &&
                ReferenceEquals(v.Store.In[1], v.Converted ?? v.Load),
                name + ": the original memory read and Store keep their execution order");
            if (v.Other != null)
                Check(v.Other.Imm == bits && v.Other.Type == VT.F32,
                    name + ": NaN payload / negative-zero bits remain exact");
            if (v.Phi != null) Check(v.Phi.Dead, name + ": only the unobserved snapshot cycle dies");
            positive++;
        }

        // Original 003C3's initial Vector2 fields retain a normalized, blockless
        // metadata leaf through a class-static pointer load before the I32 source.
        {
            var (context, v) = WithI32Store();
            Node slot = context.Function.NewNode(Op.SlotValue, VT.I64, null); slot.Imm = 0x6000;
            Node offset = context.Function.NewNode(Op.Const, VT.I64, null); offset.Imm = 0xB8;
            Node fieldAddress = context.Fixture.Insert(v.Load, Op.Add, VT.I64, slot, offset);
            fieldAddress.Addr = 0x10004;
            Node fields = context.Fixture.Insert(v.Load, Op.Load, VT.I64, fieldAddress); fields.Addr = 0x10004;
            v.Load.In[0] = fields;
            var proofs = RetainedInt32StoreUse.Capture(context.Function, context.Call);
            Check(proofs.Length == 1 && RetainedInt32StoreUse.Retained(context.Function, context.Call, proofs).Contains(v.Load),
                "normalized metadata base: exact SlotValue and pointer read remain in the retained source graph");
            TypedInterfaceFloatingSnapshot proof = TypedInterfaceFloatingSnapshot.CaptureSuccessfulInvocation(
                context.Function, context.Call, context.Fixture.Invoke, context.Abi)
                ?? throw new InvalidOperationException("Metadata-source full snapshot");
            Check(TypedInterfaceFloatingSnapshot.Trim(context.Function, [proof]) == 16,
                "normalized metadata base: the independently stored I32 read can lose only its FP capture");
            DeadCode.Run(context.Function);
            Check(!fields.Dead && !v.Load.Dead && !v.Store.Dead && ReferenceEquals(v.Load.In[0], fields) &&
                ReferenceEquals(fieldAddress.In[0], slot) && slot.Op == Op.SlotValue && slot.Imm == 0x6000,
                "normalized metadata base: no class initialization/read/source identity was removed");
            positive++;
        }
        foreach (var (name, mutate) in new (string, Action<Node>)[]
        {
            ("metadata-leaf-width", n => n.Type = VT.I32),
            ("metadata-leaf-input", n => n.In = [n]),
            ("metadata-leaf-annotation", n => n.Aux = new object()),
        })
        {
            var (context, v) = WithI32Store();
            Node slot = context.Function.NewNode(Op.SlotValue, VT.I64, null); slot.Imm = 0x6000;
            v.Load.In[0] = slot; mutate(slot);
            Check(RetainedInt32StoreUse.Capture(context.Function, context.Call).Length == 0,
                name + ": malformed metadata dependencies cannot authorize a capture deletion");
            negative++;
        }

        // More than one original Store is allowed; the rule does not assume that
        // the first destination is the sole observer or coalesce either write.
        {
            var (context, v) = WithI32Store();
            Node address = context.Fixture.Insert(context.Fixture.Klass, Op.Add, VT.I64, v.Stack, v.Offset);
            address.Addr = 0x10020;
            Node second = context.Fixture.Insert(context.Fixture.Klass, Op.Store, VT.None, address, v.Load);
            second.Addr = 0x10024;
            var proofs = RetainedInt32StoreUse.Capture(context.Function, context.Call);
            Check(proofs.Length == 1 && RetainedInt32StoreUse.Retained(context.Function, context.Call, proofs).Contains(v.Load),
                "two original stores: both independent writes remain in the frozen retention graph");
            positive++;
        }

        foreach (var (name, mutate) in new (string, Action<Context, I32StoreFixture>)[]
        {
            ("missing-original-store", (c, v) => { v.Store.Block!.Nodes.Remove(v.Store); v.Store.Dead = true; }),
            ("handler-only-save", (_, v) => v.Store.Aux = HandlerSave.Instance),
            ("different-store-value", (c, v) => v.Store.In[1] = c.Fixture.Insert(c.Fixture.Klass, Op.Undef, VT.I32)),
            ("store-in-another-block", (c, v) =>
            {
                v.Store.Block!.Nodes.Remove(v.Store); v.Store.Block = c.Fixture.Join;
                c.Fixture.Join.Nodes.Insert(0, v.Store);
            }),
            ("store-before-source", (_, v) =>
            {
                var nodes = v.Store.Block!.Nodes; nodes.Remove(v.Store); nodes.Insert(nodes.IndexOf(v.Source), v.Store);
            }),
            ("non-native-store", (_, v) => v.Store.Addr = 0),
            ("non-native-source", (_, v) => v.Source.Addr = 0),
            ("wrong-source-width", (_, v) => v.Source.Type = VT.I64),
            ("annotated-source", (_, v) => v.Source.Aux = new object()),
            ("floating-input-width", (_, v) => v.Converted!.In[0].Type = VT.F64),
            ("unsupported-forward-operation", (_, v) => v.Compare!.Op = Op.CmpLtS),
            ("stale-bit-conversion-width", (_, v) => v.Bits!.Type = VT.F64),
            ("heap-destination", (c, v) => v.Store.In[0] = c.Fixture.PayloadNode),
            ("unaligned-frame-offset", (_, v) => v.Offset.Imm = -159),
            ("positive-frame-offset", (_, v) => v.Offset.Imm = 8),
            ("foreign-stack-parameter", (c, v) =>
            {
                Node other = c.Function.NewNode(Op.Param, VT.I64, null); other.Imm = 31;
                v.Destination.In[0] = other;
            }),
            ("extra-call-use", (c, v) =>
            {
                Node call = c.Fixture.Insert(c.Fixture.Klass, Op.Call, VT.None, v.Source);
                call.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("intervening-original-call", (c, v) =>
            {
                Node call = c.Fixture.Insert(v.Store, Op.Call, VT.None, c.Function.Params[1]);
                call.Addr = 0x10018;
                call.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("extra-address-alias", (c, v) =>
            {
                Node alias = c.Fixture.Insert(c.Fixture.Klass, Op.ZExt, VT.I64, v.Source);
                c.Fixture.Insert(c.Fixture.Klass, Op.Load, VT.I32, alias);
            }),
            ("unretained-float-branch", (c, v) =>
            {
                Node discarded = c.Fixture.Insert(c.Fixture.Klass, Op.BitsToF, VT.F32, v.Source);
                discarded.Addr = v.Source.Addr + 4;
            }),
            ("cross-eh-source", (_, v) => v.Source.Block!.Scope = 0),
            ("wrong-capture-slot", (c, _) => ((CallInfo)c.Call.Aux!).Slots[10] = new(ArgSlotKind.IntReg, 7)),
        })
        {
            var (context, v) = WithI32Store(computed: true, captureLoad: true);
            mutate(context, v);
            string before = Snapshot(context);
            Check(RetainedInt32StoreUse.Capture(context.Function, context.Call).Length == 0 &&
                Snapshot(context) == before, name + ": refusal must leave the native graph intact");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<Context, I32StoreFixture>)[]
        {
            ("phi-arity", (_, v) => v.Phi!.In = [v.Source]),
            ("phi-width", (_, v) => v.Phi!.Type = VT.I64),
            ("phi-unregistered", (_, v) => v.Phi!.Block!.Phis.Remove(v.Phi)),
            ("phi-extra-pred", (_, v) => v.Phi!.Block!.Preds.Add(new Block())),
            ("phi-to-real-use", (c, v) => c.Fixture.Insert(c.Fixture.Klass, Op.Store, VT.None, v.Destination, v.Phi!)),
        })
        {
            var (context, v) = WithI32Store(phi: true);
            mutate(context, v);
            Check(RetainedInt32StoreUse.Capture(context.Function, context.Call).Length == 0,
                name + ": physical phi uses cannot become real data/address flow");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<Context, I32StoreFixture>)[]
        {
            ("stale-source-op", (_, v) => v.Source.Op = Op.Undef),
            ("stale-source-width", (_, v) => v.Source.Type = VT.I64),
            ("stale-source-input-array", (_, v) => v.Source.In = [.. v.Source.In]),
            ("stale-source-pointer-bits", (_, v) => v.Load.In[0].Imm++),
            ("stale-source-origin", (_, v) => v.Source.Addr++),
            ("stale-float-type", (_, v) => v.Select!.Type = VT.F64),
            ("stale-float-constant", (_, v) => v.Other!.Imm = 0x80000000),
            ("stale-store-address", (_, v) => v.Offset.Imm -= 4),
            ("stale-store-input-array", (_, v) => v.Store.In = [.. v.Store.In]),
            ("stale-store-removed", (_, v) => v.Store.Block!.Nodes.Remove(v.Store)),
            ("stale-store-origin", (_, v) => v.Store.Addr++),
            ("stale-node-order", (_, v) =>
            {
                var nodes = v.Store.Block!.Nodes; nodes.Remove(v.Store); nodes.Insert(nodes.IndexOf(v.Load), v.Store);
            }),
            ("stale-cfg", (_, v) => v.Source.Block!.Succs.Reverse()),
            ("stale-canonical-sp", (c, _) => c.Function.Params[31] = c.Function.NewNode(Op.Param, VT.I64, null)),
            ("new-whole-use-escape", (c, v) =>
            {
                Node extra = c.Function.NewNode(Op.ZExt, VT.I64, c.Fixture.Slow, v.Source);
                extra.Addr = c.Fixture.Slow.Start; c.Fixture.Slow.Nodes.Insert(0, extra);
            }),
        })
        {
            var (context, v) = WithI32Store(computed: true, captureLoad: true);
            var proofs = RetainedInt32StoreUse.Capture(context.Function, context.Call);
            Check(proofs.Length == 1, name + ": initial retained source witness exists");
            mutate(context, v);
            string before = Snapshot(context);
            Check(RetainedInt32StoreUse.Retained(context.Function, context.Call, proofs).Count == 0 &&
                Snapshot(context) == before, name + ": stale evidence grants no removal and changes nothing");
            negative++;
        }

        {
            var (context, v) = WithI32Store();
            Node last = v.Source;
            for (int i = 0; i < 257; i++)
            {
                Node next = context.Function.NewNode(Op.Phi, VT.I32, context.Fixture.Header, last, last);
                context.Fixture.Header.Phis.Add(next); last = next;
            }
            context.Call.In[10] = last;
            Check(RetainedInt32StoreUse.Capture(context.Function, context.Call).Length == 0,
                "bounded use graph: large phi webs are refused without partial mutation");
            negative++;
        }
        {
            var (context, _) = WithI32Store();
            for (int i = 0; i < 4096; i++)
            {
                Node extra = context.Function.NewNode(Op.Const, VT.I32, context.Fixture.Start);
                context.Fixture.Start.Nodes.Insert(0, extra);
            }
            Check(RetainedInt32StoreUse.Capture(context.Function, context.Call).Length == 0,
                "bounded function graph: the retention proof never scans an unbounded method");
            negative++;
        }
        // With no independent store, the enclosing trimmer still removes only the
        // fifteen old pure lanes, preserving the single risky read/capture verbatim.
        foreach (bool computed in new[] { false, true })
        {
            var (context, v) = WithI32Store(computed: computed);
            v.Store.Block!.Nodes.Remove(v.Store); v.Store.Dead = true;
            TypedInterfaceFloatingSnapshot proof = TypedInterfaceFloatingSnapshot.CaptureSuccessfulInvocation(
                context.Function, context.Call, context.Fixture.Invoke, context.Abi)
                ?? throw new InvalidOperationException("Unretained-load full snapshot");
            Check(TypedInterfaceFloatingSnapshot.Trim(context.Function, [proof]) == 15 &&
                context.Call.In.Contains(v.Source),
                "no original Store: no fabricated DCE root, suppressed read, or generic float-purity escape");
            negative++;
        }
    }
}
