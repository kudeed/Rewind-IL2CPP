using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Lane = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Lane;

// This scope exercises only the bridge from retained load snapshots to the existing
// complete aggregate-copy proof. It never substitutes a field read for a snapshot
// value and never removes an opaque effect in the fixture itself.
internal static class SnapshotAggregateWitnessCases
{
    private static int _checks, _positive, _negative;

    private static void Check(bool value, string label)
    {
        if (!value) throw new InvalidOperationException(label);
        _checks++;
    }

    internal static void Run()
    {
        void Accept(string label, SnapshotAggregateFixture fixture)
        {
            HStmt[] statements = fixture.Hir.Statements.ToArray();
            Node[] nodes = fixture.Native.Nodes.ToArray();
            var assignments = statements.OfType<HAssign>()
                .Select(a => (Assignment: a, Target: a.Target, Value: a.Value)).ToArray();
            Check(fixture.Records.Length != 0, label + ": exercises retained production snapshots");
            Check(fixture.Match(), label + ": complete snapshot witness");
            Check(fixture.ObserverMatch(), label + ": real builder observer reaches the existing mark-only gate");
            Check(statements.SequenceEqual(fixture.Hir.Statements) && nodes.SequenceEqual(fixture.Native.Nodes) &&
                assignments.All(a => ReferenceEquals(a.Assignment.Target, a.Target) &&
                    ReferenceEquals(a.Assignment.Value, a.Value)),
                label + ": proof preserves every snapshot, field store and native node");
            Check(fixture.Records.All(r => fixture.Hir.Statements.Contains(r.Assignment) &&
                fixture.Writes.Any(w => w.Value is HLocal local &&
                    ReferenceEquals(local.Variable, r.Snapshot.Variable))),
                label + ": actual stores still use the saved variables");
            _positive++;
        }

        Accept("non-generic 16-byte copy", new(simple: true));
        Accept("closed Boolean result with two scalar leaves in one lane", new());
        Accept("closed reference result in native high-lane-first order", new(referenceResult: true));
        Accept("direct first leaf and captured remaining lane", new(mixedDirect: true));

        // Mutate after both the snapshot and aggregate witnesses exist. A cached proof
        // must recheck the evidence; a fresh observation must not bless the mutation.
        void Reject(string label, Action<SnapshotAggregateFixture> change, bool checkCached = true)
        {
            var fixture = new SnapshotAggregateFixture();
            change(fixture);
            HStmt[] statements = fixture.Hir.Statements.ToArray();
            Node[] nodes = fixture.Native.Nodes.ToArray();
            if (checkCached) Check(!fixture.Match(), label + ": cached witness rejected");
            fixture.RebuildProof();
            Check(!fixture.Match(), label + ": fresh witness rejected");
            Check(statements.SequenceEqual(fixture.Hir.Statements) && nodes.SequenceEqual(fixture.Native.Nodes),
                label + ": rejection leaves retained code intact");
            _negative++;
        }

        Reject("equal local index is not variable identity", f =>
        {
            HVar old = f.First.Snapshot.Variable;
            ((HLocal)f.Writes[0].Value).Variable = new HVar
                { Index = old.Index, Name = old.Name, Type = old.Type };
        });
        Reject("snapshot target object replaced", f =>
            f.First.Assignment.Target = new HLocal(f.First.Snapshot.Variable) { Type = f.First.Snapshot.Type });
        Reject("snapshot source object replaced by an equivalent field", f =>
            f.First.Assignment.Value = SnapshotAggregateFixture.CloneField((HField)f.First.Read));
        Reject("captured source field changed in place", f =>
            ((HField)f.First.Read).Field = ((HField)f.Records[^1].Read).Field);
        Reject("captured source declaring type changed", f =>
            ((HField)f.First.Read).DeclaringType = f.Source.Type);
        Reject("captured source annotation changed", f =>
            f.First.Read.Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("original pre-normalization field read changed", f =>
            ((HField)f.OriginalParts[f.First.Load].Parts[0].Value).Object =
                new HLocal(f.Source.Variable) { Type = f.Source.Type });
        Reject("snapshot variable type changed", f =>
            f.First.Snapshot.Variable.Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("snapshot local annotation changed", f =>
            f.First.Snapshot.Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("snapshot address escaped", f => f.First.Snapshot.Variable.AddressTaken = true);
        Reject("snapshot assignment removed", f => f.Hir.Statements.Remove(f.First.Assignment));
        Reject("snapshot assignment repeated", f =>
            f.Hir.Statements.Insert(f.SnapshotCount, f.First.Assignment));
        Reject("same variable assigned again before use", f =>
            f.Hir.Statements.Insert(f.SnapshotCount,
                new HAssign(new HLocal(f.First.Snapshot.Variable) { Type = f.First.Snapshot.Type },
                    new HConst(null, f.First.Snapshot.Type))));
        Reject("unrecorded address-of despite an unset variable flag", f =>
            f.Hir.Statements.Insert(f.SnapshotCount,
                new HEval(new HAddressOf(new HLocal(f.First.Snapshot.Variable)
                    { Type = f.First.Snapshot.Type }))));
        Reject("source frame changed after the snapshots", f =>
            f.Hir.Statements.Insert(f.SnapshotCount,
                new HAssign(f.Source, new HTypeExpr(HTypeOp.Default, f.Source.Type!, null)
                    { Type = f.Source.Type })));
        Reject("unknown local has no load provenance", f =>
            f.Writes[0].Value = new HLocal(new HVar { Type = f.Writes[0].Value.Type! })
                { Type = f.Writes[0].Value.Type });
        Reject("unregistered saved variable", f => f.Registry.Remove(f.First.Snapshot.Variable),
            checkCached: false);
        Reject("different builder scope", f => f.CaptureScope = new object(), checkCached: false);
        Reject("another HIR block with the same numeric id", f =>
        {
            f.CaptureBlock = new HBlock { Id = f.Hir.Id };
            f.CaptureBlock.Statements.AddRange(f.Hir.Statements);
        }, checkCached: false);
        Reject("registry entry from another builder", f =>
            f.Registry[f.First.Snapshot.Variable] = new SnapshotAggregateFixture().First,
            checkCached: false);
        Reject("load semantics replaced by equivalent parts", f =>
        {
            SParts old = f.CapturedParts[f.First.Load];
            f.Semantics[f.First.Load] = new SParts([.. old.Parts], old.Size);
        });
        Reject("load semantic mapping expired", f => f.Semantics.Remove(f.First.Load));
        Reject("captured part offset changed", f =>
        {
            SParts held = f.CapturedParts[f.First.Load];
            held.Parts[0] = held.Parts[0] with { Offset = 1 };
        });
        Reject("captured part width changed", f =>
        {
            SParts held = f.CapturedParts[f.First.Load];
            held.Parts[0] = held.Parts[0] with { Size = 4 };
        });
        Reject("captured parts replaced their saved local object", f =>
        {
            SParts held = f.CapturedParts[f.First.Load];
            HLocal local = (HLocal)held.Parts[0].Value;
            held.Parts[0] = held.Parts[0] with
                { Value = new HLocal(local.Variable) { Type = local.Type } };
        });
        Reject("original part width changed after capture", f =>
        {
            SParts source = f.OriginalParts[f.First.Load];
            source.Parts[0] = source.Parts[0] with { Size = 4 };
        });
        Reject("native load address replaced by an equivalent expression", f =>
        {
            Node address = f.First.Load.In[0];
            f.First.Load.In[0] = new Node
                { Op = address.Op, Type = address.Type, In = [.. address.In] };
        });
        Reject("native load pc changed", f => f.First.Load.Addr += 4);
        Reject("native load moved to a different block", f => f.First.Load.Block = new Block());
        Reject("native load width changed", f => f.First.Load.Type = VT.I32);
        Reject("native load removed", f => f.Native.Nodes.Remove(f.First.Load));
        Reject("store precedes its native load", f =>
        {
            Node store = f.Stores[0];
            f.Native.Nodes.Remove(store);
            f.Native.Nodes.Insert(0, store);
        });
        Reject("source is overwritten between load and store", f =>
        {
            var overwrite = new Node { Op = Op.Store, Block = f.Native,
                In = [f.Loads[0].In[0], new Node { Op = Op.Const, Type = VT.I64 }] };
            f.Native.Nodes.Insert(f.Native.Nodes.IndexOf(f.Stores[0]), overwrite);
        });
        Reject("an extra native read interrupts the complete copy", f =>
        {
            var read = new Node { Op = Op.Load, Type = VT.I64, Block = f.Native,
                In = [f.Loads[0].In[0]] };
            f.Native.Nodes.Insert(f.Native.Nodes.IndexOf(f.Stores[0]), read);
        });
        Reject("unknown native effect after the copy", f =>
            f.Native.Nodes.Insert(f.Native.Nodes.IndexOf(f.Call),
                new Node { Op = Op.Call, Block = f.Native, Aux = new CallInfo { Target = 0x9000 } }));
        Reject("saved value read is moved after the first managed write", f =>
        {
            HAssign saved = f.First.Assignment;
            f.Hir.Statements.Remove(saved);
            f.Hir.Statements.Insert(f.Hir.Statements.IndexOf(f.Writes[0]) + 1, saved);
        });
        Reject("unrelated retained effect cannot be deleted", f =>
            f.Hir.Statements.Insert(f.SnapshotCount,
                new HEval(new HOpaque("unproved retained effect"))));

        // A later valid-looking index is not enough: even if recording is attempted
        // again, two definitions of the same saved variable remain ambiguous.
        var repeated = new SnapshotAggregateFixture();
        repeated.Hir.Statements.Insert(0, new HAssign(
            new HLocal(repeated.First.Snapshot.Variable) { Type = repeated.First.Snapshot.Type },
            new HConst(null, repeated.First.Snapshot.Type)));
        repeated.RefreshSnapshotRecords();
        repeated.RebuildProof();
        Check(!repeated.Match(), "duplicate definition before the capture cannot be hidden by a refreshed index");
        _negative++;

        foreach (var (label, fixture) in new (string, SnapshotAggregateFixture)[]
        {
            ("late materialization", new(scheduled: false)),
            ("unregistered frame owner", new(frameOwner: false)),
        })
        {
            Check(fixture.Registry.Count == 0, label + ": real producer does not register unknown provenance");
            Check(!fixture.Match() && !fixture.ObserverMatch(), label + ": no aggregate barrier permission");
            Check(fixture.Hir.Statements.OfType<HAssign>().Count(a => a.Target is HLocal) == fixture.Writes.Length,
                label + ": every actual snapshot remains retained despite refused evidence");
            _negative++;
        }

        Console.WriteLine($"SNAPSHOT_AGGREGATE_WITNESS_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative} generated_il_runtime_cases=0");
    }
}

internal sealed class SnapshotAggregateFixture
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly HirBuilder Builder;
    internal readonly Block Native, Other;
    internal readonly HBlock Hir;
    internal readonly HArg Owner;
    internal readonly HField Target;
    internal readonly HLocal Source;
    internal readonly Node Receiver, Stack, Call;
    internal readonly Node[] Loads, Stores;
    internal readonly HAssign[] Writes;
    internal readonly int[] LaneOrder, LeafOffsets;
    internal readonly Dictionary<Node, Sem> Semantics;
    internal readonly Dictionary<HVar, LoadedPartSnapshot> Registry;
    internal readonly Dictionary<Node, SParts> OriginalParts = [], CapturedParts = [];
    internal readonly LoadedPartSnapshot[] Records;
    internal readonly bool Simple;
    internal HBlock CaptureBlock;
    internal object CaptureScope;
    private object? _proof;

    internal LoadedPartSnapshot First => Records[0];
    internal int SnapshotCount => Records.Length;

    internal SnapshotAggregateFixture(bool simple = false, bool referenceResult = false, bool mixedDirect = false,
        bool scheduled = true, bool frameOwner = true)
    {
        Simple = simple;
        if (simple)
        {
            var data = new AggregateCopyProofFixture();
            Model = data.Model.Model; Native = data.Block; Other = data.OtherBlock; Hir = data.Hir;
            Owner = data.Owner; Target = data.Target; Source = data.Source; Receiver = data.Receiver;
            Stack = data.Stack; Call = data.Call; Loads = data.Loads; Stores = data.Stores;
            Writes = data.Assignments; LaneOrder = [0, 1]; LeafOffsets = [0, 8];
        }
        else
        {
            var data = new ClosedAggregateCopyProofFixture(referenceResult);
            Model = data.Data.Model; Native = data.Block; Other = data.OtherBlock; Hir = data.Hir;
            Owner = data.Owner; Target = data.Target; Source = data.Source; Receiver = data.Receiver;
            Stack = data.Stack; Call = data.Call; Loads = data.Loads; Stores = data.Stores;
            Writes = data.Assignments; LaneOrder = data.LaneOrder; LeafOffsets = data.LeafOffsets;
        }
        Source.Variable.AddressTaken = true; // The source is the known frame object in both proof families.
        Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        var method = new MethodDef
        {
            Name = "SnapshotProbe", DeclaringType = Owner.Type!.Definition!, Flags = 6,
            ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
        };
        var function = new Function { Regs = RegisterModel.Arm64, Blocks = [Native, Other] };
        function.Params[function.Regs.IntArgs[0]] = Receiver;
        function.Params[function.Regs.StackPointer] = Stack;
        Builder = new HirBuilder(Analysis, new LiftedMethod
        {
            Method = method, Abi = Analysis.Abi.For(method, [], []), Function = function,
            Normalization = new NormalizeResult(),
        }, knownFrameTypes: new Dictionary<int, TypeSig> { [-32] = Source.Type! });
        Set("_cur", Hir); Set("_block", Native);
        Set("_building", true); Set("_peeking", 0);
        Get<Dictionary<Block, HBlock>>("_hblock").Add(Native, Hir);
        Get<HashSet<Node>>("_materialize").UnionWith(Loads);
        Get<HMethod>("_h").Blocks.Add(Hir);
        Get<HMethod>("_h").Locals.Add(Source.Variable);
        if (frameOwner) Get<IDictionary>("_frameVars").Add((-32, Source.Type!.Key), Source.Variable);
        Semantics = Get<Dictionary<Node, Sem>>("_sem");
        Registry = Get<Dictionary<HVar, LoadedPartSnapshot>>("_loadedPartSnapshots");
        CaptureScope = Get<object>("_loadedPartSnapshotScope");
        CaptureBlock = Hir;
        var positions = Get<Dictionary<Node, int>>("_position");
        for (int i = 0; i < Native.Nodes.Count; i++)
        {
            Native.Nodes[i].Addr = 0x8100UL + (ulong)i * 4;
            positions[Native.Nodes[i]] = i;
        }

        Hir.Statements.Clear();
        foreach (int lane in LaneOrder)
        {
            int[] selected = Enumerable.Range(0, Writes.Length)
                .Where(i => LeafOffsets[i] / 8 == lane).ToArray();
            if (mixedDirect && lane == 0) continue;
            var source = new SParts(selected.Select(i => new Part(
                LeafOffsets[i] - lane * 8, Analysis.Layouts.SizeOf(Writes[i].Value.Type!).Size,
                Writes[i].Value)).ToList(), 8);
            OriginalParts.Add(Loads[lane], source);
            // Invoke the actual producer. Materialize normally assigns this returned
            // SParts into _sem immediately after MaterializeParts returns.
            Set("_node", scheduled ? Loads[lane] : Stores[lane]);
            var captured = (SParts)Invoke("MaterializeParts", source, Loads[lane])!;
            Semantics[Loads[lane]] = captured;
            CapturedParts.Add(Loads[lane], captured);
            for (int i = 0; i < selected.Length; i++)
            {
                HLocal value = (HLocal)captured.Parts[i].Value;
                Writes[selected[i]].Value = mixedDirect
                    ? new HLocal(value.Variable) { Type = value.Type } : value;
            }
        }
        Records = Registry.Values.OrderBy(r => r.StatementIndex).ToArray();
        int expectedRecords = scheduled && frameOwner ? (mixedDirect ? Writes.Length - 1 : Writes.Length) : 0;
        if (Records.Length != expectedRecords)
            throw new InvalidOperationException("The fixture did not exercise the production snapshot registry.");
        foreach (int lane in LaneOrder)
        {
            int first = Hir.Statements.Count;
            HAssign[] assignments = Writes.Where((_, i) => LeafOffsets[i] / 8 == lane).ToArray();
            foreach (HAssign assignment in assignments)
            {
                assignment.Address = Stores[lane].Addr;
                Hir.Statements.Add(assignment);
            }
            Set("_node", Stores[lane]);
            Invoke("RecordManagedAggregateCopy", Stores[lane], first);
        }
        RebuildProof();
    }

    internal void RebuildProof()
    {
        var lanes = new List<Lane>();
        foreach (int index in LaneOrder)
        {
            Lane? lane = ManagedAggregateCopyBarrierProof.Capture(Stores[index],
                Writes.Where((_, i) => LeafOffsets[i] / 8 == index).Cast<HStmt>().ToArray(),
                CaptureBlock, Registry, CaptureScope);
            if (lane == null) { _proof = null; return; }
            lanes.Add(lane);
        }
        _proof = Simple
            ? ManagedAggregateCopyBarrierProof.Record(lanes[0], lanes[1], Receiver, Stack, -32,
                Target, Owner, Source, Analysis.Layouts, Model.Sigs, 8, [Native, Other])
            : ManagedClosedAggregateCopyBarrierProof.Record(lanes, Receiver, Stack, -32,
                Target, Owner, Source, Analysis.Layouts, Model.Sigs, 8, [Native, Other]);
    }

    internal bool Match() => _proof switch
    {
        ManagedAggregateCopyBarrierProof.Witness proof =>
            ManagedAggregateCopyBarrierProof.CanElide(proof, Call, Call.In[0], Hir, true, _ => false),
        ManagedClosedAggregateCopyBarrierProof.Witness proof =>
            ManagedClosedAggregateCopyBarrierProof.CanElide(proof, Call, Call.In[0], Hir, true, _ => false),
        _ => false,
    };

    internal bool ObserverMatch() => ManagedStoreBarrierProof.CanElide(
        Get<ManagedStoreBarrierProof.Witness?>("_managedStoreBarrier"), Call, Call.In[0], Hir, true, _ => false);

    internal void RefreshSnapshotRecords()
    {
        Registry.Clear();
        foreach (LoadedPartSnapshot original in Records)
        {
            SParts source = OriginalParts[original.Load], captured = CapturedParts[original.Load];
            int partIndex = captured.Parts.FindIndex(p => ReferenceEquals(p.Value, original.Snapshot));
            LoadedPartSnapshot? refreshed = LoadedPartSnapshot.Capture(CaptureScope, Semantics,
                original.Load, source, captured, partIndex, Hir,
                Hir.Statements.IndexOf(original.Assignment), original.Assignment, original.Snapshot);
            if (refreshed != null) Registry.Add(original.Snapshot.Variable, refreshed);
        }
    }

    internal static HField CloneField(HField field) => new()
        { Object = field.Object, Field = field.Field, DeclaringType = field.DeclaringType, Type = field.Type };

    private T Get<T>(string name) => (T)(typeof(HirBuilder).GetField(name, Private)
        ?? throw new InvalidOperationException("Missing builder field " + name)).GetValue(Builder)!;
    private void Set(string name, object value) => (typeof(HirBuilder).GetField(name, Private)
        ?? throw new InvalidOperationException("Missing builder field " + name)).SetValue(Builder, value);
    private object? Invoke(string name, params object?[] args) =>
        (typeof(HirBuilder).GetMethod(name, Private)
            ?? throw new InvalidOperationException("Missing builder method " + name)).Invoke(Builder, args);
}
