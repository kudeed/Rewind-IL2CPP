using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

// A retained I64 field load has one fresh Materialize local. The original
// null/reference diamond writes through that same local on both incoming paths.
internal static class JoinReferenceLocalOwnerCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, graphs = 0;
        void Check(bool condition, string label)
        {
            if (!condition) throw new InvalidOperationException("join local owner: " + label);
        }
        void Accept(Fixture fixture, string label)
        {
            fixture.Capture();
            Check(fixture.Stores.Count == 2 && fixture.Match(), label);
            positive++;
        }
        void Before(string label, Action<Fixture> change)
        {
            var fixture = new Fixture(); change(fixture); fixture.Capture();
            Check(!fixture.Match(), label); negative++;
        }
        void After(string label, Action<Fixture> change)
        {
            var fixture = new Fixture(); fixture.Capture();
            Check(fixture.Match(), label + " initial witness");
            change(fixture); Check(!fixture.Match(), label); negative++;
        }

        CheckReferenceWordContract(Check);
        Accept(new Fixture(valueHolder: false), "one original this-field load owns both stores");
        Accept(new Fixture(valueHolder: true), "state-machine this-field load owns class field stores");

        Before("native load must have a Materialize witness", f => f.Materialized.Remove(f.Graph.OwnerLoad));
        Before("source local cannot be a phi variable", f => f.Phis[f.Graph.OwnerLoad] = f.OwnerVariable);
        Before("source local cannot be a frame object", f => f.FrameVars[(0, "mutant")] = f.OwnerVariable);
        Before("native owner is not an arbitrary parameter", f => f.Graph.OwnerLoad.Op = Op.Param);
        Before("native owner is not a phi", f => f.Graph.OwnerLoad.Op = Op.Phi);
        Before("native owner is not a copied integer", f => f.Graph.OwnerLoad.Op = Op.Add);
        Before("narrow load cannot own reference stores", f => f.Graph.OwnerLoad.Type = VT.I32);
        Before("missing original field temporary", f => f.FieldTemps.Clear());
        Before("typed annotation cannot replace original source field", f => f.SourceRead.Type = f.Object);
        Before("source field must belong to exact this owner", f => f.Graph.SourceField.DeclaringType = f.Graph.G.Owner);
        Before("source load uses original this parameter", f => f.Graph.OwnerLoad.In[0].In[0] = f.Graph.G.Input);
        Before("source load exact layout offset", f => f.Graph.OwnerLoad.In[0].In[1].Imm += 8);
        Before("source load must dominate both incoming stores", f =>
        {
            f.Graph.G.Entry.Nodes.Remove(f.Graph.OwnerLoad);
            f.Graph.OwnerLoad.Block = f.Graph.G.Null;
            f.Graph.G.Null.Nodes.Insert(0, f.Graph.OwnerLoad);
        });

        After("another local assignment invalidates immutable owner", f => f.Hir[f.Graph.G.Entry].Statements.Add(
            new HAssign(new HLocal(f.OwnerVariable) { Type = f.OwnerVariable.Type },
                new HConst(null, f.OwnerVariable.Type))));
        After("owner local address escape is retained", f => f.Hir[f.Graph.G.Entry].Statements.Add(
            new HEval(new HAddressOf(new HLocal(f.OwnerVariable) { Type = f.OwnerVariable.Type }))));
        After("owner address-taken metadata changes", f => f.OwnerVariable.AddressTaken = true);
        After("owner variable declaration changes", f => f.OwnerVariable.Type = f.Object);
        After("original materialized assignment removed", f => f.Hir[f.Graph.G.Entry].Statements.Remove(f.OwnerAssignment));
        After("original materialized source expression replaced", f => f.OwnerAssignment.Value = new HConst(null, f.Graph.G.Owner.Sig));
        After("original materialized PC changed", f => f.OwnerAssignment.Address++);
        After("original source field metadata changes", f => f.Graph.SourceField.Offset += 8);
        After("source owner field set changes", f => f.Graph.Holder.Fields = []);
        After("source receiver annotation changes", f => f.SourceRead.Object!.Type = f.Object);
        After("semantic binding replaced by same-typed guess", f =>
            f.Semantics[f.Graph.OwnerLoad] = new SVal(new HLocal(f.OwnerVariable) { Type = f.Graph.G.Owner.Sig }));
        After("source variable becomes a phi after capture", f => f.Phis[f.Graph.OwnerLoad] = f.OwnerVariable);
        After("source variable becomes a frame local after capture", f => f.FrameVars[(0, "mutant")] = f.OwnerVariable);
        After("source load pointer changes after capture", f => f.Graph.OwnerLoad.In[0].In[1].Imm += 8);
        After("source load becomes effectful projection", f => f.Graph.OwnerLoad.Op = Op.Proj);
        After("destination owner variable differs on one edge", f =>
            ((HField)f.ReferenceAssignment.Target).Object = new HLocal(new HVar { Type = f.Graph.G.Owner.Sig })
                { Type = f.Graph.G.Owner.Sig });
        After("one destination field offset differs", f => f.Graph.G.ReferenceStore.In[0].In[1].Imm += 8);
        After("conditional predecessor is still outside this proof", f =>
        {
            f.Graph.G.Reference.Nodes[^1].Op = Op.Branch;
            f.Graph.G.Reference.Succs.Add(f.Graph.G.Null);
        });

        foreach (bool valueHolder in new[] { false, true })
        {
            var graph = new Graph(valueHolder);
            var observations = new List<string>();
            Action<object>? previousObserver = HirBuilder.ManagedJoinReferenceStoreObserver;
            Func<MethodDef, ulong, bool>? previousSite = HirBuilder.ManagedJoinReferenceStoreObserveSite;
            HMethod body;
            try
            {
                HirBuilder.ManagedJoinReferenceStoreObserveSite = (method, pc) =>
                    ReferenceEquals(method, graph.G.Caller) && pc == graph.G.Mark.Addr;
                HirBuilder.ManagedJoinReferenceStoreObserver = value =>
                    observations.Add(System.Text.Json.JsonSerializer.Serialize(value));
                body = graph.G.Build();
            }
            finally
            {
                HirBuilder.ManagedJoinReferenceStoreObserver = previousObserver;
                HirBuilder.ManagedJoinReferenceStoreObserveSite = previousSite;
            }
            string text = HirPrinter.Canonical(body);
            if (body.Problems.Count != 0)
            {
                Console.Error.WriteLine("JOIN_LOCAL_OWNER_FAILURE valueHolder=" + valueHolder);
                foreach (string observation in observations) Console.Error.WriteLine(observation);
                Console.Error.WriteLine(text);
            }
            Check(body.Problems.Count == 0, "actual builder local owner: " + string.Join("; ", body.Problems));
            Check(!text.Contains("WriteBarrier", StringComparison.Ordinal), "actual builder elides only proved marker");
            HAssign[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HField field && ReferenceEquals(field.Field, graph.G.Target)).ToArray();
            Check(stores.Length == 2 && stores.All(a => a.Target is HField { Object: HLocal }) &&
                stores.Any(a => a.Value is HConst { Value: null }), "both original managed branch stores remain");
            HAssign[] ownerReads = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Value is HField field && ReferenceEquals(field.Field, graph.SourceField)).ToArray();
            Check(ownerReads.Length == 1 && ownerReads[0].Address == graph.OwnerLoad.Addr,
                "original owner load remains evaluated once at its original PC");
            HStmt[] entry = body.Blocks.Single(b => b.Id == graph.G.Entry.Id).Statements.ToArray();
            int loadedAt = Array.IndexOf(entry, ownerReads[0]);
            int producedAt = Array.FindIndex(entry, statement =>
                statement is HAssign { Value: HCall call } && ReferenceEquals(call.Method, graph.G.Produce));
            Check(loadedAt >= 0 && producedAt > loadedAt,
                "owner snapshot precedes the original potentially mutating producer call");
            Check(text.Split('\n').Count(line => line.Contains("Produce", StringComparison.Ordinal)) == 1 &&
                text.Split('\n').Count(line => line.Contains("Observe", StringComparison.Ordinal)) == 1,
                "original producer and observer calls retain order and evaluation count");
            graphs++;
        }
        Console.WriteLine($"JOIN_REFERENCE_LOCAL_OWNER_PASS positive={positive} negative={negative} hir_graphs={graphs}");
    }

    private static void CheckReferenceWordContract(Action<bool, string> check)
    {
        int positive = 0, negative = 0;
        HirBuilder Builder(Graph graph)
        {
            var g = graph.G;
            var builder = new HirBuilder(g.Program, new LiftedMethod
            {
                Method = g.Caller, Abi = g.Program.Abi.For(g.Caller, [], []), Function = g.Function,
                Normalization = new NormalizeResult(),
            });
            typeof(HirBuilder).GetMethod("BindParameters", BindingFlags.Instance | BindingFlags.NonPublic)!
                .Invoke(builder, []);
            return builder;
        }
        bool Place(Graph graph, int width = 8)
        {
            object?[] args = [graph.OwnerLoad.In[0], width, null];
            bool accepted = (bool)typeof(HirBuilder).GetMethod("TryManagedThisReferenceWord",
                BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(Builder(graph), args)!;
            return accepted && args[2] is HField { Object: HArg { Index: -1 } } field &&
                ReferenceEquals(field.Field, graph.SourceField) && ReferenceEquals(field.Type, graph.G.Owner.Sig);
        }
        bool AddressUses(Graph graph) => (bool)typeof(HirBuilder).GetMethod("ManagedReferenceWordAddressUses",
            BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(Builder(graph), [graph.OwnerLoad])!;
        void Refuse(string label, Action<Graph> change, bool uses = false)
        {
            var graph = new Graph(valueHolder: true); change(graph);
            check(!(uses ? AddressUses(graph) : Place(graph)), "reference word: " + label); negative++;
        }
        var original = new Graph(valueHolder: true);
        check(Place(original), "reference word: exact original value-this field"); positive++;
        check(AddressUses(original), "reference word: all uses are original address consumers"); positive++;
        check(!Place(new Graph(valueHolder: false)), "reference word: reference-class this is outside projection"); negative++;
        check(!Place(original, 4), "reference word: narrow read is outside projection"); negative++;
        Refuse("boxed header offset", g => g.OwnerLoad.In[0].In[1].Imm = 16);
        Refuse("another native parameter", g => g.OwnerLoad.In[0].In[0] = g.G.Input);
        Refuse("narrow original this", g => g.G.Receiver.Type = VT.I32);
        Refuse("address carries unproved semantics", g => g.OwnerLoad.In[0].Aux = new object());
        Refuse("source owner is not really a value type", g => g.Holder.IsValueType = false);
        Refuse("source owner has the wrong original base", g =>
            g.Holder.BaseType = g.G.Model.Types.Single(t => t.ReflectionName == "System.Object").Sig);
        Refuse("byref-like this", g => g.Holder.IsByRefLike = true);
        Refuse("misaligned source field", g => g.SourceField.Offset++);
        Refuse("duplicate source field", g => g.Holder.Fields = [g.SourceField, g.SourceField]);
        Refuse("source field belongs elsewhere", g => g.SourceField.DeclaringType = g.G.Owner);
        Refuse("extra extent is not one reference word", g => g.Holder.Sizes = new RawTypeSizes(32, -1, 0, 0));
        Refuse("an unknown call consumes the raw word", g =>
        {
            Node call = g.G.Add(g.G.Entry, Op.Call, VT.None, 0x100C, g.OwnerLoad);
            call.Aux = new CallInfo { Target = 0x7777, Slots = [new(ArgSlotKind.IntReg, 0)] };
        }, uses: true);
        Refuse("a whole-word copy keeps its aggregate interpretation", g =>
            g.G.Add(g.G.Entry, Op.Store, VT.None, 0x100C, g.G.Input, g.OwnerLoad), uses: true);
        Refuse("a return keeps its aggregate interpretation", g =>
            g.G.Add(g.G.Entry, Op.Return, VT.None, 0x100C, g.OwnerLoad), uses: true);
        Refuse("a variable address term is not a constant field displacement", g =>
            g.G.ReferenceStore.In[0].In[1] = g.G.Input, uses: true);
        Refuse("an unproved marker is not an admitted address consumer", g =>
            ((CallInfo)g.G.Mark.Aux!).Target = 0x7777, uses: true);
        Console.WriteLine($"MANAGED_THIS_REFERENCE_WORD_PASS positive={positive} negative={negative}");
    }

    private sealed class Graph
    {
        internal readonly JoinReferenceStoreGraphCases.Fixture G = new();
        internal readonly TypeDef Holder;
        internal readonly FieldDef SourceField;
        internal readonly Node OwnerLoad;
        internal Graph(bool valueHolder)
        {
            var model = G.Model;
            if (valueHolder)
            {
                Holder = new TypeDef
                {
                    Index = model.Types.Length, Name = "OwnerStateMachine", Namespace = "JoinBarrierFixture",
                    Assembly = G.Owner.Assembly, Flags = 9, IsValueType = true,
                    BaseType = model.Types.Single(t => t.Namespace == "System" && t.Name == "ValueType").Sig,
                    Sizes = new RawTypeSizes(24, -1, 0, 0),
                };
                Holder.Sig = model.Sigs.TypeDef(Holder);
                model.Types = [.. model.Types, Holder];
                G.Caller.DeclaringType = Holder; Holder.Methods = [G.Caller];
                G.Owner.Methods = [G.Produce, G.Observe];
            }
            else Holder = G.Owner;
            SourceField = new FieldDef
            {
                Index = model.Fields.Length, Name = "RetainedOwner", DeclaringType = Holder,
                Type = G.Owner.Sig, Offset = valueHolder ? 16 : 24, Attrs = 6,
            };
            Holder.Fields = [.. Holder.Fields, SourceField];
            if (!valueHolder) Holder.Sizes = new RawTypeSizes(32, -1, 0, 0);
            model.Fields = [.. model.Fields, SourceField];
            Node address = G.Add(G.Entry, Op.Add, VT.I64, 0x1004, G.Receiver, G.Constant(valueHolder ? 0 : 24));
            OwnerLoad = G.Add(G.Entry, Op.Load, VT.I64, 0x1008, address);
            G.Entry.Nodes.Remove(address); G.Entry.Nodes.Remove(OwnerLoad);
            G.Entry.Nodes.InsertRange(0, [address, OwnerLoad]);
            foreach (Node node in G.Function.Blocks.SelectMany(block => block.Nodes))
                if (node.Op == Op.Add && node.In.Length == 2 && ReferenceEquals(node.In[0], G.Receiver) &&
                    node.In[1].IsConstValue(G.Target.Offset) && !ReferenceEquals(node, address))
                    node.In[0] = OwnerLoad;
        }
    }

    private sealed class Fixture
    {
        internal readonly Graph Graph;
        internal readonly HirBuilder Builder;
        internal readonly TypeSig Object;
        internal readonly HVar OwnerVariable, ValueVariable;
        internal readonly HField SourceRead;
        internal readonly HAssign OwnerAssignment, ReferenceAssignment, NullAssignment;
        internal readonly HExpr ValueRead;
        internal readonly Dictionary<Block, HBlock> Hir;
        internal readonly Dictionary<Node, Sem> Semantics;
        internal readonly Dictionary<HVar, HField> FieldTemps;
        internal readonly Dictionary<Node, HVar> Phis;
        internal readonly Dictionary<(int Offset, string TypeKey), HVar> FrameVars;
        internal readonly HashSet<Node> Materialized;
        internal readonly Dictionary<Node, Proof.StoreWitness> Stores = [];
        internal readonly LayoutCalculator Layouts;
        internal readonly MethodAbi Abi;
        internal Fixture(bool valueHolder = true)
        {
            Graph = new Graph(valueHolder); var g = Graph.G;
            Layouts = g.Program.Layouts; Abi = g.Program.Abi.For(g.Caller, [], []);
            Builder = new HirBuilder(g.Program, new LiftedMethod
            {
                Method = g.Caller, Abi = Abi, Function = g.Function, Normalization = new NormalizeResult(),
            });
            T Get<T>(string name) => (T)typeof(HirBuilder).GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(Builder)!;
            Hir = Get<Dictionary<Block, HBlock>>("_hblock");
            Semantics = Get<Dictionary<Node, Sem>>("_sem");
            FieldTemps = Get<Dictionary<HVar, HField>>("_fieldTemps");
            Phis = Get<Dictionary<Node, HVar>>("_phiVar");
            FrameVars = Get<Dictionary<(int, string), HVar>>("_frameVars");
            Materialized = Get<HashSet<Node>>("_materialize");
            typeof(HirBuilder).GetField("_cfg", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(Builder, new Cfg(g.Function));
            HMethod method = Get<HMethod>("_h");
            Object = g.Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            OwnerVariable = new HVar { Type = g.Owner.Sig, Name = "retainedOwner", Index = 0 };
            ValueVariable = new HVar { Type = Object, Name = "produced", Index = 1 };
            method.Locals.AddRange([OwnerVariable, ValueVariable]);
            foreach (Block block in g.Function.Blocks)
            {
                var hir = new HBlock { Id = block.Id, Scope = block.Scope };
                Hir[block] = hir; method.Blocks.Add(hir);
            }
            SourceRead = new HField
            {
                Object = new HArg(-1) { Type = Graph.Holder.Sig }, Field = Graph.SourceField,
                Type = g.Owner.Sig, DeclaringType = Graph.Holder.Sig,
            };
            OwnerAssignment = new HAssign(new HLocal(OwnerVariable) { Type = g.Owner.Sig }, SourceRead)
                { Address = Graph.OwnerLoad.Addr };
            Hir[g.Entry].Statements.Add(OwnerAssignment);
            FieldTemps[OwnerVariable] = SourceRead;
            Semantics[Graph.OwnerLoad] = new SVal(new HLocal(OwnerVariable) { Type = g.Owner.Sig });
            Materialized.Add(Graph.OwnerLoad);
            ValueRead = new HLocal(ValueVariable) { Type = Object };
            HField Target() => new()
            {
                Object = new HLocal(OwnerVariable) { Type = g.Owner.Sig }, Field = g.Target,
                Type = g.Target.Type, DeclaringType = g.Owner.Sig,
            };
            ReferenceAssignment = new HAssign(Target(), ValueRead) { Address = g.ReferenceStore.Addr };
            NullAssignment = new HAssign(Target(), new HConst(null, g.Target.Type)) { Address = g.NullStore.Addr };
        }
        internal void Capture()
        {
            var g = Graph.G; Stores.Clear();
            MethodInfo capture = typeof(HirBuilder).GetMethod("CaptureManagedJoinLocalOwner",
                BindingFlags.Instance | BindingFlags.NonPublic)!;
            foreach (var (store, assignment, source) in new[]
            {
                (g.NullStore, NullAssignment, NullAssignment.Value),
                (g.ReferenceStore, ReferenceAssignment, ValueRead),
            })
            {
                HBlock hir = Hir[store.Block!];
                hir.Statements.Clear(); hir.Statements.Add(assignment);
                object?[] args = [store, ((HField)assignment.Target).Object!, null, null, null];
                if ((bool)capture.Invoke(Builder, args)!)
                {
                    var bound = (Func<bool>)args[4]!;
                    var witness = Proof.Record(store, assignment, source, (Node)args[2]!, g.Caller, Abi,
                        g.Function, hir, g.Model, Layouts, bound, ownerBinding: (HLocal)args[3]!);
                    if (witness != null) Stores[store] = witness;
                }
                hir.Statements.Add(new HJump(Hir[g.Join]) { Address = store.Block!.Nodes[^1].Addr });
            }
        }
        internal bool Match() => Proof.CanElide(Graph.G.Mark, Graph.G.Mark.In[0], Hir[Graph.G.Join],
            Graph.G.Function, Hir, Stores, false, _ => false);
    }
}
