using System.Collections;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Semantic cache/materialization regressions. No native image or game-specific substitution.
internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private static readonly Type ValueMeaning = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!;
    private static readonly Type ReferenceMeaning = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SRef", true)!;
    private static readonly Type Sem = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.Sem", true)!;
    private static readonly TypeDef Link = DefineLink();
    private static int assertions;
    private static readonly List<object> cases = [];

    private static TypeDef DefineLink()
    {
        var type = new TypeDef { Index = 1, Name = "Link", Assembly = new AssemblyModel { Name = "SnapshotLoopFixture" } };
        type.Sig = new TypeDefSig(type);
        typeof(TypeSig).GetProperty(nameof(TypeSig.Key))!.SetValue(type.Sig, "fixture:Link");
        type.Fields = [new FieldDef { Index = 0, Name = "Next", Type = type.Sig, DeclaringType = type, Attrs = 1 }];
        return type;
    }
    private static void Check(bool condition, string message)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(message);
    }
    private static object Value(HExpr expression) => Activator.CreateInstance(ValueMeaning, Instance, null, [expression], null)!;
    private static object Reference(HLocal local) => Activator.CreateInstance(ReferenceMeaning, Instance, null, [local, local.Type!], null)!;
    private static HExpr Expression(object meaning) => (HExpr)ValueMeaning.GetField("Expr")!.GetValue(meaning)!;
    private static HLocal Local(HVar variable) => new(variable) { Type = variable.Type };

    private sealed class Fixture
    {
        public readonly Function Function = new() { Address = 0x1000, End = 0x1400, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        public readonly Block Header = new() { Id = 1, Start = 0x1100, End = 0x1200 };
        public readonly Block Body = new() { Id = 2, Start = 0x1200, End = 0x1300 };
        public readonly Block Exit = new() { Id = 3, Start = 0x1300, End = 0x1400 };
        public readonly HirBuilder Builder;
        public readonly HMethod Method = new() { Method = new MethodDef { Name = "Walk", DeclaringType = Link } };
        public readonly HBlock Output = new() { Id = 2 };
        public readonly Node Phi, HeaderAddress, HeaderUse, Capture, DirectUse;
        public readonly HLocal Current;
        public readonly HField Before;
        public readonly IDictionary Meanings, PhiVariables, PhiOwners, Positions, HeldProblems;

        public Fixture()
        {
            Function.Blocks.AddRange([Entry, Header, Body, Exit]);
            Entry.Succs.Add(Header); Header.Preds.Add(Entry);
            Header.Succs.AddRange([Body, Exit]); Body.Preds.Add(Header); Exit.Preds.Add(Header);
            Body.Succs.Add(Header); Header.Preds.Add(Body);
            Node initial = Node(Entry, Op.Param, VT.I64);
            Node zero = Node(Entry, Op.Const, VT.I64); zero.Imm = 0;
            Node fieldOffset = Node(Entry, Op.Const, VT.I64); fieldOffset.Imm = 16;
            Node(Entry, Op.Jump, VT.None);
            Phi = Function.NewNode(Op.Phi, VT.I64, Header); Header.Phis.Add(Phi);
            HeaderAddress = Node(Header, Op.Add, VT.I64, Phi, fieldOffset);
            HeaderUse = Node(Header, Op.Load, VT.I64, HeaderAddress);
            Node condition = Node(Header, Op.CmpNe, VT.I1, HeaderUse, zero);
            Node(Header, Op.Branch, VT.None, condition);
            Node bodyAddress = Node(Body, Op.Add, VT.I64, Phi, fieldOffset);
            Capture = Node(Body, Op.Load, VT.I64, bodyAddress);
            DirectUse = Node(Body, Op.Add, VT.I64, Capture, zero);
            Node(Body, Op.Jump, VT.None);
            Node(Exit, Op.Return, VT.None);
            Phi.In = [initial, Capture];
            Builder = (HirBuilder)RuntimeHelpers.GetUninitializedObject(typeof(HirBuilder));
            foreach (FieldInfo field in typeof(HirBuilder).GetFields(Instance))
            {
                Type type = field.FieldType;
                if (type.IsGenericType && type.GetGenericTypeDefinition() is var generic &&
                    (generic == typeof(Dictionary<,>) || generic == typeof(HashSet<>) || generic == typeof(List<>)))
                    field.SetValue(Builder, Activator.CreateInstance(type));
            }
            Set("_fn", Function); Set("_cfg", new Cfg(Function)); Set("_h", Method);
            Set("_cur", Output); Set("_block", Body);
            Method.Blocks.Add(Output);
            Meanings = Dictionary("_sem"); PhiVariables = Dictionary("_phiVar"); PhiOwners = Dictionary("_phiOfVar");
            Positions = Dictionary("_position"); HeldProblems = Dictionary("_heldProblems");
            Reindex();
            Current = Local(Method.NewLocal(Link.Sig, "current"));
            Before = new HField { Object = Current, Field = Link.Fields[0], DeclaringType = Link.Sig, Type = Link.Sig };
            PhiVariables[Phi] = Current.Variable; PhiOwners[Current.Variable] = Phi;
            Meanings[Phi] = Value(Current);
            // A peek reused the same field expression before these native reads were materialized.
            Meanings[HeaderUse] = Value(Before);
            Meanings[Capture] = Value(Before);
            Meanings[DirectUse] = Value(Before);
        }
        public Node Node(Block block, Op operation, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(operation, type, block, inputs);
            node.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(node);
            return node;
        }
        public void Reindex()
        {
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++)
                {
                    Positions[block.Nodes[i]] = i;
                    block.Nodes[i].Addr = block.Start + (ulong)i * 4;
                }
        }
        public void Set(string name, object value) => typeof(HirBuilder).GetField(name, Instance)!.SetValue(Builder, value);
        public IDictionary Dictionary(string name) => (IDictionary)typeof(HirBuilder).GetField(name, Instance)!.GetValue(Builder)!;
        public void Materialize()
        {
            var method = typeof(HirBuilder).GetMethod("Materialize", Instance, null, [typeof(Node), Sem, typeof(bool)], null)!;
            method.Invoke(Builder, [Capture, Value(Before), false]);
        }
        public bool? Depends(Node user, Node definition) =>
            (bool?)typeof(HirBuilder).GetMethod("DependsOnReference", Instance)!.Invoke(Builder, [user, definition]);
        public HExpr Meaning(Node node) => Expression(Meanings[node]!);
        public bool HasProblem(Node node) => HeldProblems.Contains(node) && ((IList)HeldProblems[node]!).Count != 0;
    }

    private static void OwnedLoop()
    {
        var f = new Fixture();
        Check(f.Depends(f.Phi, f.Capture) == false, "a phi's current value does not depend on the future backedge capture");
        Check(f.Depends(f.HeaderUse, f.Capture) == false, "a header read stops at the owned current phi value");
        Check(f.Depends(f.DirectUse, f.Capture) == true, "a direct descendant still depends on the capture");
        Check(f.Depends(f.DirectUse, f.Phi) == true, "the definition itself is recognized before the phi barrier");
        Check(f.Depends(f.Phi, f.Phi) == true, "self identity remains a real definition");
        object originalPhi = f.Meanings[f.Phi]!;
        HExpr originalHeader = f.Meaning(f.HeaderUse);
        f.Materialize();
        Check(!f.HasProblem(f.Phi) && !f.HasProblem(f.HeaderUse), "a later iteration cannot poison already-owned header values");
        Check(ReferenceEquals(f.Meanings[f.Phi], originalPhi), "the current phi meaning is not rebound to the future capture");
        Check(ReferenceEquals(f.Meaning(f.HeaderUse), originalHeader), "the prior header expression keeps its own read");
        Check(f.Meaning(f.Capture) is HLocal, "the actual native load is materialized");
        var saved = (HLocal)f.Meaning(f.Capture);
        Check(!ReferenceEquals(saved.Variable, f.Current.Variable), "the saved field value is distinct from the phi local");
        Check(f.Meaning(f.DirectUse) is HLocal use && ReferenceEquals(use.Variable, saved.Variable), "the dominated true user is rebound to the actual saved value");
        Check(f.Output.Statements.Count == 1 && f.Output.Statements[0] is HAssign assignment &&
            ReferenceEquals(assignment.Value, f.Before) && assignment.Address == f.Capture.Addr,
            "only the original field load is emitted at its native position");
        Check(f.Current.Variable.Type == Link.Sig && !f.Current.Variable.AddressTaken, "no source variable or storage property was mutated");
        cases.Add(new { name = "owned_object_phi_loop", result = "current value retained; actual load descendant rebound" });
    }

    private static void ConservativeCase(string name, Action<Fixture> change)
    {
        var f = new Fixture(); change(f);
        Check(f.Depends(f.HeaderUse, f.Capture) == true, name + " keeps the unproved incoming dependency");
        HExpr original = f.Meaning(f.HeaderUse);
        f.Materialize();
        Check(f.HasProblem(f.HeaderUse), name + " keeps the existing dominance rejection");
        Check(ReferenceEquals(f.Meaning(f.HeaderUse), original), name + " never substitutes a future saved local");
        cases.Add(new { name, result = "conservative rejection retained" });
    }

    private static void IndependentRoutes()
    {
        var direct = new Fixture();
        // Deliberately invalid SSA: another operand reaches a future definition independently of the phi.
        Node futureUse = direct.Node(direct.Header, Op.Add, VT.I64, direct.Capture, direct.Phi);
        direct.Header.Nodes.Remove(futureUse);
        direct.Header.Nodes.Insert(0, futureUse);
        direct.Reindex();
        direct.Meanings[futureUse] = Value(direct.Before);
        Check(direct.Depends(futureUse, direct.Capture) == true, "a phi barrier does not terminate other pending dependency routes");
        direct.Materialize();
        Check(direct.HasProblem(futureUse), "a true non-dominated direct input still rejects");
        var reordered = new Fixture();
        reordered.Body.Nodes.Remove(reordered.DirectUse);
        reordered.Body.Nodes.Insert(reordered.Body.Nodes.IndexOf(reordered.Capture), reordered.DirectUse);
        reordered.Reindex();
        reordered.Materialize();
        Check(reordered.HasProblem(reordered.DirectUse), "same-block use before capture still rejects");
        var intermediate = new Fixture();
        Node wrapper = intermediate.Node(intermediate.Header, Op.Add, VT.I64, intermediate.HeaderAddress.In);
        intermediate.Header.Nodes.Remove(wrapper);
        intermediate.Header.Nodes.Insert(0, wrapper);
        intermediate.HeaderUse.In = [wrapper];
        intermediate.Reindex();
        Check(intermediate.Depends(intermediate.HeaderUse, intermediate.Capture) == false, "an owned intermediate phi also cuts the later iteration");
        cases.Add(new { name = "independent_direct_routes", result = "direct dependency and native order remain mandatory" });
    }

    private static void Main()
    {
        OwnedLoop();
        ConservativeCase("unplanned_phi", f => f.PhiVariables.Remove(f.Phi));
        ConservativeCase("missing_reverse_owner", f => f.PhiOwners.Remove(f.Current.Variable));
        ConservativeCase("wrong_reverse_owner", f => f.PhiOwners[f.Current.Variable] = f.Capture);
        ConservativeCase("different_local_same_type", f => f.PhiVariables[f.Phi] = f.Method.NewLocal(Link.Sig, "current"));
        ConservativeCase("replaced_cached_phi", f => f.Meanings[f.Phi] = Value(new HConst(null, Link.Sig)));
        ConservativeCase("storage_reference_is_not_owned_value", f => f.Meanings[f.Phi] = Reference(f.Current));
        ConservativeCase("address_taken_phi", f => f.Current.Variable.AddressTaken = true);
        ConservativeCase("held_phi", f => f.HeldProblems[f.Phi] = new List<string> { "independent pending input" });
        ConservativeCase("removed_phi", f => f.Header.Phis.Remove(f.Phi));
        ConservativeCase("dead_phi", f => f.Phi.Dead = true);
        ConservativeCase("predecessor_arity_mismatch", f => f.Header.Preds.RemoveAt(1));
        ConservativeCase("stale_cached_type", f => f.Current.Type = new TypeDefSig(Link));
        ConservativeCase("incoming_width_mismatch", f => f.Phi.In[0].Type = VT.I32);
        var empty = new Fixture(); empty.Phi.In = []; empty.Header.Preds.Clear();
        Check(!(bool)typeof(HirBuilder).GetMethod("OwnsReferencePhiValue", Instance)!.Invoke(empty.Builder, [empty.Phi])!,
            "an empty phi never supplies an owned-value boundary");
        IndependentRoutes();
        Console.WriteLine(JsonSerializer.Serialize(new { passed = true, assertions, cases,
            scope = "synthetic native SSA and actual HIR materialization; no native recovery or game acceptance" }));
    }
}
