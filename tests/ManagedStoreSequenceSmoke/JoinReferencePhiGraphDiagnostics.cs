using System.Collections;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

// Test-only passive snapshot at the existing production observer call site.
// Does not call witness.Current, CanElide, Record, Eval, Peek or recovery again.
internal static class JoinReferencePhiGraphDiagnostics
{
    internal static IDisposable Install(Func<HirBuilder> current, JoinReferencePhiGraphCases.Fixture fixture) => new Scope(current, fixture);
    private sealed class Scope : IDisposable
    {
        private readonly Action<object>? _previousObserver = HirBuilder.ManagedJoinReferenceStoreObserver;
        private readonly Func<MethodDef, ulong, bool>? _previousSelector = HirBuilder.ManagedJoinReferenceStoreObserveSite;
        internal Scope(Func<HirBuilder> current, JoinReferencePhiGraphCases.Fixture fixture)
        {
            if (_previousObserver != null || _previousSelector != null)
                throw new InvalidOperationException("source Phi test requires an isolated production observation scope");
            HirBuilder.ManagedJoinReferenceStoreObserveSite = (method, pc) =>
                ReferenceEquals(method, fixture.G.Caller) && pc == fixture.G.Mark.Addr;
            HirBuilder.ManagedJoinReferenceStoreObserver = original =>
            {
                HirBuilder builder = current();
                object Field(string name) => typeof(HirBuilder).GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(builder)!;
                var copies = (Dictionary<(Node Phi, Block From), Proof.PhiCopyObservation>)Field("_managedJoinPhiCopies");
                var stores = (Dictionary<Node, Proof.StoreWitness>)Field("_managedJoinStores");
                var hir = (Dictionary<Block, HBlock>)Field("_hblock");
                var sem = (IDictionary)Field("_sem");
                object Semantic(Node node)
                {
                    object? value = sem[node];
                    HExpr? expression = value?.GetType().GetField("Expr", BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance)
                        ?.GetValue(value) as HExpr;
                    expression ??= value?.GetType().GetProperty("Expr", BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance)
                        ?.GetValue(value) as HExpr;
                    return new { node.Id, Op = node.Op.ToString(), Kind = value?.GetType().Name, Expression = Expression(expression) };
                }
                Console.WriteLine("PHI-ACTUAL " + JsonSerializer.Serialize(new
                {
                    Original = original,
                    Semantic = new[] { Semantic(fixture.Selection), Semantic(fixture.Phi) },
                    Copies = copies.Values.Select(copy => new
                    {
                        From = copy.From.Id, To = copy.To.Id, copy.Index, Input = copy.Input.Id,
                        copy.Copy.Address, Value = Expression(copy.Copy.Value), Before = Expression(copy.BeforeCoercion),
                        RetainedIndex = hir.TryGetValue(copy.From, out HBlock? block) ? block.Statements.IndexOf(copy.Copy) : -1,
                    }).ToArray(),
                    Stores = stores.Values.Select(store => new { store.Store.Id, store.Store.Addr,
                        Source = Expression(store.Source), HasPhiSource = store.PhiSource != null,
                        PhiCopies = store.PhiSource?.Copies.Length }).ToArray(),
                    Blocks = new[] { fixture.NullFrom, fixture.CastFrom, fixture.G.Reference, fixture.G.Join }.Select(block => new
                    {
                        block.Id, Statements = hir[block].Statements.Select(statement => new
                        {
                            Kind = statement.GetType().Name, statement.Address,
                            Target = statement is HAssign assignment ? Expression(assignment.Target) : null,
                            Value = statement is HAssign store ? Expression(store.Value) : null,
                        }).ToArray(),
                    }).ToArray(),
                }));
            };
        }
        public void Dispose()
        {
            HirBuilder.ManagedJoinReferenceStoreObserver = _previousObserver;
            HirBuilder.ManagedJoinReferenceStoreObserveSite = _previousSelector;
        }
    }
    private static object? Expression(HExpr? value) => value == null ? null : new
    {
        Kind = value.GetType().Name, Type = value.Type?.Key,
        Local = value is HLocal local ? (int?)local.Variable.Index : null,
        Declared = value is HLocal declared ? declared.Variable.Type.Key : null,
        TypeOperation = value is HTypeExpr operation ? operation.Op.ToString() : null,
    };
}
