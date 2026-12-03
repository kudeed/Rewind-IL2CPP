using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>Optional passive observation of the existing primary join-store gates. Default null.</summary>
    public static Action<object>? ManagedJoinReferenceStoreObserver { get; set; }
    /// <summary>Mandatory observation scope: original method and exact mark PC. Default null disables events.</summary>
    public static Func<MethodDef, ulong, bool>? ManagedJoinReferenceStoreObserveSite { get; set; }
    private static long _managedJoinReferenceStoreObservationFailures;
    /// <summary>Passive recorder failures; never a recovery failure.</summary>
    public static long ManagedJoinReferenceStoreObservationFailures =>
        System.Threading.Interlocked.Read(ref _managedJoinReferenceStoreObservationFailures);

    private void ObserveManagedJoinReferenceStore(string gate, Node node, HAssign? assignment)
    {
        var observer = ManagedJoinReferenceStoreObserver;
        var selected = ManagedJoinReferenceStoreObserveSite;
        if (observer == null || selected == null || node.Block is not { } nativeBlock) return;
        // Observers cannot add effects or abort the recovery being measured.
        try
        {
            IEnumerable<Node> calls = node.Op is Op.Call or Op.TailCall ? [node] :
                new[] { nativeBlock }.Concat(nativeBlock.Succs).Distinct().SelectMany(b => b.Nodes)
                    .Where(n => !n.Dead && n.Op is Op.Call or Op.TailCall);
            foreach (Node call in calls.Where(c => selected(_method, c.Addr)).Distinct())
            {
                object? Type(TypeSig? t) => t == null ? null : new
                {
                    key = t.Key, value = t.IsValueType, open = t.ContainsGenericParameter,
                    definition = t.Definition?.ReflectionName,
                };
                object? Expr(HExpr? e, int depth = 0)
                {
                    if (e == null) return null;
                    return new
                    {
                        kind = e.GetType().Name, annotation = Type(e.Type),
                        argument = e is HArg arg ? arg.Index : (int?)null,
                        local = e is HLocal local ? new { local.Variable.Index, declared = Type(local.Variable.Type),
                            local.Variable.AddressTaken } : null,
                        field = e is HField field ? new { field.Field.Index, field.Field.Name, field.Field.Offset,
                            type = Type(field.Field.Type), owner = field.Field.DeclaringType.ReflectionName,
                            declaring = Type(field.DeclaringType) } : null,
                        child = depth >= 2 ? null : e switch
                        {
                            HField f => Expr(f.Object, depth + 1),
                            HTypeExpr typed => Expr(typed.Operand, depth + 1),
                            _ => null,
                        },
                    };
                }
                object Native(Node n) => new
                {
                    n.Id, pc = $"0x{n.Addr:X}", op = n.Op.ToString(), type = n.Type.ToString(), n.Imm,
                    block = n.Block?.Id, n.Dead, auxiliary = n.Aux?.GetType().Name,
                    inputs = n.In.Select(i => new { i.Id, op = i.Op.ToString(), type = i.Type.ToString(), i.Imm, block = i.Block?.Id }).ToArray(),
                    slots = n.Aux is CallInfo ci ? ci.Slots.Select(s => s.ToString()).ToArray() : null,
                };
                object BlockSummary(Block block)
                {
                    _hblock.TryGetValue(block, out HBlock? hir);
                    return new
                    {
                        block.Id, block.Scope, predecessors = block.Preds.Select(b => b.Id).ToArray(),
                        successors = block.Succs.Select(b => b.Id).ToArray(),
                        actual_incoming = _fn.Blocks.Where(b => b.Succs.Contains(block)).Select(b => b.Id).ToArray(),
                        live_phis = block.Phis.Where(n => !n.Dead).Select(Native).ToArray(),
                        first_effects = block.Nodes.Where(n => !n.Dead && n.IsEffect).Take(4).Select(Native).ToArray(),
                        last_effects = block.Nodes.Where(n => !n.Dead && n.IsEffect).TakeLast(4).Select(Native).ToArray(),
                        hir_id = hir?.Id, hir_statements = hir?.Statements.Count,
                        hir_tail = hir?.Statements.TakeLast(3).Select(s => new
                        {
                            kind = s.GetType().Name, pc = $"0x{s.Address:X}",
                            jump_target = s is HJump jump ? jump.Target.Id : (int?)null,
                        }).ToArray(),
                    };
                }
                Sem? semantic = null;
                if (assignment != null && node.In.Length == 2) _sem.TryGetValue(node.In[1], out semantic);
                observer(new
                {
                    gate, method_token = $"0x{_method.Token:X8}", method_index = _method.Index,
                    function = $"0x{_fn.Address:X}", mark_pc = $"0x{call.Addr:X}",
                    node = Native(node), target = Expr(assignment?.Target), source = Expr(assignment?.Value),
                    source_semantic = semantic?.GetType().Name,
                    semantic_expression = semantic is SVal value ? Expr(value.Expr) : null,
                    native_this = _fn.Params.TryGetValue(0, out Node? receiver) ? Native(receiver) : null,
                    abi_this = _abi.This is { } thisAbi ? new { thisAbi.Position, thisAbi.Size, thisAbi.Count,
                        pass = thisAbi.Pass.ToString(), type = Type(thisAbi.Type) } : null,
                    current = BlockSummary(nativeBlock),
                    marker_block = call.Block == null ? null : BlockSummary(call.Block),
                    incoming = call.Block == null ? [] : _fn.Blocks.Where(b => b.Succs.Contains(call.Block)).Select(BlockSummary).ToArray(),
                    captured = _managedJoinStores.Values.Select(p => new
                    { pc = $"0x{p.Store.Addr:X}", block = p.Native.Id, field = p.Field.Name, p.Offset }).ToArray(),
                });
            }
        }
        catch
        {
            // Diagnostics are observational; a recorder failure is not a recovery result.
            System.Threading.Interlocked.Increment(ref _managedJoinReferenceStoreObservationFailures);
        }
    }
}
