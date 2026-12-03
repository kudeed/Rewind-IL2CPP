using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record CopyInitialization(Node Node, TypeSig Type, HBlock Block, HEval Statement);
    private readonly Dictionary<Node, CopyInitialization> _copyInitializations = [];
    private MethodDef? _classConstructorRunner;
    private bool _lookedForClassConstructorRunner;

    private MethodDef? ClassConstructorRunner()
    {
        if (_lookedForClassConstructorRunner) return _classConstructorRunner;
        _lookedForClassConstructorRunner = true;
        TypeDef? owner = _m.FindType("System.Runtime.CompilerServices.RuntimeHelpers");
        TypeDef? handle = _m.FindType("System.RuntimeTypeHandle");
        TypeDef? root = _m.FindType("System.Object");
        if (owner == null || handle == null || root == null ||
            !ReferenceEquals(owner.Assembly, root.Assembly) || !ReferenceEquals(handle.Assembly, root.Assembly) ||
            owner.GenericParameters.Length != 0 || owner.Methods.Any(m => m.Name == ".cctor") ||
            root.Methods.Any(m => m.Name == ".cctor")) return null;
        MethodDef[] candidates = owner.Methods.Where(m => m.Name == "RunClassConstructor" && m.IsStatic &&
            m.GenericParameters.Length == 0 && m.ReturnType.IsVoid && m.Parameters.Length == 1 &&
            ReferenceEquals(m.Parameters[0].Type, handle.Sig)).ToArray();
        return _classConstructorRunner = candidates.Length == 1 ? candidates[0] : null;
    }

    private bool EmitCopyInitializationBoundary(Node call)
    {
        if (!_l.Normalization.CopyInitializations.TryGetValue(call, out TypeSig? type)) return false;
        if (ClassConstructorRunner() is not { } runner) return true; // no caller may rely on this boundary
        var token = new HTypeExpr(HTypeOp.TypeToken, type, null) { Type = runner.Parameters[0].Type };
        var statement = new HEval(new HCall
        {
            Method = runner, Arguments = [token], Type = _void,
        });
        // Keep a real, ordered statement as the anchor: later captures may insert statements before
        // this point, so an integer list index would not preserve the native initialization order.
        Emit(statement, call.Addr);
        _copyInitializations[call] = new(call, type, _cur, statement);
        return true;
    }

    private bool CopyInitializationPrecedes(CopyInitialization boundary, Node call)
    {
        Node at = boundary.Node;
        if (_cfg == null || call.Block == null || !_cfg.IsReachable(call.Block) ||
            at.Dead || at.Block == null || boundary.Type.ContainsGenericParameter ||
            !boundary.Block.Statements.Contains(boundary.Statement) ||
            !_cfg.IsReachable(at.Block) || !_cfg.Dominates(at.Block, call.Block)) return false;
        return !ReferenceEquals(at.Block, call.Block) || _position.TryGetValue(at, out int before) &&
            _position.TryGetValue(call, out int after) && before < after;
    }

    private IEnumerable<TypeDef> CopyInitializedOwners(Node call)
    {
        // A preserved runtime class-initialization boundary supplies an exact declaration even
        // when the copied static function receives only integer pieces of value-type arguments.
        // This only nominates an owner; complete body identity still decides every candidate.
        foreach (CopyInitialization boundary in _copyInitializations.Values)
            if (boundary.Type.Definition is { GenericParameters.Length: 0 } owner &&
                CopyInitializationPrecedes(boundary, call)) yield return owner;
    }

    private bool CopyInitializersEstablished(Node call, MethodDef method, out Node[] boundaries)
    {
        boundaries = [];
        if (_cfg == null || call.Block == null || !_cfg.IsReachable(call.Block)) return false;
        var selected = new List<Node>();
        var seen = new HashSet<TypeDef>();
        for (TypeDef? type = method.DeclaringType; type != null; type = type.BaseType?.Definition)
        {
            if (!seen.Add(type) || seen.Count > 32 || type.GenericParameters.Length != 0) return false;
            if (!type.Methods.Any(m => m.Name == ".cctor")) continue;
            Node? found = null;
            foreach (CopyInitialization boundary in _copyInitializations.Values)
            {
                Node at = boundary.Node;
                if (!ReferenceEquals(boundary.Type.Definition, type) ||
                    !CopyInitializationPrecedes(boundary, call)) continue;
                found = at;
                break;
            }
            if (found == null) return false;
            selected.Add(found);
        }
        boundaries = selected.ToArray();
        return true;
    }

    // A comparison may expand a real small call only while every implicit class initializer
    // is already represented by its exact, still-ordered runtime boundary in the caller.
    internal bool PreservesCopyInitializersBefore(HMethod body, Node native, HCall call)
    {
        if (native.Dead || native.Op != Op.Call || native.Block == null ||
            !_hblock.TryGetValue(native.Block, out HBlock? callBlock) || !body.Blocks.Contains(callBlock) ||
            !CopyInitializersEstablished(native, call.Method, out Node[] boundaries)) return false;
        var sites = callBlock.Statements.Where(statement =>
        {
            bool contains = false;
            FinallyFolding.Visit(statement, expression => contains |= ReferenceEquals(expression, call));
            return contains;
        }).ToArray();
        if (sites.Length != 1) return false;
        foreach (Node marker in boundaries)
        {
            if (!_copyInitializations.TryGetValue(marker, out CopyInitialization? boundary) ||
                !_l.Normalization.CopyInitializationCalls.TryGetValue(marker, out var original) ||
                !PreservesCopyInitialization(body, original.Site, original.Target)) return false;
            if (ReferenceEquals(boundary.Block, callBlock))
            {
                if (callBlock.Statements.IndexOf(boundary.Statement) >= callBlock.Statements.IndexOf(sites[0])) return false;
                continue;
            }
            // Recheck final HIR dominance as well as the original CFG; later folding may change
            // blocks, and a marker that merely survives somewhere is insufficient.
            var pending = new Stack<HBlock>();
            var visited = new HashSet<HBlock>();
            pending.Push(body.Blocks[0]);
            while (pending.TryPop(out HBlock? block))
            {
                if (ReferenceEquals(block, boundary.Block) || !visited.Add(block)) continue;
                if (!body.Blocks.Contains(block) || visited.Count > 512 || ReferenceEquals(block, callBlock)) return false;
                if (block.Statements.Count == 0) return false;
                switch (block.Statements[^1])
                {
                    case HJump jump: pending.Push(jump.Target); break;
                    case HBranch branch: pending.Push(branch.WhenTrue); pending.Push(branch.WhenFalse); break;
                    case HSwitch choice:
                        foreach (HBlock target in choice.Targets) pending.Push(target);
                        pending.Push(choice.Default);
                        break;
                    case HReturn or HThrow: break;
                    default: return false;
                }
            }
        }
        return true;
    }

    internal bool PreservesCopyInitialization(HMethod body, ulong site, ulong target)
    {
        int found = 0;
        foreach (var (marker, source) in _l.Normalization.CopyInitializationCalls)
        {
            if (source.Site != site || source.Target != target) continue;
            if (!_copyInitializations.TryGetValue(marker, out CopyInitialization? boundary) || marker.Dead ||
                !body.Blocks.Contains(boundary.Block) || !boundary.Block.Statements.Contains(boundary.Statement) ||
                boundary.Statement.Expression is not HCall call || !ReferenceEquals(call.Method, ClassConstructorRunner()) ||
                call.This != null || call.Virtual || call.Constrained != null || call.DeclaringType != null ||
                call.ReceiverIndependentTarget != null || call.NativeCopyTarget != null || call.Alternatives.Count != 0 || call.Type?.IsVoid != true ||
                call.MethodArguments.Length != 0 || call.Arguments.Length != 1 ||
                call.Arguments[0] is not HTypeExpr { Op: HTypeOp.TypeToken, Operand: null } token ||
                !ReferenceEquals(token.Target, boundary.Type) || !ReferenceEquals(token.Type, call.Method.Parameters[0].Type))
                return false;
            found++;
        }
        return found == 1;
    }
}
