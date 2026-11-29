using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record CopyInitialization(Node Node, TypeSig Type, HBlock Block, HEval Statement);
    private readonly Dictionary<Node, CopyInitialization> _copyInitializations = [];
    private readonly HashSet<Node> _usedCopyInitializations = [];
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
                if (at.Dead || at.Block == null || boundary.Type.ContainsGenericParameter ||
                    !ReferenceEquals(boundary.Type.Definition, type) ||
                    !boundary.Block.Statements.Contains(boundary.Statement) ||
                    !_cfg.IsReachable(at.Block) || !_cfg.Dominates(at.Block, call.Block)) continue;
                if (ReferenceEquals(at.Block, call.Block) && (!_position.TryGetValue(at, out int before) ||
                    !_position.TryGetValue(call, out int after) || before >= after)) continue;
                found = at;
                break;
            }
            if (found == null) return false;
            selected.Add(found);
        }
        boundaries = selected.ToArray();
        return true;
    }

    private void SettleCopyInitializations()
    {
        foreach (CopyInitialization boundary in _copyInitializations.Values)
            if (!_usedCopyInitializations.Contains(boundary.Node))
                boundary.Block.Statements.Remove(boundary.Statement);
    }
}
