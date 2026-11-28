using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private static bool IsMetadata(Sem? value) => value is SRgctx or SKlass or SMethod or SType or SMethodCode or SOriginalInvoker;

    private static bool SameMetadata(Sem a, Sem b)
    {
        static bool Arguments(TypeSig[] a, TypeSig[] b) => a.Select(t => t.Key).SequenceEqual(b.Select(t => t.Key));
        return (a, b) switch
        {
            (SRgctx x, SRgctx y) => ReferenceEquals(x.Items, y.Items) && Arguments(x.ClassArguments, y.ClassArguments) && Arguments(x.MethodArguments, y.MethodArguments),
            (SKlass x, SKlass y) => x.Type.Key == y.Type.Key,
            (SType x, SType y) => x.Type.Key == y.Type.Key,
            (SMethodCode x, SMethodCode y) => SameMetadata(new SMethod(x.Method, x.Inst), new SMethod(y.Method, y.Inst)),
            (SOriginalInvoker x, SOriginalInvoker y) => SameMetadata(x.Method, y.Method),
            (SMethod x, SMethod y) => ReferenceEquals(x.Method, y.Method) &&
                Arguments(x.Inst?.ClassArguments ?? [], y.Inst?.ClassArguments ?? []) && Arguments(x.Inst?.MethodArguments ?? [], y.Inst?.MethodArguments ?? []),
            _ => false,
        };
    }

    private Sem? MetadataInput(Node node, HashSet<Node> visiting)
    {
        if (_sem.TryGetValue(node, out Sem? known) && IsMetadata(known)) return known;
        if (node.Op == Op.Phi) return MergedMetadata(node, visiting);
        // InitFromCodegenSlow returns its original class after completing class
        // setup. This descriptor identity is independent of the call's effects;
        // the call itself still executes at its original point.
        if (node.Op == Op.Proj && node.Imm == CallResult.IntReturn && node.In.Length == 1 &&
            node.In[0] is { Op: Op.Call, Aux: CallInfo { Indirect: false } info } call &&
            _p.Helpers.KindAt(info.Target) == Rewind.Analysis.Runtime.HelperKind.ClassInitSlow &&
            IntAt(call, 0) is { } klass && MetadataInput(klass, visiting) is SKlass originalClass)
            return originalClass;
        if (node.Op is Op.SlotValue or Op.Const)
        {
            Sem value = Peek(node);
            return IsMetadata(value) ? value : null;
        }
        // Only descriptor reads are evaluated here. Ordinary data loads, calls
        // and incomplete runtime-value phis must keep their original ordering.
        if (node.Op != Op.Load || node.In.Length != 1) return null;
        Node address = node.In[0];
        Node owner = address.Op == Op.Add && address.In.Length == 2 && address.In[1].IsConst ? address.In[0] : address;
        if (MetadataInput(owner, visiting) is not { } metadata) return null;
        _sem[owner] = metadata;
        Sem result = Peek(node);
        return IsMetadata(result) ? result : null;
    }

    private Sem? MergedMetadata(Node phi, HashSet<Node> visiting)
    {
        if (phi.In.Length == 0 || visiting.Count >= 32 || !visiting.Add(phi)) return null;
        try
        {
            Sem? common = null;
            foreach (Node input in phi.In)
            {
                if (ReferenceEquals(input, phi)) continue;
                Sem? value = MetadataInput(input, visiting);
                if (value == null || common != null && !SameMetadata(common, value)) return null;
                common ??= value;
            }
            return common;
        }
        finally { visiting.Remove(phi); }
    }
}
