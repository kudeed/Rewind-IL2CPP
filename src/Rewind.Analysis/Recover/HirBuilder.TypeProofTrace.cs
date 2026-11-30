using Rewind.Analysis.Ir;
namespace Rewind.Analysis.Recover;
public sealed partial class HirBuilder
{
    public static Action<int, string>? TypeProofTrace;
    private readonly HashSet<string> _typeProofTrace = [];
    private void TraceTypeProof(string proof, Node node, string reason)
    {
        Action<int, string>? observer = TypeProofTrace;
        if (observer == null) return;
        string text = $"TYPE_PROOF {proof} fn=0x{_fn.Address:X} node={node.Id} pc=0x{node.Addr:X} {reason}";
        if (_typeProofTrace.Count < 64 && _typeProofTrace.Add(text)) observer(_method.Index, text);
    }
}
