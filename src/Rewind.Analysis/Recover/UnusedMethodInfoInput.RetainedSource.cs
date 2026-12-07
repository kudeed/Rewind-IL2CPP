using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    private static bool CaptureInputSources(ProgramAnalysis program, Function function, Node call,
        MethodDef method, int input, out Func<bool> unchanged)
    {
        unchanged = () => false;
        NativeImage image = program.Model.Image;
        Node root = call.In[input];
        if (PureCapturedPhi(function, root))
        {
            unchanged = () => PureCapturedPhi(function, root);
            return true;
        }
        // A known logical-void class initializer can leave a physical x0 value
        // captured solely by this consumer's hidden MethodInfo lane. This source
        // witness is not authority to ignore the consumer: Capture still requires
        // the exact emitted invocation, full native unused-input proof and epoch.
        if (RuntimeClassConstructorCapture(program, function, root))
        {
            unchanged = () => RuntimeClassConstructorCapture(program, function, root);
            return true;
        }
        // Keep the original scalar/closed-pair ABI and invocation contract. This
        // separate source witness is only for instance calls with no explicit
        // arguments, where the source read's receiver is still the real x0 input.
        if (method.IsStatic || method.Parameters.Length != 0 || input != 1 ||
            call.In.Length != 2 || call.Aux is not CallInfo info || info.Slots.Count != 2 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            info.Slots[1] != new ArgSlot(ArgSlotKind.IntReg, 1)) return false;
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>(); pending.Push(root);
        var proofs = new List<RetainedMethodInfoStoreSource>();
        while (pending.Count != 0)
        {
            Node node = pending.Pop(); if (!seen.Add(node)) continue;
            if (seen.Count > 512 || node.Dead || node.Type != VT.I64 || node.Aux != null) return false;
            if (node.Op == Op.Phi)
            {
                foreach (Node value in node.In) pending.Push(value);
                continue;
            }
            if (node.Op != Op.Select) continue;
            if (proofs.Count >= 16 || RetainedMethodInfoStoreSource.Capture(image, function, call,
                    input, call.In[0], node) is not { } proof) return false;
            proofs.Add(proof);
        }
        var retained = proofs.Select(p => p.Source).ToHashSet();
        if (retained.Count == 0 || !CapturedPhiGraph(function, root, retained)) return false;
        unchanged = () => proofs.All(p => p.Unchanged()) && CapturedPhiGraph(function, root, retained);
        return true;
    }
}
