using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Planning can inspect arithmetic before its input call has been translated.
    /// A Proj is then SJunk, and its cached conversions/pointer arithmetic are
    /// provisional too. Once the original call is about to bind that projection,
    /// recompute only pure consumers. Memory reads, effects and phi bindings keep
    /// their original scheduling and meanings.
    /// </summary>
    private void ForgetUnboundCallConsumers(Node projection)
    {
        if (!_sem.TryGetValue(projection, out Sem? meaning) || meaning is not SJunk) return;
        var pending = new Queue<Node>();
        var seen = new HashSet<Node> { projection };
        pending.Enqueue(projection);
        while (pending.Count != 0)
        {
            Node producer = pending.Dequeue();
            if (!_uses.TryGetValue(producer, out List<Node>? users)) continue;
            foreach (Node user in users)
            {
                if (user.IsEffect || user.Op == Op.Phi || !seen.Add(user)) continue;
                _sem.Remove(user);
                // These diagnostics/reads belonged to the discarded speculative
                // computation. Re-evaluation records every still-invalid input.
                _heldProblems.Remove(user);
                _heldUnder.Remove(user);
                _heldPhiReads.Remove(user);
                pending.Enqueue(user);
            }
        }
    }
}
