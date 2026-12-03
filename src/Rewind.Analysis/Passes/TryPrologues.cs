using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Passes;

/// <summary>
/// Stack stores at the very start of a try statement, before anything in it can raise an exception, belong to
/// the code before it.
///
/// With table-driven exception handling (AArch64: Itanium landing pads) only calls raise exceptions. The handler
/// is entered from the try statement's gate, as if an exception could come before the first instruction; a
/// value the protected code stores first thing - the variable of a using statement, the address of it that the
/// shared finally code reads - then looks unset on the handler's way. Nothing between the gate and the first call
/// can be skipped by an exception, so those stores are made before the gate: the handler sees them, as the
/// program does.
/// </summary>
public static class TryPrologues
{
    public static bool Run(Function fn, Func<Node, bool>? outsideNativeCatch = null)
    {
        if (fn.TryRegions.Count == 0 || !fn.Params.TryGetValue(fn.Regs.StackPointer, out Node? sp0)) return false;
        bool OnStack(Node address) =>
            ReferenceEquals(address, sp0) || (address.Op == Op.Add && ReferenceEquals(address.In[0], sp0) && address.In[1].IsConst);
        bool changed = false;
        foreach (var (gate, _) in fn.TryGates().ToList())
        {
            Block body = gate.Succs[1];
            if (body.Preds.Count != 1 || !ReferenceEquals(body.Preds[0], gate) || body.Phis.Count != 0) continue;
            var moved = new List<Node>();
            var inside = new HashSet<Node>(body.Nodes);
            foreach (Node n in body.Nodes)
            {
                if (n.Dead) continue;
                // Address arithmetic, and reads and writes of the stack, in their order.
                bool available = n.In.All(i => !inside.Contains(i) || moved.Contains(i));
                // Constants inserted by lifetime splitting are declarations, not
                // exception boundaries. On AArch64 the Itanium landing-pad table
                // is entered by calls, not an ordinary LDR; retain every prefix
                // read in original order before its first call. Atomic/volatile
                // intrinsics remain Calls and are never moved by this rule.
                bool ordinaryArm64Load = ReferenceEquals(fn.Regs, RegisterModel.Arm64) &&
                    n.Op == Op.Load && n.Aux == null && n.In.Length == 1;
                // The region planner works at basic-block granularity. A first
                // call may precede the original LSDA protected interval. Only an
                // exact native call-site certificate permits it outside this
                // outermost gate; its result and following stores keep order.
                bool outsideCall = gate.Scope == -1 && n.Op == Op.Call &&
                    outsideNativeCatch?.Invoke(n) == true;
                bool outsideResult = n.Op == Op.Proj && n.In.Length == 1 &&
                    n.In[0].Op == Op.Call && moved.Contains(n.In[0]);
                // Bit truncation cannot throw or skip a following parked-address
                // store. Preserve its original place among the prefix reads.
                bool wordTruncation = n is { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } && n.In[0].Type == VT.I64;
                bool move = available && (outsideCall || outsideResult || wordTruncation || n.Op == Op.Const ||
                                          n.Op == Op.Add && n.Type == VT.I64 && n.In[1].IsConst ||
                                          n.Op is Op.Store or Op.Load && OnStack(n.In[0]) ||
                                          ordinaryArm64Load);
                if (!move) break;
                moved.Add(n);
            }
            if (!moved.Any(n => n.Op == Op.Store)) continue;
            // The TryEntry predicate is the artificial exceptional fork.
            // Put preparation before it as well as before the branch, so an
            // enclosing gate can move this prefix out in its own turn.
            int at = gate.Terminator is { In.Length: 1 } branch
                ? gate.Nodes.IndexOf(branch.In[0]) : -1;
            if (at < 0) continue;
            foreach (Node n in moved)
            {
                body.Nodes.Remove(n);
                n.Block = gate;
                gate.Nodes.Insert(at++, n);
            }
            changed = true;
        }
        return changed;
    }
}
