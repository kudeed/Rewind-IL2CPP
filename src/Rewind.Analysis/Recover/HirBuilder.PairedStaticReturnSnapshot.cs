using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // MaterializeParts snapshots the short payload of the original high-word
    // load. CoalesceCopies can fold the low SVal into its phi, but deliberately
    // leaves this snapshot in place. Only this exact static readonly tail may
    // consume three assignments; ordinary call-result edges still consume two.
    private HExpr? PairedStaticReturnSnapshot(Block predecessor, HBlock block,
        Node low, Node high, TypeSig type, FieldSlot reference, FieldSlot token,
        HVar lowVar, HVar highVar)
    {
        int at = block.Statements.Count - 4;
        if (at < 0 ||
            block.Statements[at] is not HAssign { Target: HLocal lowTarget } lowCopy ||
            block.Statements[at + 1] is not HAssign { Target: HLocal saved } snapshot ||
            block.Statements[at + 2] is not HAssign { Target: HLocal highTarget } highCopy ||
            !ReferenceEquals(lowTarget.Variable, lowVar) || !ReferenceEquals(highTarget.Variable, highVar) ||
            ReferenceEquals(saved.Variable, lowVar) || ReferenceEquals(saved.Variable, highVar) ||
            saved.Variable.AddressTaken || saved.Type?.Key != token.Type.Key || saved.Variable.Type?.Key != token.Type.Key ||
            snapshot.Value is not HField ||
            lowCopy.Address != low.Addr || snapshot.Address != high.Addr ||
            highCopy.Address != predecessor.Terminator!.Addr ||
            PairedReturnLane(highCopy.Value, true) is not HLocal copied ||
            !ReferenceEquals(copied.Variable, saved.Variable) || copied.Type?.Key != token.Type.Key ||
            !_sem.TryGetValue(high, out Sem? semantic) || semantic is not SParts { Size: 8, Parts.Count: 1 } parts ||
            parts.Parts[0] is not { Offset: 0, Size: 2, Value: HLocal captured } ||
            !ReferenceEquals(captured.Variable, saved.Variable) || captured.Type?.Key != token.Type.Key ||
            _fn.Blocks.Sum(b => b.Nodes.Count(n => ReferenceEquals(n, low))) != 1 ||
            _fn.Blocks.Sum(b => b.Nodes.Count(n => ReferenceEquals(n, high))) != 1 ||
            PairedStaticReturnSource(predecessor, low, high, type, reference, token,
                lowCopy.Value, snapshot.Value) is not { } source) return null;

        // The native high load already has only the return phi as a user. Also
        // bind the materialized HIR temporary: no extra definition, address use,
        // handler use, or another copy may lose its source when this tail folds.
        int mentions = 0;
        foreach (HBlock current in _hblock.Values)
        foreach (HStmt statement in current.Statements)
        {
            if (!ConstructorFolding.Mentions(statement, saved.Variable)) continue;
            if (!ReferenceEquals(current, block) ||
                (!ReferenceEquals(statement, snapshot) && !ReferenceEquals(statement, highCopy))) return null;
            mentions++;
        }
        return mentions == 2 ? source : null;
    }
}
