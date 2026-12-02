using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Only FinishCall can register these: a fresh temporary already assigned the
    // original call's result at the original instruction. This is not a cache of
    // getter expressions and does not authorize evaluating a producer again.
    private sealed record ReceiverSnapshot(Node Producer, Node Projection, HVar Variable,
        HAssign Assignment, HBlock EmittedIn);
    private readonly List<ReceiverSnapshot> _receiverSnapshots = [];
    private readonly Dictionary<ulong, bool> _snapshotReceiverProofs = [];

    private void RecordReceiverSnapshot(Node producer, Node projection, HVar variable, HAssign assignment)
    {
        if (!_building || _peeking != 0 || !ReferenceEquals(_node, producer) ||
            producer.Op != Op.Call || producer.Dead ||
            producer.Aux is not CallInfo { Indirect: false, Intrinsic: null } ||
            projection.Op != Op.Proj || projection.Imm != CallResult.IntReturn ||
            projection.Type != VT.I64 || projection.In.Length != 1 ||
            !ReferenceEquals(projection.In[0], producer) ||
            variable.Type is not TypeDefSig { Definition: { IsValueType: false, IsInterface: false, IsGenericDefinition: false } } ||
            assignment.Value is not HCall { Virtual: false, Constrained: null, Alternatives.Count: 0 } value ||
            !ChosenCalls.TryGetValue(producer, out var chosen) || chosen.Shift != 0 ||
            !ReferenceEquals(chosen.Method, value.Method) || chosen.Abi.ReturnType.Key != variable.Type.Key ||
            assignment.Address != producer.Addr || !_cur.Statements.Contains(assignment)) return;
        _receiverSnapshots.Add(new ReceiverSnapshot(producer, projection, variable, assignment, _cur));
    }

    // A successful, already-emitted ordinary instance call is a nonnull witness.
    // Its native receiver must be the same SSA projection, and both the capture
    // and witness must dominate this use. No newly repaired call can be a witness:
    // its native input still names the stale value, never this projection.
    private bool TryRestoreCapturedReceiver(Node call, Node stale, MethodDef method,
        TypeSig[] classArgs, TypeSig[] methodArgs, bool isVirtual, List<MethodDef>? alternatives,
        Node? receiverOverride, int shift, out HExpr receiver)
    {
        receiver = null!;
        if (Environment.GetEnvironmentVariable("REWIND_NO_CAPTURED_RECEIVER") != null ||
            Environment.GetEnvironmentVariable("REWIND_NO_RECEIVER_PROOF") != null ||
            !_building || _peeking != 0 || !ReferenceEquals(_node, call) ||
            _fn.TryRegions.Count != 0 || call.Block is not { Scope: -1 } ||
            call.Op != Op.Call || call.Dead || _receiverSnapshots.Count == 0 ||
            method.IsStatic || method.IsConstructor || method.IsVirtual || method.IsAbstract ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition ||
            method.DeclaringType.IsInterface || method.DeclaringType.IsValueType ||
            method.Parameters.Length != 0 || classArgs.Length != 0 || methodArgs.Length != 0 ||
            isVirtual || alternatives is { Count: > 0 } || receiverOverride != null || shift != 0 ||
            !ReferenceEquals(Input(call, ArgSlotKind.IntReg, 0), stale) ||
            !_sem.TryGetValue(stale, out Sem? staleMeaning) ||
            staleMeaning is not SVal { Expr: HLocal or HArg or HConst } saved ||
            saved.Expr.Type is not { } staleType ||
            !(IsTypedStaleReceiver(staleType) || IsReceiverScalar(staleType)) ||
            IsAssignable(staleType, method.DeclaringType.Sig) ||
            !ExactSnapshotTarget(call, method)) return false;

        ReceiverSnapshot? match = null;
        Node? checkedAt = null;
        foreach (ReceiverSnapshot candidate in _receiverSnapshots)
        {
            if (!ReferenceEquals(candidate.Variable.Type.Definition, method.DeclaringType) ||
                !SnapshotStillCaptured(candidate) ||
                !SnapshotPrecedes(candidate.Producer, call) ||
                !FindSnapshotWitness(candidate, call, out Node? witness)) continue;
            // Several valid captures are still several possible original objects.
            // Never choose one by recency, its name, or its register number.
            if (match != null) return false;
            match = candidate;
            checkedAt = witness;
        }
        if (match == null) return false;
        receiver = new HLocal(match.Variable) { Type = match.Variable.Type };
        _h.Notes.Add($"captured receiver snapshot at 0x{call.Addr:X} from 0x{match.Producer.Addr:X}, checked at 0x{checkedAt!.Addr:X}");
        return true;
    }

    private bool ExactSnapshotTarget(Node call, MethodDef method)
    {
        if (method.Address == 0 ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Target != method.Address ||
            !_p.Model.MethodsByAddress.TryGetValue(method.Address, out var methods) ||
            methods.Count != 1 || !ReferenceEquals(methods[0], method) ||
            !Arm64ReceiverProof.ExactDirectTransfer(_p.Model.Image, call.Addr, method.Address, false) ||
            _p.RangeOf(method.Address) is not { } range || range.Start != method.Address) return false;
        if (!_snapshotReceiverProofs.TryGetValue(method.Address, out bool proven))
        {
            // Keep the full native proof. A typed local alone never permits
            // dropping the actual incoming receiver or accepting an unknown callee.
            proven = Arm64ReceiverProof.IsUnused(_p.Context, range.Start, range.End,
                arglessThrow: target => _p.Helpers.KindAt(target) == HelperKind.ThrowNullReference);
            if (!proven && Environment.GetEnvironmentVariable("REWIND_NO_TRANSITIVE_RECEIVER") == null)
                proven = Arm64ReceiverProof.IsUnusedThroughCalls(_p.Context, range.Start, range.End, _p.RangeOf,
                    arglessThrow: target => _p.Helpers.KindAt(target) == HelperKind.ThrowNullReference);
            _snapshotReceiverProofs[method.Address] = proven;
        }
        return proven;
    }

    private bool SnapshotStillCaptured(ReceiverSnapshot snapshot)
    {
        if (snapshot.Producer.Dead || snapshot.Projection.Dead ||
            snapshot.Variable.AddressTaken || _phiVar.Values.Contains(snapshot.Variable) ||
            !_sem.TryGetValue(snapshot.Projection, out Sem? meaning) ||
            meaning is not SVal { Expr: HLocal local } || !ReferenceEquals(local.Variable, snapshot.Variable) ||
            !ReferenceEquals(local.Type?.Definition, snapshot.Variable.Type.Definition) ||
            !snapshot.EmittedIn.Statements.Contains(snapshot.Assignment) ||
            snapshot.Assignment.Target is not HLocal target || !ReferenceEquals(target.Variable, snapshot.Variable) ||
            snapshot.Assignment.Value is not HCall ||
            snapshot.Assignment.Address != snapshot.Producer.Addr) return false;
        int assignments = 0;
        bool escaped = false;
        foreach (HBlock block in _hblock.Values)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign { Target: HLocal into } && ReferenceEquals(into.Variable, snapshot.Variable))
            {
                if (!ReferenceEquals(statement, snapshot.Assignment)) return false;
                assignments++;
            }
            FinallyFolding.Visit(statement, expr =>
            {
                if (expr is HAddressOf { Target: HLocal address } &&
                    ReferenceEquals(address.Variable, snapshot.Variable)) escaped = true;
            });
        }
        return assignments == 1 && !escaped;
    }

    private bool SnapshotPrecedes(Node before, Node after)
    {
        if (before.Block is not { Scope: -1 } from || after.Block is not { Scope: -1 } to ||
            !_cfg.IsReachable(from) || !_cfg.IsReachable(to)) return false;
        return ReferenceEquals(from, to)
            ? _position.TryGetValue(before, out int first) && _position.TryGetValue(after, out int last) && first < last
            : _cfg.Dominates(from, to);
    }

    private bool FindSnapshotWitness(ReceiverSnapshot snapshot, Node use, out Node? witness)
    {
        witness = null;
        foreach (var (block, emitted) in _hblock)
        {
            if (block.Scope != -1 || !_cfg.IsReachable(block)) continue;
            foreach (HStmt statement in emitted.Statements)
            {
                HCall? checkedCall = statement switch
                {
                    HAssign { Value: HCall value } => value,
                    HEval { Expression: HCall value } => value,
                    _ => null
                };
                if (checkedCall is not { This: HLocal held, Virtual: false, Constrained: null,
                    ReceiverIndependentTarget: null, Alternatives.Count: 0 } ||
                    !ReferenceEquals(held.Variable, snapshot.Variable) ||
                    checkedCall.Method.IsStatic || checkedCall.Method.IsConstructor ||
                    checkedCall.Method.IsVirtual || checkedCall.Method.IsAbstract ||
                    checkedCall.Method.IsGenericDefinition || checkedCall.MethodArguments.Length != 0 ||
                    !ReferenceEquals(checkedCall.Method.DeclaringType, snapshot.Variable.Type.Definition)) continue;
                foreach (Node native in block.Nodes)
                {
                    if (native.Dead || native.Op != Op.Call || native.Addr != statement.Address ||
                        native.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
                        info.Target != checkedCall.Method.Address ||
                        !ReferenceEquals(Input(native, ArgSlotKind.IntReg, 0), snapshot.Projection) ||
                        !ChosenCalls.TryGetValue(native, out var chosen) || chosen.Shift != 0 ||
                        !ReferenceEquals(chosen.Method, checkedCall.Method) ||
                        !SnapshotPrecedes(snapshot.Producer, native) || !SnapshotPrecedes(native, use) ||
                        !Arm64ReceiverProof.ExactDirectTransfer(_p.Model.Image, native.Addr, checkedCall.Method.Address, false))
                        continue;
                    witness = native;
                    return true;
                }
            }
        }
        return false;
    }
}
