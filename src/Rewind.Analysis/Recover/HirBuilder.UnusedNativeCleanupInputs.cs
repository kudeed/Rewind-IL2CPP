using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    internal IReadOnlyList<UnusedNativeCleanupInput> PlanUnusedNativeCleanupInputs()
    {
        var result = new List<UnusedNativeCleanupInput>();
        if (_ptr != 8 || !ReferenceEquals(_fn.Regs, RegisterModel.Arm64)) return result;
        TypedInterfaceIntegerSnapshot.Epoch? epoch = null;
        foreach (Node call in _fn.Blocks.SelectMany(b => b.Nodes))
        {
            if (call is not { Dead: false, Op: Op.Call, Addr: > 0,
                    Aux: CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false } info }) continue;
            NativeCleanupInputDiagnostic.Observe(_fn, _h, call, ChosenCalls.ContainsKey(call), "entry");
            if (ChosenCalls.ContainsKey(call) || _p.Helpers.At(info.Target) != null ||
                _p.RangeOf(info.Target) is not { } range || range.End - range.Start is not (152 or 156 or 188) ||
                !_p.Model.Image.TrySpan(info.Target, 4, out _) || _p.Model.Image.U32(info.Target) != 0xA9BF4FFE)
            {
                NativeCleanupInputDiagnostic.Observe(_fn, _h, call, ChosenCalls.ContainsKey(call), "profile-prefilter-rejected");
                continue;
            }
            var observation = new NativeCallObservation(call.Addr, info.Target, false, false);
            if (_h.UnidentifiedNativeCalls.Count(o => o == observation) != 1)
            {
                NativeCleanupInputDiagnostic.Observe(_fn, _h, call, false, "native-observation-rejected");
                continue;
            }
            string name = $"native_0x{info.Target:X}";
            var matches = _h.Blocks.SelectMany(b => b.Statements.Select(s => (Block: b, Statement: s)))
                .Where(p => p.Statement.Address == call.Addr)
                .Select(p => (p.Block, p.Statement, Native: Native(p.Statement)))
                .Where(p => p.Native is { Remark: false, CertifiedManagedStoreBarrier: false } native && native.Text == name)
                .Take(2).ToArray();
            if (matches.Length != 1)
            {
                NativeCleanupInputDiagnostic.Observe(_fn, _h, call, false, "statement-match-rejected");
                continue;
            }
            var match = matches[0]; HOpaque invocation = match.Native!;
            HBlock[] blocks = [.. _h.Blocks]; HStmt[] statements = [.. match.Block.Statements];
            HExpr[] operands = invocation.Operands, values = [.. operands];
            var type = invocation.Type; string? problem = invocation.Problem;
            HExpr? assignmentTarget = (match.Statement as HAssign)?.Target;
            NativeCallObservation[] observations = [.. _h.UnidentifiedNativeCalls];
            ulong address = call.Addr;
            bool StillEmitted() => !ChosenCalls.ContainsKey(call) &&
                _h.Blocks.SequenceEqual(blocks) && match.Block.Statements.SequenceEqual(statements) &&
                match.Statement.Address == address && ReferenceEquals(Native(match.Statement), invocation) &&
                ((match.Statement as HAssign)?.Target == assignmentTarget) &&
                invocation.Text == name && !invocation.Remark && !invocation.CertifiedManagedStoreBarrier &&
                ReferenceEquals(invocation.Type, type) && invocation.Problem == problem &&
                ReferenceEquals(invocation.Operands, operands) && invocation.Operands.SequenceEqual(values) &&
                _h.UnidentifiedNativeCalls.SequenceEqual(observations);
            epoch ??= TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn);
            if (epoch == null)
            {
                NativeCleanupInputDiagnostic.Observe(_fn, _h, call, false, "epoch-rejected");
                break;
            }
            var proof = UnusedNativeCleanupInput.Capture(_p, _fn, call, StillEmitted, epoch);
            if (proof != null) result.Add(proof);
            NativeCleanupInputDiagnostic.Observe(_fn, _h, call, false,
                proof == null ? "capture-rejected" : "capture-accepted");
        }
        return result;

        static HOpaque? Native(HStmt statement) => statement switch
        {
            HEval evaluation => evaluation.Expression as HOpaque,
            HAssign assignment => assignment.Value as HOpaque,
            _ => null,
        };
    }
}
