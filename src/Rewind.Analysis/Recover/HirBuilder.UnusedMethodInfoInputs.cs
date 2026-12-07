using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    internal IReadOnlyList<UnusedMethodInfoInput> PlanUnusedMethodInfoInputs()
    {
        var result = new List<UnusedMethodInfoInput>();
        if (_ptr != 8 || !ReferenceEquals(_fn.Regs, RegisterModel.Arm64)) return result;
        TypedInterfaceIntegerSnapshot.Epoch? epoch = null;
        foreach (var pair in ChosenCalls)
        {
            Node call = pair.Key;
            var selected = pair.Value;
            if (selected.Shift != 0 || call is not { Dead: false, Op: Op.Call,
                    Aux: CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false } })
            {
                UnusedMethodInfoInput.DiagnosticSink?.Invoke(_p, _fn, _h, call, selected.Method, selected.Abi,
                    null, null, "selected-call-shape-rejected");
                continue;
            }
            var matches = _h.Blocks.SelectMany(b => b.Statements).Where(s => s.Address == call.Addr)
                .Select(s => (Statement: s, Invocation: s switch
                {
                    HEval evaluation => evaluation.Expression as HCall,
                    HAssign assignment => assignment.Value as HCall,
                    _ => null,
                })).Where(p => p.Invocation != null && ReferenceEquals(p.Invocation.Method, selected.Method)).Take(2).ToArray();
            UnusedMethodInfoBranchInvocation? branch = null;
            if (matches.Length == 0 && PlanUnusedMethodInfoBranch(call, selected.Method, selected.Abi) is { } nested)
            {
                branch = nested;
                matches = [(nested.Statement, nested.Invocation)];
            }
            if (matches.Length != 1)
            {
                UnusedMethodInfoInput.DiagnosticSink?.Invoke(_p, _fn, _h, call, selected.Method, selected.Abi,
                    null, null, $"statement-match-count:{matches.Length}");
                continue;
            }
            epoch ??= TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn);
            if (epoch == null)
            {
                UnusedMethodInfoInput.DiagnosticSink?.Invoke(_p, _fn, _h, call, selected.Method, selected.Abi,
                    matches[0].Statement, matches[0].Invocation, "epoch-rejected");
                break;
            }
            // The preselected dictionary alone is not evidence. Capture also
            // requires the original, completely typed emitted HCall and freezes
            // its actual receiver/arguments, statement position and metadata.
            bool StillSelected() => ChosenCalls.TryGetValue(call, out var current) && current.Shift == 0 &&
                ReferenceEquals(current.Method, selected.Method) && ReferenceEquals(current.Abi, selected.Abi);
            var sink = UnusedMethodInfoInput.DiagnosticSink;
            Action<string>? diagnostic = sink == null ? null : stage => sink(_p, _fn, _h, call,
                selected.Method, selected.Abi, matches[0].Statement, matches[0].Invocation, stage);
            UnusedMethodInfoInput? proof = UnusedMethodInfoInput.Capture(_p, _fn, _h, call, selected.Method, selected.Abi,
                matches[0].Statement, matches[0].Invocation!, StillSelected, epoch, diagnostic,
                PlanDeclaredInterfacePrimaryInput(call, selected.Method, selected.Abi, matches[0].Invocation!), branch);
            if (proof != null)
            {
                result.Add(proof);
                sink?.Invoke(_p, _fn, _h, call, selected.Method, selected.Abi,
                    matches[0].Statement, matches[0].Invocation, "capture-accepted");
            }
        }
        return result;
    }
}
