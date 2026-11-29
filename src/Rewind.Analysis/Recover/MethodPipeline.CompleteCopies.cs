using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    private sealed record CompleteCopyBody(string Hir, string NativeCalls, string OriginalCalls);
    private readonly Dictionary<(ulong Address, MethodDef Method), CompleteCopyBody?> _completeCopyBodies = [];
    private readonly Dictionary<object, int> _completeCopyMembers = new(ReferenceEqualityComparer.Instance);
    private bool _completeCopyActive;
    private readonly Dictionary<ulong, string?> _completeRawCalls = [];

    private bool VerifyCompleteCopy(ulong address, MethodDef method, MethodInst? named, ulong[] originals, bool initializersEstablished = false)
    {
        // Generic wrappers and raw full-sharing bodies have distinct ABIs. This proof currently admits
        // ordinary registered definitions only; a descriptor does not supply missing body provenance.
        if (_completeCopyActive || named != null || !CompleteBodyIdentity.Eligible(method, initializersEstablished)) return false;
        _completeCopyActive = true;
        var verifier = _program.NamedVerifier;
        var initializedVerifier = _program.InitializedNamedVerifier;
        _program.NamedVerifier = null;
        _program.InitializedNamedVerifier = null;
        (HashSet<GenericParam>? own, HashSet<GenericParam>? references, HashSet<GenericParam>? values) =
            (HirBuilder.OwnParameters, _program.Layouts.ReferenceParameters, HirBuilder.RuntimeValueParameters);
        (HirBuilder.OwnParameters, _program.Layouts.ReferenceParameters, HirBuilder.RuntimeValueParameters) = (null, null, null);
        ForgetOpen();
        try
        {
            foreach (ulong original in originals)
            {
                if (original == 0 || original == address ||
                    !_program.Model.MethodsByAddress.TryGetValue(original, out List<MethodDef>? registered) ||
                    !registered.Contains(method)) continue;
                CompleteCopyBody? ownBody = CompleteBody(original, method);
                if (ownBody == null) continue;
                CompleteCopyBody? copyBody = CompleteBody(address, method);
                if (copyBody != null && copyBody == ownBody) return true;
            }
            return false;
        }
        catch (Exception exception) when (exception is not OutOfMemoryException and not StackOverflowException)
        {
            // An unsupported recovery is no proof. The caller retains its ordinary unknown-call path.
            return false;
        }
        finally
        {
            (HirBuilder.OwnParameters, _program.Layouts.ReferenceParameters, HirBuilder.RuntimeValueParameters) = (own, references, values);
            ForgetOpen();
            _program.NamedVerifier = verifier;
            _program.InitializedNamedVerifier = initializedVerifier;
            _completeCopyActive = false;
        }
    }

    private CompleteCopyBody? CompleteBody(ulong address, MethodDef method)
    {
        var key = (address, method);
        if (_completeCopyBodies.TryGetValue(key, out CompleteCopyBody? kept)) return kept;
        _completeCopyBodies[key] = null; // recursive questions cannot prove themselves
        ulong bound = _program.SizeBound(address);
        if (bound is 0 or > 32768 || _program.Model.Image.SectionAt(address) is not { IsExecutable: true })
            return null;
        LiftedMethod lifted = Lift(method, [], [], address);
        if (!lifted.Abi.Known || lifted.Abi.UsesFullGenericSharing || lifted.Function.Problems.Count != 0 ||
            lifted.Function.TryRegions.Count != 0 || !_completeRawCalls.TryGetValue(address, out string? originalCalls) ||
            originalCalls == null) return null;
        // BuildCore retains actual field accesses instead of rewriting them to accessor calls.
        HMethod body = BuildCore(lifted);
        if (lifted.Function.Problems.Count != 0 || body.Problems.Count != 0) return null;
        FlagMarkers(body);
        string? hir = CompleteBodyIdentity.Key(body, _completeCopyMembers);
        if (hir == null) return null;
        // Equal HIR cannot hide different native callees behind a pre-existing broad alias or helper
        // name. This is an additional rejection gate, never an acceptance fingerprint on its own.
        string calls = string.Join("\n", lifted.Function.Blocks.SelectMany(b => b.Nodes)
            .Where(n => !n.Dead && n.Op is Op.Call or Op.TailCall)
            .Select(n => n.Aux is CallInfo call
                ? $"{call.Target:X16}|{call.Indirect}|{call.NoReturn}|{call.Intrinsic}"
                : "unknown")
            .OrderBy(s => s, StringComparer.Ordinal));
        if (calls.Split('\n').Any(s => s == "unknown")) return null;
        return _completeCopyBodies[key] = new CompleteCopyBody(hir, calls, originalCalls);
    }

    private void ObserveCompleteCopyLift(Function function)
    {
        if (!_completeCopyActive) return;
        var calls = new List<string>();
        foreach (Node node in function.Blocks.SelectMany(b => b.Nodes))
        {
            if (node.Dead || node.Op is not (Op.Call or Op.TailCall)) continue;
            if (node.Aux is not CallInfo call || (!call.Indirect && call.Intrinsic == null &&
                _program.Resolve(call.Target).Helper?.Kind == HelperKind.ClassInit))
            {
                // Running a user cctor is an observable effect even if normalization later removes
                // its lazy-init diamond. Supporting it requires an ordered initialization proof.
                _completeRawCalls[function.Address] = null;
                return;
            }
            calls.Add($"{call.Target:X16}|{call.Indirect}|{call.NoReturn}|{call.Intrinsic}");
        }
        calls.Sort(StringComparer.Ordinal);
        _completeRawCalls[function.Address] = string.Join("\n", calls);
    }

}
