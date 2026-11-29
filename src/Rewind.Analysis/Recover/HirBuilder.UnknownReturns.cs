using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// An unidentified call has no proved managed return type. Preserve a live second integer
    /// return as an explicit gap tied to this one call, rather than letting an unbound Proj become
    /// SJunk and disappear from a phi edge. This does not infer a struct or a second managed result.
    /// </summary>
    private void FinishUnidentifiedCall(Node call, HExpr expr, ReturnKind kind, bool tail)
    {
        if (tail || kind != ReturnKind.Integer)
        {
            FinishCall(call, expr, kind, _long, tail);
            return;
        }
        Dictionary<int, Node> projs = Projections(call);
        if (!projs.TryGetValue(CallResult.IntReturn2, out Node? second) || second.Dead || !IsUsed(second))
        {
            FinishCall(call, expr, kind, _long, tail);
            return;
        }

        // Even when only x1 is consumed, the call and its effectful arguments run once at the
        // original instruction. The lane marker depends on the materialized result as a call
        // witness; it never recomputes the target, arguments, or call, and never copies x0 as x1.
        HVar witness = Temp(_long, VT.I64);
        Emit(new HAssign(new HLocal(witness) { Type = _long }, expr), call.Addr);
        if (projs.TryGetValue(CallResult.IntReturn, out Node? first))
            _sem[first] = new SVal(new HLocal(witness) { Type = _long });

        string problem = $"unidentified call at 0x{call.Addr:X}: used integer return lane x1 not recovered";
        Problem(problem);
        HOpaque missing = Site(new HOpaque("unknown_call_return_x1",
            new HLocal(witness) { Type = _long }, new HConst(unchecked((long)call.Addr), _long))
            { Type = _long }, problem);
        HVar lane = Temp(_long, VT.I64);
        Emit(new HAssign(new HLocal(lane) { Type = _long }, missing), call.Addr);
        _sem[second] = new SVal(new HLocal(lane) { Type = _long });
    }
}
