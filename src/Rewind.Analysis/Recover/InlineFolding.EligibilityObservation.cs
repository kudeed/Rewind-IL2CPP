using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// One result already obtained by the outer inline search. Descriptor references are observed identities,
/// not a proof or a request to recover a body. A consumer must snapshot only bounded scalar metadata.
/// Null Candidate/SelectedInstance means that this decision did not evaluate that identity.
/// </summary>
public sealed record InlineEligibilityObservation
{
    public required object AnchorMember { get; init; }
    public required TypeDef AnchorOwner { get; init; }
    public TypeSig? AnchorDeclaring { get; init; }
    public required TypeDef RequestedOwner { get; init; }
    public TypeSig? RequestedDeclaring { get; init; }
    public MethodDef? Candidate { get; init; }
    public MethodInst? SelectedInstance { get; init; }
    /// <summary>Address carried by the original HStmt; not an HExpr/member operation PC.</summary>
    public ulong? OriginalStatementPc { get; init; }
    public required string Phase { get; init; }
    public required string Gate { get; init; }
    public int? CodeInstructions { get; init; }
    public int? CompleteTemplateCount { get; init; }
    public string? TemplateShape { get; init; }
    public bool? CacheHit { get; init; }
}

internal sealed partial class InlineFolding
{
    // Separate from discarded-result projection/consumption: an absent candidate in a cached list
    // does not reveal which earlier condition rejected it. The harness owns original-method
    // lifecycle, explicit schemas, per-original budgets and paired hook restoration.
    [ThreadStatic]
    internal static Action<MethodDef, InlineEligibilityObservation>? OuterEligibilityObserver;
    [ThreadStatic]
    internal static Func<MethodDef, TypeDef, ulong?, bool>? OuterEligibilitySelector;
    private static long _outerEligibilityObservationFailures;
    internal static long OuterEligibilityObservationFailures => Interlocked.Read(ref _outerEligibilityObservationFailures);

    private sealed record EligibilityContext(MethodDef Caller, object Anchor, TypeDef Owner,
        TypeSig? Declaring, ulong? StatementPc, Action<MethodDef, InlineEligibilityObservation> Observer,
        Func<MethodDef, TypeDef, ulong?, bool> Selector);

    private EligibilityContext? _eligibilityContext;

    private readonly struct EligibilityScope(InlineFolding owner, EligibilityContext? previous) : IDisposable
    {
        public void Dispose() => owner._eligibilityContext = previous;
    }

    private EligibilityScope EnterEligibility(HMethod method, HStmt statement, object member, TypeDef owner, TypeSig? declaring)
    {
        EligibilityContext? previous = _eligibilityContext;
        // A nested unselected caller must not inherit an outer selected caller's identity.
        _eligibilityContext = null;
        var observer = OuterEligibilityObserver;
        var selector = OuterEligibilitySelector;
        if (observer != null && selector != null)
            _eligibilityContext = new(method.Method, member, owner, declaring,
                statement.Address == 0 ? null : statement.Address, observer, selector);
        return new EligibilityScope(this, previous);
    }

    private void ObserveEligibility(TypeDef requestedOwner, TypeSig? requestedDeclaring, string phase, string gate,
        MethodDef? candidate = null, MethodInst? selectedInstance = null, int? codeInstructions = null,
        int? completeTemplateCount = null, string? templateShape = null, bool? cacheHit = null)
    {
        EligibilityContext? context = _eligibilityContext;
        // Templates used internally while recovering another callee are not observations of the
        // selected caller's candidate eligibility. A nested Pass installs its own exact context.
        if (context == null || !ReferenceEquals(_current, context.Caller)) return;
        try
        {
            if (!context.Selector(context.Caller, requestedOwner, context.StatementPc)) return;
            context.Observer(context.Caller, new InlineEligibilityObservation
            {
                AnchorMember = context.Anchor, AnchorOwner = context.Owner, AnchorDeclaring = context.Declaring,
                RequestedOwner = requestedOwner, RequestedDeclaring = requestedDeclaring,
                Candidate = candidate, SelectedInstance = selectedInstance, OriginalStatementPc = context.StatementPc,
                Phase = phase, Gate = gate, CodeInstructions = codeInstructions,
                CompleteTemplateCount = completeTemplateCount, TemplateShape = templateShape, CacheHit = cacheHit,
            });
        }
        catch { Interlocked.Increment(ref _outerEligibilityObservationFailures); }
    }
}
