using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal sealed partial class ManagedValueReadBoundary
{
    private Func<bool>? InitializationMetadata(MethodDef method, TypeSig target)
    {
        if (!ReferenceEquals(FrameworkClassConstructor.MethodFor(program.Model), method) ||
            method.Parameters is not [var parameter] || parameter.Type.Definition is not { } handle ||
            target.Definition is not { } initialized) return null;
        bool referenceOnly = FrameworkClassConstructor.IsReferenceOnly(program.Model, method);
        if (MetadataEpoch(referenceOnly ? [] : [method], [method.DeclaringType, handle, initialized]) is not { } metadata)
            return null;
        // The declaration-only object deliberately has no original method-table
        // entry. Bind that exact per-model object, not a same-named substitute.
        int index = method.Index, pindex = parameter.Index, position = parameter.Position;
        uint token = method.Token, ptoken = parameter.Token;
        ulong address = method.Address, adjustor = method.AdjustorThunk;
        ushort flags = method.Flags, impl = method.ImplFlags, slot = method.Slot, attrs = parameter.Attrs;
        TypeDef owner = method.DeclaringType; TypeSig returned = method.ReturnType, parameterType = parameter.Type;
        string name = method.Name;
        ParamDef[] parameters = method.Parameters; GenericParam[] generic = method.GenericParameters;
        return () => metadata() && ReferenceEquals(FrameworkClassConstructor.MethodFor(program.Model), method) &&
            FrameworkClassConstructor.IsReferenceOnly(program.Model, method) == referenceOnly &&
            method.Index == index && method.Token == token && method.Address == address && method.AdjustorThunk == adjustor &&
            method.Flags == flags && method.ImplFlags == impl && method.Slot == slot && method.Name == name &&
            ReferenceEquals(method.DeclaringType, owner) && ReferenceEquals(method.ReturnType, returned) &&
            ReferenceEquals(method.Parameters, parameters) && parameters is [var actual] && ReferenceEquals(actual, parameter) &&
            parameter.Index == pindex && parameter.Token == ptoken && parameter.Position == position && parameter.Attrs == attrs &&
            ReferenceEquals(parameter.Type, parameterType) && ReferenceEquals(method.GenericParameters, generic) && generic.Length == 0;
    }

    private ManagedValueReadInitialization? CalleeInitialization(HMethod core,
        UnusedMethodInfoInput.ReadBoundaryInitializationEdge edge)
    {
        HEval[] candidates = core.Blocks.SelectMany(b => b.Statements).OfType<HEval>()
            .Where(s => s.Address == edge.Address).ToArray();
        return candidates is [var statement] ? ManagedValueReadInitialization.Capture(program.Model, core,
            statement, edge, InitializationMetadata) : null;
    }

    // Consumed only with a complete original public reader. A private chain of
    // explicit jumps may separate the effect from the read, but no evaluation,
    // exception boundary, or alternate entrance may occur between them.
    private bool CallerInitialization(HMethod body, HBlock guard, HAssign source, BodyProof reader,
        out CallerReadInitialization? prefix)
    {
        prefix = null;
        if (reader.Initialization == null) return true;
        if (CallerInitializationRoute.Capture(body, guard, source) is not { } route ||
            UnusedMethodInfoInput.CaptureReadBoundaryInitialization(program, body.Method, route.Statement.Address) is not { } native ||
            ManagedValueReadInitialization.Capture(program.Model, body, route.Statement, native, InitializationMetadata) is not { } found ||
            !ManagedValueReadInitialization.Same(found, reader.Initialization)) return false;
        prefix = new(found, route);
        return prefix.Current();
    }

    private sealed class CallerReadInitialization(ManagedValueReadInitialization effect, CallerInitializationRoute route)
    {
        internal HEval Statement => effect.Statement;
        internal HBlock Block => route.Block;
        internal bool Current() => effect.Current() && route.Current();
    }

    private static ulong RemoveReadPrefix(HBlock guard, HAssign source, CallerReadInitialization? initialization)
    {
        // All proofs are current immediately before this existing transaction.
        // An absent initialization preserves the old source/null rewrite exactly.
        ulong address = initialization?.Statement.Address ?? source.Address;
        guard.Statements.RemoveRange(guard.Statements.Count - 2, 2);
        // The effect can belong to an earlier block. Retain every original jump;
        // remove exactly that effect, not a preceding statement in the read block.
        if (initialization != null) initialization.Block.Statements.Remove(initialization.Statement);
        return address;
    }

    // This is only an ordering/CFG certificate. It does not establish that an
    // HEval is an initializer or authorize replacing it: the caller above also
    // requires the complete native, metadata, and public-reader contracts.
    internal sealed class CallerInitializationRoute
    {
        private sealed record Part(HBlock Block, int Scope, HJump Jump, HBlock Target, ulong Address);
        private sealed record Region(HTryRegion Value, int Index, int Outer, HBlock Entry,
            HBlock Handler, HVar? Exception, TypeSig? ExceptionType, bool Finally);
        private sealed record State(MethodDef Owner, HBlock Entry, HBlock Initializer, HEval Effect,
            HExpr Expression, ulong EffectAddress, int Scope, HExpr? SourceTarget, HExpr SourceValue,
            ulong SourceAddress, HBranch Branch, HExpr Condition, ulong BranchAddress,
            HBlock WhenTrue, HBlock WhenFalse, Part[] Path, Region[] Regions);

        internal HEval Statement { get; }
        internal HBlock Block { get; }
        private readonly Func<bool> _current;
        private CallerInitializationRoute(State state, Func<bool> current)
        { Statement = state.Effect; Block = state.Initializer; _current = current; }
        internal bool Current() => _current();

        internal static CallerInitializationRoute? Capture(HMethod body, HBlock guard, HAssign source)
        {
            if (Read(body, guard, source) is not { } state) return null;
            bool Current() => Read(body, guard, source) is { } now && Same(state, now);
            return Current() ? new(state, Current) : null;
        }

        // This overload is deliberately a whole branch statement, not an
        // arbitrary nested expression whose earlier evaluations could throw.
        internal static CallerInitializationRoute? CaptureCondition(HMethod body, HBlock guard, HBranch branch)
        {
            if (Read(body, guard, null, branch) is not { } state) return null;
            bool Current() => Read(body, guard, null, branch) is { } now && Same(state, now);
            return Current() ? new(state, Current) : null;
        }

        private static bool Same(State a, State b) =>
            ReferenceEquals(a.Owner, b.Owner) && ReferenceEquals(a.Entry, b.Entry) &&
            ReferenceEquals(a.Initializer, b.Initializer) && ReferenceEquals(a.Effect, b.Effect) &&
            ReferenceEquals(a.Expression, b.Expression) && a.EffectAddress == b.EffectAddress && a.Scope == b.Scope &&
            ReferenceEquals(a.SourceTarget, b.SourceTarget) && ReferenceEquals(a.SourceValue, b.SourceValue) &&
            a.SourceAddress == b.SourceAddress && ReferenceEquals(a.Branch, b.Branch) &&
            ReferenceEquals(a.Condition, b.Condition) && a.BranchAddress == b.BranchAddress &&
            ReferenceEquals(a.WhenTrue, b.WhenTrue) && ReferenceEquals(a.WhenFalse, b.WhenFalse) &&
            a.Path.SequenceEqual(b.Path) && a.Regions.SequenceEqual(b.Regions);

        private static bool Terminates(HStmt statement) =>
            statement is HJump or HBranch or HSwitch or HReturn or HThrow or HEndFinally;
        private static IEnumerable<HBlock> Targets(HStmt statement) => statement switch
        {
            HJump jump => [jump.Target],
            HBranch branch => [branch.WhenTrue, branch.WhenFalse],
            HSwitch select => [.. select.Targets, select.Default],
            _ => [],
        };

        private static State? Read(HMethod body, HBlock guard, HAssign? source, HBranch? direct = null)
        {
            if (body.Blocks.Count is 0 or > 4096 || guard.Scope < -1 ||
                guard.Statements is not [.., HBranch branch] ||
                (source != null ? guard.Statements is not [.., HAssign original, HBranch] ||
                    !ReferenceEquals(original, source) : !ReferenceEquals(branch, direct)))
                return null;
            HStmt anchor = source ?? (HStmt)branch;
            var blocks = body.Blocks.ToHashSet();
            if (blocks.Count != body.Blocks.Count || !blocks.Contains(guard) ||
                body.Blocks.Sum(b => b.Statements.Count(s => ReferenceEquals(s, anchor))) != 1) return null;
            var incoming = blocks.ToDictionary(b => b, _ => new List<HBlock>());
            foreach (HBlock block in body.Blocks)
            {
                // Count individual edges, including duplicate branch/switch
                // targets. An earlier terminator cannot be hidden by the last.
                if (block.Statements.Count == 0 || !Terminates(block.Statements[^1]) ||
                    block.Statements.Take(block.Statements.Count - 1).Any(Terminates)) return null;
                foreach (HBlock target in Targets(block.Statements[^1]))
                {
                    if (!blocks.Contains(target)) return null;
                    incoming[target].Add(block);
                }
            }
            var regions = new List<Region>(); var scopes = new HashSet<int>();
            for (int scope = guard.Scope; scope >= 0;)
            {
                if (!scopes.Add(scope) || !body.TryRegions.TryGetValue(scope >> 1, out HTryRegion? r) ||
                    r.Index != scope >> 1 || r.Outer < -1 || !blocks.Contains(r.Entry) || !blocks.Contains(r.HandlerEntry)) return null;
                regions.Add(new(r, r.Index, r.Outer, r.Entry, r.HandlerEntry, r.Exception, r.Exception?.Type, r.Finally));
                scope = r.Outer;
            }
            bool Private(HBlock block) => !ReferenceEquals(block, body.Blocks[0]) &&
                !body.TryRegions.Values.Any(r => ReferenceEquals(r.Entry, block) || ReferenceEquals(r.HandlerEntry, block));

            HBlock initializer = guard;
            HEval effect;
            var path = new List<Part>(); var seen = new HashSet<HBlock> { guard };
            int at = guard.Statements.Count - (source != null ? 2 : 1);
            if (at > 0 && guard.Statements[at - 1] is HEval adjacent) effect = adjacent;
            else
            {
                if (at != 0) return null;
                HBlock next = guard;
                while (true)
                {
                    if (seen.Count >= 16 || !Private(next) || incoming[next] is not [var before] ||
                        !seen.Add(before) || before.Scope != guard.Scope ||
                        before.Statements is not [.., HJump jump] || !ReferenceEquals(jump.Target, next)) return null;
                    path.Add(new(before, before.Scope, jump, jump.Target, jump.Address));
                    if (before.Statements is [.., HEval previous, HJump])
                    { initializer = before; effect = previous; break; }
                    if (before.Statements.Count != 1) return null;
                    next = before;
                }
            }
            if (body.Blocks.Sum(b => b.Statements.Count(s => ReferenceEquals(s, effect))) != 1) return null;
            return new(body.Method, body.Blocks[0], initializer, effect, effect.Expression, effect.Address, guard.Scope,
                source?.Target, source?.Value ?? branch.Condition, anchor.Address, branch, branch.Condition, branch.Address,
                branch.WhenTrue, branch.WhenFalse, path.ToArray(), regions.ToArray());
        }
    }
}
