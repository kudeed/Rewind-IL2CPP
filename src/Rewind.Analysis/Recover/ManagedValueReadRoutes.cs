using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Two original outgoing paths may reach the same continuation through private
/// jump blocks or the same ordered local copies. This is only a caller CFG
/// proof. It grants no permission to select a public method, move an invocation,
/// ignore a field read, or discard an effect. ManagedValueReadBoundary still
/// proves that entire original callee and the exact source/token invocation.
/// </summary>
internal sealed class ManagedValueReadRoutes
{
    internal HBlock RetainedEntry { get; }
    internal HBlock Join { get; }
    internal HBlock[] RedundantBlocks { get; }
    internal int CopyCount { get; }
    private readonly Func<bool> _current;

    private ManagedValueReadRoutes(State state, Func<bool> current)
    {
        RetainedEntry = state.Left; Join = state.Join;
        RedundantBlocks = state.RightPath.Select(p => p.Block).ToArray();
        CopyCount = state.LeftPath.Sum(p => p.Copies.Length); _current = current;
    }

    internal bool Current() => _current();

    private sealed record Copy(HAssign Statement, HLocal Target, HLocal Value,
        HVar To, HVar From, TypeSig Type, TypeSig? TargetType, TypeSig? ValueType, ulong Address);
    private sealed record Part(HBlock Block, int Scope, HJump Jump, HBlock Target, ulong Address, Copy[] Copies);
    private sealed record Region(HTryRegion Value, int Index, int Outer, HBlock Entry,
        HBlock Handler, HVar Exception, TypeSig? ExceptionType, bool Finally);
    private sealed record State(MethodDef Owner, HBlock Left, HBlock Join, int Scope,
        HStmt SourceAssign, HExpr SourceValue, ulong SourceAddress, HBranch GuardBranch, HExpr GuardCondition, ulong GuardAddress,
        HBlock GuardTrue, HBlock GuardFalse, HStmt[] UsedStatements, ulong[] UsedAddresses, HExpr? UsedCondition,
        HBlock[] UsedTargets, HBlock EndBlock, HStmt[] EndStatements, ulong[] EndAddresses,
        Part[] LeftPath, Part[] RightPath, Region[] Regions);

    internal static ManagedValueReadRoutes? Capture(Il2CppModel model, HMethod method,
        HBlock guard, HBlock used, HBlock left, HBlock right, HBlock? pending, bool allowCopies) =>
        CaptureCore(model, method, guard, used, used, left, right, pending, allowCopies);

    // Only the CFG suffix is proved here. ManagedValueReadSplitToken owns the
    // exact token read and the uniquely consuming invocation in endBlock.
    internal static ManagedValueReadRoutes? CaptureAfterSplitToken(Il2CppModel model, HMethod method,
        HBlock guard, HBlock used, HBlock endBlock, HBlock left, HBlock right, HBlock? pending = null) =>
        CaptureCore(model, method, guard, used, endBlock, left, right, pending, allowCopies: pending != null);

    private static ManagedValueReadRoutes? CaptureCore(Il2CppModel model, HMethod method,
        HBlock guard, HBlock used, HBlock endBlock, HBlock left, HBlock right, HBlock? pending, bool allowCopies)
    {
        if (Read(model, method, guard, used, endBlock, left, right, pending, allowCopies) is not { } state)
            return null;
        TypeSig[] types = state.LeftPath.SelectMany(p => p.Copies).Select(c => c.Type).Distinct().ToArray();
        if (BooleanInvokerSignatureEpoch.Capture(model, types) is not { } signatures) return null;
        bool Current() => signatures.Unchanged() &&
            Read(model, method, guard, used, endBlock, left, right, pending, allowCopies) is { } now && Same(state, now);
        return Current() ? new ManagedValueReadRoutes(state, Current) : null;
    }

    private static bool Same(State a, State b) =>
        ReferenceEquals(a.Owner, b.Owner) && ReferenceEquals(a.Left, b.Left) && ReferenceEquals(a.Join, b.Join) &&
        a.Scope == b.Scope && ReferenceEquals(a.SourceAssign, b.SourceAssign) && ReferenceEquals(a.SourceValue, b.SourceValue) &&
        a.SourceAddress == b.SourceAddress && a.GuardAddress == b.GuardAddress &&
        ReferenceEquals(a.GuardBranch, b.GuardBranch) && ReferenceEquals(a.GuardCondition, b.GuardCondition) &&
        ReferenceEquals(a.GuardTrue, b.GuardTrue) && ReferenceEquals(a.GuardFalse, b.GuardFalse) &&
        a.UsedStatements.SequenceEqual(b.UsedStatements) && a.UsedAddresses.SequenceEqual(b.UsedAddresses) &&
        ReferenceEquals(a.UsedCondition, b.UsedCondition) &&
        a.UsedTargets.SequenceEqual(b.UsedTargets) && ReferenceEquals(a.EndBlock, b.EndBlock) &&
        a.EndStatements.SequenceEqual(b.EndStatements) && a.EndAddresses.SequenceEqual(b.EndAddresses) &&
        a.Regions.SequenceEqual(b.Regions) &&
        Parts(a.LeftPath, b.LeftPath) && Parts(a.RightPath, b.RightPath);

    private static bool Parts(Part[] a, Part[] b) => a.Length == b.Length &&
        Enumerable.Range(0, a.Length).All(i => ReferenceEquals(a[i].Block, b[i].Block) &&
            a[i].Scope == b[i].Scope && ReferenceEquals(a[i].Jump, b[i].Jump) &&
            ReferenceEquals(a[i].Target, b[i].Target) && a[i].Address == b[i].Address &&
            a[i].Copies.SequenceEqual(b[i].Copies));

    private static HBlock[] Targets(HStmt statement) => statement switch
    {
        HJump jump => [jump.Target],
        HBranch branch => [branch.WhenTrue, branch.WhenFalse],
        HSwitch select => [.. select.Targets, select.Default],
        _ => [],
    };

    private static bool Terminates(HStmt statement) =>
        statement is HJump or HBranch or HSwitch or HReturn or HThrow or HEndFinally;

    private static State? Read(Il2CppModel model, HMethod method, HBlock guard, HBlock used, HBlock endBlock,
        HBlock left, HBlock right, HBlock? pending, bool allowCopies)
    {
        if (ReferenceEquals(left, right) || method.Blocks.Count is 0 or > 4096 ||
            guard.Statements is not [.., HAssign sourceAssign, HBranch branch] ||
            used.Statements.Count == 0 || !ReferenceEquals(branch.WhenTrue, used) && !ReferenceEquals(branch.WhenFalse, used) ||
            !ReferenceEquals(branch.WhenTrue, left) && !ReferenceEquals(branch.WhenFalse, left)) return null;
        var blocks = method.Blocks.ToHashSet();
        if (blocks.Count != method.Blocks.Count || !blocks.Contains(guard) || !blocks.Contains(used) ||
            !blocks.Contains(left) || !blocks.Contains(right) || !blocks.Contains(endBlock) ||
            used.Scope != guard.Scope || endBlock.Scope != guard.Scope ||
            pending != null && (!blocks.Contains(pending) || ReferenceEquals(pending, guard) ||
                ReferenceEquals(pending, used) || ReferenceEquals(pending, endBlock)))
            return null;

        // Count actual current incoming edges. A misplaced earlier terminator must
        // not disappear behind the last-statement graph used by other visitors.
        var incoming = blocks.ToDictionary(b => b, _ => new List<HBlock>());
        foreach (HBlock block in method.Blocks)
        {
            if (block.Statements.Take(Math.Max(0, block.Statements.Count - 1)).Any(Terminates)) return null;
            if (block.Statements.Count == 0) continue;
            foreach (HBlock target in Targets(block.Statements[^1]))
            {
                if (!blocks.Contains(target)) return null;
                incoming[target].Add(block);
            }
        }
        if (incoming[used] is not [var only] || !ReferenceEquals(only, guard)) return null;
        if (!ReferenceEquals(endBlock, used) &&
            (ReferenceEquals(endBlock, guard) || ReferenceEquals(endBlock, left) || ReferenceEquals(endBlock, method.Blocks[0]) ||
             incoming[endBlock] is not [var before] || !ReferenceEquals(before, used) ||
             method.TryRegions.Values.Any(r => ReferenceEquals(r.Entry, endBlock) || ReferenceEquals(r.HandlerEntry, endBlock)) ||
             used.Statements is not [HAssign, HJump prefixExit] || !ReferenceEquals(prefixExit.Target, endBlock) ||
             (pending == null ? endBlock.Statements is not [HEval { Expression: HCall }, HJump] :
                 endBlock.Statements is not [HBranch { Condition: HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } }]))) return null;

        var regions = new List<Region>(); var scopes = new HashSet<int>();
        for (int scope = guard.Scope; scope >= 0;)
        {
            if (!scopes.Add(scope) || !method.TryRegions.TryGetValue(scope >> 1, out HTryRegion? r) ||
                r.Index != scope >> 1 || !blocks.Contains(r.Entry) || !blocks.Contains(r.HandlerEntry)) return null;
            regions.Add(new(r, r.Index, r.Outer, r.Entry, r.HandlerEntry, r.Exception, r.Exception?.Type, r.Finally)); scope = r.Outer;
        }
        bool Private(HBlock block, HBlock predecessor) => !ReferenceEquals(block, method.Blocks[0]) &&
            !ReferenceEquals(block, guard) && !ReferenceEquals(block, used) && !ReferenceEquals(block, endBlock) && !ReferenceEquals(block, pending) &&
            block.Scope == guard.Scope && incoming[block] is [var from] && ReferenceEquals(from, predecessor) &&
            !method.TryRegions.Values.Any(r => ReferenceEquals(r.Entry, block) || ReferenceEquals(r.HandlerEntry, block));

        List<HBlock>? Trace(HBlock start)
        {
            var result = new List<HBlock>(); var seen = new HashSet<HBlock>();
            for (HBlock at = start; result.Count < 33;)
            {
                if (!blocks.Contains(at) || !seen.Add(at) || ReferenceEquals(at, guard) ||
                    ReferenceEquals(at, used) || ReferenceEquals(at, endBlock)) return null;
                result.Add(at);
                if (at.Statements.Count == 0 || at.Statements[^1] is not HJump jump ||
                    at.Statements.Take(at.Statements.Count - 1).Any(s => s is not HAssign { Target: HLocal, Value: HLocal }))
                    return result;
                at = jump.Target;
            }
            return null;
        }
        List<HBlock>? leftTrace = Trace(left), rightTrace = Trace(right);
        if (leftTrace == null || rightTrace == null) return null;
        HBlock? join = leftTrace.FirstOrDefault(rightTrace.Contains);
        if (join == null || join.Scope != guard.Scope || ReferenceEquals(join, pending)) return null;
        HBlock[] leftBlocks = leftTrace.TakeWhile(b => !ReferenceEquals(b, join)).ToArray();
        HBlock[] rightBlocks = rightTrace.TakeWhile(b => !ReferenceEquals(b, join)).ToArray();
        if (leftBlocks.Length + rightBlocks.Length is 0 or > 32) return null;

        Part[]? Path(HBlock[] path, HBlock predecessor)
        {
            var result = new List<Part>();
            foreach (HBlock block in path)
            {
                if (!Private(block, predecessor) || block.Statements is not [.., HJump jump]) return null;
                var copies = new List<Copy>();
                foreach (HStmt statement in block.Statements.Take(block.Statements.Count - 1))
                {
                    if (!allowCopies || statement is not HAssign { Target: HLocal target, Value: HLocal value } assign ||
                        !ReferenceEquals(target.Variable.Type, value.Variable.Type) ||
                        !Local(target) || !Local(value)) return null;
                    copies.Add(new(assign, target, value, target.Variable, value.Variable, target.Variable.Type,
                        target.Type, value.Type, assign.Address));
                }
                result.Add(new(block, block.Scope, jump, jump.Target, jump.Address, copies.ToArray())); predecessor = block;
            }
            return result.ToArray();
        }
        bool Local(HLocal local) => method.Locals.Count(v => ReferenceEquals(v, local.Variable)) == 1 &&
            !local.Variable.AddressTaken && Closed(local.Variable.Type) &&
            (local.Type == null || ReferenceEquals(local.Type, local.Variable.Type));
        Part[]? first = Path(leftBlocks, guard), second = Path(rightBlocks, endBlock);
        if (first == null || second == null) return null;
        Copy[] firstCopies = first.SelectMany(p => p.Copies).ToArray(), secondCopies = second.SelectMany(p => p.Copies).ToArray();
        if (firstCopies.Length > 32 || firstCopies.Length != secondCopies.Length ||
            firstCopies.Where((c, i) => !ReferenceEquals(c.To, secondCopies[i].To) ||
                !ReferenceEquals(c.From, secondCopies[i].From) || !ReferenceEquals(c.Type, secondCopies[i].Type)).Any()) return null;
        var locals = firstCopies.SelectMany(c => new[] { c.To, c.From }).ToHashSet();
        if (!NoAliases(model, method, locals)) return null;
        HStmt end = endBlock.Statements[^1];
        if (!Targets(end).Contains(right)) return null;
        return new(method.Method, left, join, guard.Scope, sourceAssign, sourceAssign.Value, sourceAssign.Address, branch, branch.Condition, branch.Address,
            branch.WhenTrue, branch.WhenFalse, used.Statements.ToArray(), used.Statements.Select(s => s.Address).ToArray(), (end as HBranch)?.Condition,
            Targets(end), endBlock, endBlock.Statements.ToArray(), endBlock.Statements.Select(s => s.Address).ToArray(),
            first, second, regions.ToArray());
    }

    private static bool Closed(TypeSig type, int depth = 0) => depth < 24 && (type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.Object or Il2CppTypeEnum.String,
        TypeDefSig t => !t.Definition.IsGenericDefinition && !t.Definition.IsByRefLike,
        GenericInstSig g => !g.Definition.IsByRefLike && g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(a => Closed(a, depth + 1)),
        SzArraySig a => Closed(a.ElementType, depth + 1),
        ArraySig a => a.Rank > 0 && Closed(a.ElementType, depth + 1),
        _ => false,
    });

    private static bool NoAliases(Il2CppModel model, HMethod method, HashSet<HVar> variables)
    {
        bool valid = true;
        bool Mentions(HExpr? expression)
        {
            bool found = false;
            return !InlineProofTraversal.TryVisit(expression, e => found |= e is HLocal local && variables.Contains(local.Variable)) || found;
        }
        void Arguments(MethodDef target, HExpr[] arguments, TypeSig? declaring, TypeSig[] methodArguments)
        {
            TypeSig[] ownerArguments = declaring is GenericInstSig closed ? closed.Arguments : [];
            for (int i = 0; i < arguments.Length; i++)
            {
                if (!Mentions(arguments[i])) continue;
                if (arguments.Length != target.Parameters.Length || ownerArguments.Length != target.DeclaringType.GenericParameters.Length ||
                    methodArguments.Length != target.GenericParameters.Length ||
                    declaring != null && !ReferenceEquals(declaring.Definition, target.DeclaringType)) { valid = false; continue; }
                TypeSig parameter = model.Sigs.Substitute(target.Parameters[i].Type, ownerArguments, methodArguments);
                if (!Closed(parameter)) valid = false;
            }
        }
        bool complete = InlineProofTraversal.TryVisit(method, expression =>
        {
            switch (expression)
            {
                case HAddressOf address when Mentions(address.Target): valid = false; break;
                case HTypeExpr typed when Mentions(typed.Operand): valid = false; break;
                case HMethodPointer pointer when Mentions(pointer.VirtualOn): valid = false; break;
                case HOpaque opaque when opaque.Operands.Any(Mentions): valid = false; break;
                case HCall call:
                    if (call.This != null && Mentions(call.This) &&
                        (call.Constrained != null || call.Method.DeclaringType.IsValueType ||
                         (call.This.Type ?? (call.This as HLocal)?.Variable.Type) is not { } receiverType ||
                         !Closed(receiverType) || receiverType.IsValueType)) valid = false;
                    Arguments(call.Method, call.Arguments, call.DeclaringType, call.MethodArguments); break;
                case HNewObject creation:
                    Arguments(creation.Constructor, creation.Arguments,
                        creation.DeclaringType ?? creation.Type ?? creation.Constructor.DeclaringType.Sig, []); break;
            }
        });
        return complete && valid;
    }
}
