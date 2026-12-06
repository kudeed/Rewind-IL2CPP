using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Puts plain moves where they are used.
///
/// "x = default(S)", "m = 5", "m = other": statements that only give a variable a value that is already there.
/// The compiler does them wherever a register or a moment is free - before the statements of something else,
/// in each branch of a test instead of once after it. Read back in that order they stand in the middle of
/// what belongs together: between the statements of a method that was pasted in (which then is not recognized
/// as that method), between "x = default" and the "x..ctor(...)" it is the first half of.
///
/// A plain move is taken down to the first statement of its block that uses the variable, past statements
/// that neither use the variable nor change what it is given. Where every way into a block ends with the same
/// plain move, it is done once, in that block.
/// </summary>
internal static class LateMoves
{
    private static readonly bool Disabled = Environment.GetEnvironmentVariable("REWIND_NO_LATE_MOVES") != null;

    public static bool Run(HMethod method)
    {
        if (Disabled) return false;
        var blocks = method.Blocks.ToHashSet();
        if (blocks.Count != method.Blocks.Count) return false;
        var boundaries = method.Blocks.ToDictionary(b => b, b => BoundaryOf(method, blocks, b.Scope));
        bool any = false;
        for (int round = 0; round < 4; round++)
        {
            bool changed = IntoJoins(method, boundaries);
            foreach (HBlock block in method.Blocks)
                if (boundaries[block] != Boundary.Unknown)
                    changed |= Down(block, boundaries[block] == Boundary.Protected);
            if (!changed) break;
            any = true;
        }
        return any;
    }

    private enum Boundary { Outside, Protected, Unknown }

    // A call in an inner catch can still enter an outer handler. Do not use
    // OuterOf's unknown-region fallback, or inspect only the immediate scope.
    private static Boundary BoundaryOf(HMethod method, HashSet<HBlock> blocks, int scope)
    {
        bool protectedCode = false;
        var seen = new HashSet<int>();
        while (scope != -1)
        {
            if (scope < 0 || seen.Count >= 64 || !seen.Add(scope) ||
                !method.TryRegions.TryGetValue(scope >> 1, out HTryRegion? region) || region == null ||
                region.Index != scope >> 1 || region.Outer < -1 ||
                region.Entry == null || region.HandlerEntry == null ||
                !blocks.Contains(region.Entry) || !blocks.Contains(region.HandlerEntry) ||
                region.Entry.Scope != 2 * region.Index || region.HandlerEntry.Scope != 2 * region.Index + 1)
                return Boundary.Unknown;
            protectedCode |= (scope & 1) == 0;
            scope = region.Outer;
        }
        return protectedCode ? Boundary.Protected : Boundary.Outside;
    }

    // Quiet answers an alias question, not whether evaluation can throw. A
    // handler may read locals through its continuation outside the handler's
    // own scope, so preserve all protected writes across unproved throw points.
    // This deliberately small whitelist also excludes implicit boxing/casts on
    // assignment, value-this dereferences, checked arithmetic and division.
    private static bool NoThrow(HStmt statement)
    {
        int remaining = 256;
        static bool Scalar(TypeSig? type) => type is PrimitiveSig { Element:
            Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 };
        bool Value(HExpr value, int depth = 0)
        {
            if (--remaining < 0 || depth > 32) return false;
            bool Child(HExpr child) => Value(child, depth + 1);
            return value switch
            {
                HConst { Value: null or bool or char or sbyte or byte or short or ushort or int or uint or long or ulong or float or double } => true,
                HLocal local => local.Type != null && ReferenceEquals(local.Type, local.Variable.Type),
                HArg { Index: >= 0 } => true, // ldarg, never the value-this ldobj path
                HUnary unary when Scalar(unary.Type) && Scalar(unary.Operand.Type) &&
                    unary.Op is HUnaryOp.Neg or HUnaryOp.Not or HUnaryOp.LogicalNot => Child(unary.Operand),
                HBinary binary when Scalar(binary.Type) && Scalar(binary.Left.Type) && Scalar(binary.Right.Type) &&
                    binary.Op is HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or HBinaryOp.And or HBinaryOp.Or or
                        HBinaryOp.Xor or HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn =>
                    Child(binary.Left) && Child(binary.Right),
                HCompare compare when Scalar(compare.Type) && Scalar(compare.Left.Type) && Scalar(compare.Right.Type) &&
                    compare.Op is HCompareOp.Eq or HCompareOp.Ne or HCompareOp.Lt or HCompareOp.Le or
                        HCompareOp.Gt or HCompareOp.Ge or HCompareOp.LtUn or HCompareOp.LeUn or HCompareOp.GtUn or HCompareOp.GeUn =>
                    Child(compare.Left) && Child(compare.Right),
                HConv conversion when Scalar(conversion.Type) && Scalar(conversion.Operand.Type) &&
                    conversion.Kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or
                        HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U or
                        HConvKind.R4 or HConvKind.R8 or HConvKind.RUn => Child(conversion.Operand),
                _ => false,
            };
        }
        return statement switch
        {
            HAssign { Target: HLocal target } assign => Scalar(target.Type) &&
                ReferenceEquals(target.Type, target.Variable.Type) && ReferenceEquals(assign.Value.Type, target.Variable.Type) &&
                Value(assign.Value),
            HEval evaluation => Value(evaluation.Expression),
            _ => false,
        };
    }

    /// <summary>A variable given a constant, a default value, or what another variable (one nothing points to) holds.</summary>
    private static bool Plain(HStmt s, out HVar variable, out HVar? from)
    {
        variable = null!;
        from = null;
        if (s is not HAssign { Target: HLocal { Variable: var v }, Value: var value }) return false;
        switch (value)
        {
            case HConst:
            case HTypeExpr { Op: HTypeOp.Default, Operand: null }:
                break;
            case HLocal { Variable: var w } when !ReferenceEquals(w, v):
                from = w;
                break;
            default:
                return false;
        }
        variable = v;
        return true;
    }

    private static bool Touches(HStmt s, HVar v)
    {
        bool found = s is HAssign { Target: HLocal { Variable: var set } } && ReferenceEquals(set, v);
        if (!found) FinallyFolding.Visit(s, e => found |= e is HLocal l && ReferenceEquals(l.Variable, v));
        return found;
    }

    private static bool Touches(HExpr e, HVar v)
    {
        bool found = false;
        FinallyFolding.Visit(e, x => found |= x is HLocal l && ReferenceEquals(l.Variable, v));
        return found;
    }

    /// <summary>Nothing in the statement can reach a variable other than by naming it: no call, nothing read or written through a pointer.</summary>
    private static bool Quiet(HStmt s)
    {
        bool quiet = true;
        FinallyFolding.Visit(s, e => quiet &= e is HLocal or HArg or HConst or HField or HElement or HArrayLength or HAddressOf or HUnary or HBinary or
            HCompare or HConv or HSelect || e is HTypeExpr { Op: not HTypeOp.RuntimeIsInst });
        return quiet;
    }

    /// <summary>Whether the move does the same after the statement as before it.</summary>
    private static bool Passes(HVar variable, HVar? from, HStmt over, bool protectedCode)
    {
        if (over is not (HAssign or HEval)) return false;
        if (protectedCode && !NoThrow(over)) return false;
        if (Touches(over, variable)) return false;
        // What the variable is given must be the same afterwards.
        if (from != null)
        {
            if (over is HAssign { Target: var target } && (target is HLocal { Variable: var set } ? ReferenceEquals(set, from) : Touches(target, from))) return false;
            if (from.Type.IsValueType && Touches(over, from) && !Quiet(over)) return false;
            // What something points to can be changed without being named.
            if (from.AddressTaken && !Quiet(over)) return false;
        }
        // A variable something points to can be reached without being named.
        if (variable.AddressTaken && !Quiet(over)) return false;
        return true;
    }

    private static bool Down(HBlock block, bool protectedCode)
    {
        List<HStmt> s = block.Statements;
        if (s.Count < 3) return false;
        bool changed = false;
        // Each statement once, in the order they stand: what is moved later ends up nearer to its use.
        foreach (HStmt move in s.ToArray())
        {
            if (!Plain(move, out HVar variable, out HVar? from)) continue;
            if (protectedCode && !NoThrow(move)) continue;
            int i = s.IndexOf(move);
            if (i < 0) continue;
            int j = i;
            bool pastSomething = false;
            while (j + 1 < s.Count - 1 && Passes(variable, from, s[j + 1], protectedCode))
            {
                j++;
                pastSomething |= !Plain(s[j], out _, out _);
            }
            // Only to where it is used, and only past something that is not just another move.
            if (j == i || !pastSomething || !Touches(s[j + 1], variable)) continue;
            s.RemoveAt(i);
            s.Insert(j, move);
            changed = true;
        }
        return changed;
    }

    private static bool Same(HStmt a, HStmt b) =>
        a is HAssign x && b is HAssign y && HirCleanup.Same(x.Target, y.Target) && HirCleanup.Same(x.Value, y.Value);

    /// <summary>Where a block has the move among its last statements, free to stand at its very end; -1 when it does not.</summary>
    private static int Trailing(HBlock block, HStmt move, HVar variable, HVar? from, bool protectedCode)
    {
        List<HStmt> s = block.Statements;
        for (int k = s.Count - 2; k >= 0 && k >= s.Count - 9; k--)
        {
            if (s[k] is not HAssign) return -1;
            if (!Same(s[k], move)) continue;
            if (protectedCode && !NoThrow(s[k])) return -1;
            for (int after = k + 1; after < s.Count - 1; after++)
                if (!Passes(variable, from, s[after], protectedCode))
                    return -1;
            return k;
        }
        return -1;
    }

    private static bool IntoJoins(HMethod method, IReadOnlyDictionary<HBlock, Boundary> boundaries)
    {
        var ways = new Dictionary<HBlock, List<HBlock>>();
        var barred = new HashSet<HBlock>(); // entered other than by a plain jump
        void Way(HBlock from, HBlock to, bool jump)
        {
            if (!ways.TryGetValue(to, out List<HBlock>? list)) ways[to] = list = [];
            list.Add(from);
            if (!jump) barred.Add(to);
        }
        foreach (HBlock b in method.Blocks)
        {
            if (b.Statements.Count == 0) continue;
            switch (b.Statements[^1])
            {
                case HJump j:
                    Way(b, j.Target, true);
                    break;
                case HBranch br:
                    Way(b, br.WhenTrue, false);
                    Way(b, br.WhenFalse, false);
                    break;
                case HSwitch sw:
                    foreach (HBlock t in sw.Targets) Way(b, t, false);
                    Way(b, sw.Default, false);
                    break;
            }
        }
        foreach (HTryRegion region in method.TryRegions.Values)
        {
            barred.Add(region.Entry);
            barred.Add(region.HandlerEntry);
        }
        if (method.Blocks.Count != 0) barred.Add(method.Blocks[0]);

        bool changed = false;
        foreach (HBlock join in method.Blocks)
        {
            if (barred.Contains(join) || boundaries[join] == Boundary.Unknown ||
                !ways.TryGetValue(join, out List<HBlock>? from) || from.Count < 2) continue;
            if (from.Any(p => ReferenceEquals(p, join) || p.Scope != join.Scope) || from.Distinct().Count() != from.Count) continue;
            bool protectedCode = boundaries[join] == Boundary.Protected;
            for (int guard = 0; guard < 8; guard++)
            {
                HBlock first = from[0];
                HStmt? chosen = null;
                HVar? variable = null, source = null;
                for (int k = first.Statements.Count - 2; k >= 0 && k >= first.Statements.Count - 9; k--)
                {
                    HStmt candidate = first.Statements[k];
                    if (candidate is not HAssign) break;
                    if (!Plain(candidate, out HVar v, out HVar? w)) continue;
                    if (!from.All(p => Trailing(p, candidate, v, w, protectedCode) >= 0)) continue;
                    (chosen, variable, source) = (candidate, v, w);
                    break;
                }
                if (chosen == null) break;
                foreach (HBlock p in from) p.Statements.RemoveAt(Trailing(p, chosen, variable!, source, protectedCode));
                join.Statements.Insert(0, chosen);
                changed = true;
            }
        }
        return changed;
    }
}
