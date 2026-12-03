using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>Fold exact integer guards of non-addressable, singly defined entry locals.</summary>
public static class EntryConstantGuards
{
    public static bool Run(HMethod method)
    {
        if (method.Blocks.Count == 0 || method.Blocks[0].Scope != -1) return false;
        HBlock entry = method.Blocks[0];
        bool changed = false;
        foreach (HAssign definition in entry.Statements.OfType<HAssign>().ToArray())
        {
            if (definition.Target is not HLocal local ||
                definition.Value is not HConst { Value: int or long } constant ||
                constant.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } || !ReferenceEquals(constant.Type, local.Variable.Type)) continue;
            var primitive = (PrimitiveSig)constant.Type;
            bool wide = primitive.Element is Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8;
            if (wide ? constant.Value is not long : constant.Value is not int) continue;
            HVar variable = local.Variable;
            if (method.TryRegions.Values.Any(r => ReferenceEquals(r.Exception, variable))) continue;
            int writes = 0;
            bool valid = true, before = true;
            bool Mentions(HExpr expression)
            {
                bool found = false;
                HirCopy.Of(expression, e => { if (e is HLocal l && ReferenceEquals(l.Variable, variable)) found = true; return null; });
                return found;
            }
            void Check(HExpr? expression, bool early)
            {
                if (expression == null) return;
                HirCopy.Of(expression, e =>
                {
                    if (e is HCachedDelegate) valid = false; // its independent cached body is not traversed by HirCopy's map
                    if (e is HCall call && ((call.This != null && Mentions(call.This)) || call.Arguments.Any(Mentions))) valid = false; // Reject implicit receiver/ref/out aliases; by-value calls conservatively remain unchanged.
                    if (e is HNewObject construction && construction.Arguments.Any(Mentions)) valid = false;
                    if (e is HAddressOf address && Mentions(address.Target)) valid = false;
                    if (e is HOpaque opaque && opaque.Operands.Any(Mentions)) valid = false;
                    if (early && e is HLocal l && ReferenceEquals(l.Variable, variable)) valid = false;
                    return null;
                });
            }
            foreach (HBlock block in method.Blocks)
            foreach (HStmt statement in block.Statements)
            {
                bool early = ReferenceEquals(block, entry) && before;
                switch (statement)
                {
                    case HAssign assign:
                        if (assign.Target is HLocal target && ReferenceEquals(target.Variable, variable)) writes++;
                        else { if (Mentions(assign.Target)) valid = false; Check(assign.Target, early); }
                        Check(assign.Value, early);
                        break;
                    case HEval eval: Check(eval.Expression, early); break;
                    case HReturn ret: Check(ret.Value, early); if (early) valid = false; break;
                    case HThrow thr: Check(thr.Exception, early); if (early) valid = false; break;
                    case HBranch branch: Check(branch.Condition, early); if (early) valid = false; break;
                    case HSwitch sw: Check(sw.Value, early); if (early) valid = false; break;
                    case HJump: if (early) valid = false; break;
                    case HEndFinally: if (early) valid = false; break;
                    default: valid = false; break;
                }
                if (ReferenceEquals(statement, definition)) before = false;
            }
            if (!valid || writes != 1) continue;
            foreach (HBlock block in method.Blocks)
            for (int i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not HBranch { Condition: HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } compare } branch) continue;
                HExpr left = compare.Left, right = compare.Right;
                if (right is HLocal) (left, right) = (right, left);
                if (left is not HLocal read || !ReferenceEquals(read.Variable, variable) || right is not HConst other ||
                    !ReferenceEquals(other.Type, constant.Type) || other.Value?.GetType() != constant.Value!.GetType()) continue;
                bool equal = Equals(constant.Value, other.Value);
                bool takeTrue = compare.Op == HCompareOp.Eq ? equal : !equal;
                block.Statements[i] = new HJump(takeTrue ? branch.WhenTrue : branch.WhenFalse) { Address = branch.Address };
                changed = true;
            }
        }
        return changed;
    }
}
