using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>Terminal-only native argument representation repair. No ordinary call gate is widened.</summary>
public static class ConstructorArgumentElision
{
    public static bool OmitsOne(int[] map, int originalCount, out int omitted)
    {
        omitted = -1;
        if (originalCount < 2 || map.Length != originalCount - 1) return false;
        int actual = 0;
        for (int formal = 0; formal < originalCount; formal++)
        {
            if (actual < map.Length && map[actual] == formal) actual++;
            else if (omitted < 0) omitted = formal;
            else return false;
        }
        return actual == map.Length && omitted >= 0;
    }

    public static bool Unused(HMethod body, MethodDef constructor, int formal)
    {
        if (!ReferenceEquals(body.Method, constructor) || body.Problems.Count != 0 || body.Blocks.Count == 0 ||
            !constructor.IsConstructor || constructor.IsStatic || constructor.IsAbstract || constructor.IsGenericDefinition ||
            constructor.DeclaringType.IsGenericDefinition || constructor.Address == 0 ||
            formal < 0 || formal >= constructor.Parameters.Length) return false;
        bool used = false, opaque = false;
        foreach (var block in body.Blocks)
            foreach (var statement in block.Statements)
                FinallyFolding.Visit(statement, e =>
                {
                    used |= e is HArg argument && argument.Index == formal;
                    opaque |= e is HOpaque;
                });
        return !used && !opaque;
    }

    // Deliberately excludes field reads, array access, divide, overflow conversions,
    // arbitrary calls, addresses and arbitrary "native" markers.
    private static bool PureBits(HExpr e, out bool undefined)
    {
        undefined = false;
        switch (e)
        {
            case HOpaque { Text: "undefined", Operands.Length: 0 }: undefined = true; return true;
            case HConst { Type: PrimitiveSig }: return true;
            case HConv c when c.Kind is HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8:
                return PureBits(c.Operand, out undefined);
            case HBinary b when b.Op is HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor or HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn:
                if (!PureBits(b.Left, out bool left) || !PureBits(b.Right, out bool right)) return false;
                undefined = left || right; return true;
            case HCall c when c.Method.IsStatic && c.This == null && c.NativeArgumentMap == null &&
                !c.Virtual && !c.NativeIndirectCdecl && c.MethodArguments.Length == 0 &&
                c.Method.DeclaringType.FullName == "System.BitConverter" && c.Method.Name == "Int32BitsToSingle" &&
                c.Method.Parameters is [{ Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } }] &&
                c.Method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.R4 } && c.Arguments.Length == 1:
                return PureBits(c.Arguments[0], out undefined);
            default: return false;
        }
    }

    private static bool PureValueConstructor(HNewObject made, Func<MethodDef, HMethod?> bodyOf)
    {
        var ctor = made.Constructor;
        if (!ctor.DeclaringType.IsValueType || ctor.IsStatic || !ctor.IsConstructor ||
            ctor.IsGenericDefinition || ctor.DeclaringType.IsGenericDefinition ||
            made.NativeArgumentMap != null || made.Arguments.Length != ctor.Parameters.Length ||
            bodyOf(ctor) is not { Problems.Count: 0, Blocks.Count: 1, TryRegions.Count: 0 } body ||
            !ReferenceEquals(body.Method, ctor)) return false;
        // Complete body is a nonthrowing sequence of writes to its own primitive fields.
        var statements = body.Blocks[0].Statements;
        if (statements.Count < 2 || statements[^1] is not HReturn { Value: null }) return false;
        foreach (var statement in statements.Take(statements.Count - 1))
        {
            if (statement is not HAssign
                { Target: HField { Object: HArg { Index: -1 }, Field: var field }, Value: HArg argument } ||
                !ReferenceEquals(field.DeclaringType, ctor.DeclaringType) || field.IsStatic ||
                field.Type is not PrimitiveSig || argument.Index < 0 || argument.Index >= ctor.Parameters.Length ||
                !ReferenceEquals(field.Type, ctor.Parameters[argument.Index].Type)) return false;
        }
        return true;
    }

    public static int Run(HMethod caller, Func<MethodDef, HMethod?> bodyOf)
    {
        int changed = 0;
        foreach (var block in caller.Blocks)
        {
            for (int index = 0; index < block.Statements.Count; index++)
            {
                var statement = block.Statements[index];
                var candidates = new List<HNewObject>();
                FinallyFolding.Visit(statement, e => { if (e is HNewObject n && n.NativeArgumentMap == null) candidates.Add(n); });
                foreach (var call in candidates)
                {
                    var ctor = call.Constructor;
                    if (!ReferenceEquals(ctor.DeclaringType.Assembly, caller.Method.DeclaringType.Assembly) ||
                        call.Arguments.Length != ctor.Parameters.Length || ctor.IsGenericDefinition ||
                        ctor.DeclaringType.IsGenericDefinition || !ctor.IsConstructor || ctor.IsStatic) continue;
                    for (int formal = 0; formal < call.Arguments.Length; formal++)
                    {
                        // A single immediately preceding whole-value store is the only erased statement.
                        // No control transfer, EH edge, observable call or alias is moved across it.
                        if (index == 0 || call.Arguments[formal] is not HLocal local ||
                            block.Statements[index - 1] is not HAssign { Target: HLocal target, Value: HNewObject value } ||
                            !ReferenceEquals(local.Variable, target.Variable) ||
                            !ReferenceEquals(local.Variable.Type, ctor.Parameters[formal].Type) ||
                            !ReferenceEquals(value.Constructor.DeclaringType, ctor.Parameters[formal].Type.Definition)) continue;
                        int occurrences = 0;
                        foreach (var b in caller.Blocks)
                            foreach (var s in b.Statements)
                                FinallyFolding.Visit(s, e => { if (e is HLocal l && ReferenceEquals(l.Variable, local.Variable)) occurrences++; });
                        if (occurrences != 2 || bodyOf(ctor) is not { } body || !Unused(body, ctor, formal) ||
                            !PureValueConstructor(value, bodyOf)) continue;
                        bool anyUndefined = false, pure = true;
                        foreach (var argument in value.Arguments)
                        {
                            pure &= PureBits(argument, out bool unknown); anyUndefined |= unknown;
                        }
                        if (!pure || !anyUndefined) continue;
                        call.NativeArgumentMap = Enumerable.Range(0, ctor.Parameters.Length).Where(i => i != formal).ToArray();
                        call.Arguments = call.Arguments.Where((_, i) => i != formal).ToArray();
                        block.Statements.RemoveAt(--index);
                        caller.Notes.Add("Proven unused constructor formal " + formal + " of " + ctor.FullName + "; original signature retained by same-owner overload");
                        changed++;
                        break;
                    }
                }
            }
        }
        return changed;
    }
}
