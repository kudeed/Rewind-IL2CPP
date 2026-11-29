using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>Caller proof for the separately registered native class-only IsInst contract.</summary>
internal static class ManagedClassIsInstProof
{
    private const uint Import = 0x1000, WindowsRuntime = 0x4000;

    internal static bool ClosedClass(TypeSig target, TypeDef objectRoot)
    {
        if (!CanonicalObject(objectRoot) || !ClosedReference(target) ||
            target.Definition is not { IsValueType: false, IsInterface: false } definition ||
            ReferenceEquals(definition, objectRoot)) return false;
        // An imported/WinRT target or an unknown/cyclic parent chain stays explicit.
        // Do not infer native COM absence from the source object's static System.Object type.
        var seen = new HashSet<TypeDef>();
        TypeDef? current = definition;
        for (int depth = 0; current != null && depth < 64 && seen.Add(current); depth++)
        {
            if (current.IsInterface || current.IsValueType || (current.Flags & (Import | WindowsRuntime)) != 0) return false;
            if (ReferenceEquals(current, objectRoot)) return true;
            current = current.BaseType?.Definition;
        }
        return false;
    }

    private static bool CanonicalObject(TypeDef root) =>
        root is { Namespace: "System", Name: "Object", IsValueType: false, IsInterface: false, BaseType: null } &&
        root.Assembly?.Name is "mscorlib" or "System.Private.CoreLib";

    internal static bool ClosedReference(TypeSig? type) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.Object or Il2CppTypeEnum.String,
        TypeDefSig d => !d.IsValueType && !d.Definition.IsGenericDefinition,
        GenericInstSig g => !g.IsValueType && !g.ContainsGenericParameter &&
            g.Arguments.Length == g.Definition.GenericParameters.Length && g.Arguments.All(ClosedType),
        SzArraySig a => ClosedType(a.ElementType),
        ArraySig a => ClosedType(a.ElementType),
        _ => false,
    };

    private static bool ClosedType(TypeSig type) => type switch
    {
        PrimitiveSig p => !p.IsVoid,
        TypeDefSig d => !d.Definition.IsGenericDefinition,
        GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length && g.Arguments.All(ClosedType),
        SzArraySig a => ClosedType(a.ElementType),
        ArraySig a => ClosedType(a.ElementType),
        _ => false,
    };

    internal static HTypeExpr? Create(TypeSig target, HExpr operand, MethodDef caller,
        TypeDef objectRoot, SigFactory signatures)
    {
        if (!ClosedClass(target, objectRoot)) return null;
        TypeSig? declared = OperandType(operand, caller, signatures);
        if (operand is not HConst { Value: null } && !ClosedReference(declared)) return null;
        // Do not trust a reference annotation pasted over an integral/aggregate declaration.
        if (operand is not HConst { Value: null } && operand.Type != null &&
            !SameType(operand.Type, declared!)) return null;
        return new HTypeExpr(HTypeOp.IsInst, target, operand) { Type = target };
    }

    private static bool SameType(TypeSig a, TypeSig b) =>
        ReferenceEquals(a, b) || a.Key.Length != 0 && a.Key == b.Key;

    private static TypeSig? OperandType(HExpr operand, MethodDef caller, SigFactory sigs) => operand switch
    {
        HLocal local => local.Variable.Type,
        HArg { Index: -1 } => caller.IsStatic || caller.DeclaringType.IsValueType ? null : caller.DeclaringType.Sig,
        HArg arg => arg.Index >= 0 && arg.Index < caller.Parameters.Length ? caller.Parameters[arg.Index].Type : null,
        HConst { Value: null } => null,
        HConst { Value: string } => operand.Type is PrimitiveSig { Element: Il2CppTypeEnum.String } ? operand.Type : null,
        HCall call => sigs.Substitute(call.Method.ReturnType,
            (call.DeclaringType as GenericInstSig)?.Arguments ?? [], call.MethodArguments),
        HField field => sigs.Substitute(field.Field.Type, (field.DeclaringType as GenericInstSig)?.Arguments ?? [], []),
        HElement element => OperandType(element.Array, caller, sigs) switch
        {
            SzArraySig array => array.ElementType,
            ArraySig array => array.ElementType,
            _ => null,
        },
        HNewObject fresh => fresh.DeclaringType ?? fresh.Constructor.DeclaringType.Sig,
        HNewArray fresh => sigs.SzArray(fresh.ElementType),
        HTypeExpr { Op: HTypeOp.CastClass or HTypeOp.IsInst, Target: var t } => t,
        HTypeExpr { Op: HTypeOp.Box } => sigs.Primitive(Il2CppTypeEnum.Object),
        _ => null,
    };

    internal static HLocal Capture(HMethod method, HBlock block, HTypeExpr test, ulong address)
    {
        // Materialize at the native call site. The original producer stays a single expression;
        // a later user of x0 cannot duplicate it or move it past intervening effectful statements.
        HVar result = method.NewLocal(test.Target, "isinst");
        var local = new HLocal(result) { Type = result.Type };
        block.Statements.Add(new HAssign(local, test) { Address = address });
        return local;
    }
}

public sealed partial class HirBuilder
{
    private bool TryManagedClassIsInst(Node call, Node? source, Node? klass, bool tail)
    {
        if (source == null || klass == null || EvalKlass(klass) is not { } target ||
            _m.FindType("System.Object") is not { } objectRoot) return false;
        HExpr operand = Value(source);
        HTypeExpr? test = ManagedClassIsInstProof.Create(target, operand, _method, objectRoot, _m.Sigs);
        if (test == null) return false;
        HLocal value = ManagedClassIsInstProof.Capture(_h, _cur, test, call.Addr);
        FinishCall(call, value, ReturnKind.Integer, target, tail);
        return true;
    }
}
