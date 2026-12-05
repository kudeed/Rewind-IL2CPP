using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>Caller proofs for the non-COM path and the separately certified, effectful runtime interface path.</summary>
internal static partial class ManagedClassIsInstProof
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
        TypeDef objectRoot, SigFactory signatures, Il2CppModel? model = null) =>
        CreateCore(target, operand, caller, objectRoot, signatures, model, exactArrayElement: false);

    internal static HTypeExpr? CreateExactArrayElement(TypeSig target, HExpr operand, MethodDef caller,
        TypeDef objectRoot, SigFactory signatures, Il2CppModel? model = null) =>
        CreateCore(target, operand, caller, objectRoot, signatures, model, exactArrayElement: true);

    private static HTypeExpr? CreateCore(TypeSig target, HExpr operand, MethodDef caller,
        TypeDef objectRoot, SigFactory signatures, Il2CppModel? model, bool exactArrayElement)
    {
        // Exact object[] element metadata names the canonical ordinary Object class.
        // This does not broaden ClosedClass, which also guards interface receivers.
        bool rootTarget = exactArrayElement && CanonicalObject(objectRoot) &&
            !objectRoot.IsGenericDefinition && (objectRoot.Flags & (Import | WindowsRuntime)) == 0 &&
            (target is PrimitiveSig { Element: Il2CppTypeEnum.Object } ||
             target is TypeDefSig named && ReferenceEquals(named.Definition, objectRoot));
        // MethodInsts records observed metadata/native registrations, not all legal runtime type arguments.
        // Neither a finite class-only sample nor filtering out Address == 0 proves that an open T is a class.
        // Keep the interface/COM arm explicit until the actual target or a declaration-level proof closes it.
        bool classTarget = ClosedClass(target, objectRoot) || rootTarget;
        if (!classTarget && !ClosedManagedInterface(target, objectRoot, signatures)) return null;
        TypeSig? declared = OperandType(operand, caller, signatures);
        if (operand is not HConst { Value: null } && !ClosedReference(declared)) return null;
        // Do not trust a reference annotation pasted over an integral/aggregate declaration.
        if (operand is not HConst { Value: null } && operand.Type != null &&
            !SameType(operand.Type, declared!)) return null;
        if (!classTarget && !NonComInterfaceSource(operand, declared, caller, objectRoot, signatures, model))
            return null;
        return new HTypeExpr(HTypeOp.IsInst, target, operand) { Type = target };
    }

    internal static HTypeExpr? CreateRuntimeInterface(TypeSig target, HExpr operand, MethodDef caller,
        TypeDef objectRoot, SigFactory signatures)
    {
        // The full helper is the same standard operation as CLI isinst. This first consumer is
        // deliberately limited to closed ordinary interfaces and an independently declared
        // reference source. In particular no finite AOT inventory admits an open target T.
        if (!ClosedManagedInterface(target, objectRoot, signatures)) return null;
        TypeSig? declared = OperandType(operand, caller, signatures);
        if (operand is not HConst { Value: null } &&
            (!ClosedReference(declared) || operand.Type != null && !SameType(operand.Type, declared!))) return null;
        return new HTypeExpr(HTypeOp.RuntimeIsInst, target, operand) { Type = target };
    }

    internal static HTypeExpr? CreateRuntimeReferenceParameter(TypeSig target, HExpr operand,
        MethodDef caller, TypeDef objectRoot, SigFactory signatures)
    {
        // The full runtime helper, including possible query/cache effects, is
        // required. A class constraint does NOT imply an ordinary class:
        // interfaces are valid type arguments. Admit only a lexical, explicit
        // reference constraint, not a sharing sample or a guessed closed T.
        if (!CanonicalObject(objectRoot) || target is not GenericParamSig parameter ||
            !parameter.Parameter.IsExplicitReferenceOf(caller) ||
            !parameter.Parameter.Constraints.All(c =>
                ClosedManagedInterface(c, objectRoot, signatures) || ClosedClass(c, objectRoot)))
            return null;
        TypeSig? declared = OperandType(operand, caller, signatures);
        // A second original type-test may consume the first one's typed
        // generic result. Its exact owned declaration proves reference
        // storage too; do not merge the two effectful native tests.
        bool sourceReference = ClosedReference(declared) ||
            declared is GenericParamSig sourceParameter &&
                sourceParameter.Parameter.IsExplicitReferenceOf(caller);
        if (operand is not HConst { Value: null } &&
            (!sourceReference || operand.Type != null && !SameType(operand.Type, declared!)))
            return null;
        return new HTypeExpr(HTypeOp.RuntimeIsInst, target, operand) { Type = target };
    }

    // For an ordinary interface target the native helper's failed-assignability
    // path can query/cache/release COM interfaces. Do not erase that arm for an
    // Object/interface-valued source or infer its absence from Android alone.
    private static bool ClosedManagedInterface(TypeSig type, TypeDef objectRoot, SigFactory sigs)
    {
        if (!CanonicalObject(objectRoot)) return false;
        var active = new HashSet<string>();
        var complete = new HashSet<string>();
        bool Visit(TypeSig current, int depth)
        {
            if (depth >= 64 || complete.Count >= 128 || !ClosedReference(current) || current.Key.Length == 0 ||
                current.Definition is not { IsInterface: true, IsValueType: false, BaseType: null } definition ||
                (definition.Flags & (Import | WindowsRuntime)) != 0) return false;
            if (complete.Contains(current.Key)) return true;
            if (!active.Add(current.Key)) return false;
            foreach (TypeSig parent in definition.Interfaces)
                if (!Visit(sigs.Substitute(parent, (current as GenericInstSig)?.Arguments ?? [], []), depth + 1)) return false;
            active.Remove(current.Key); complete.Add(current.Key); return true;
        }
        return Visit(type, 0);
    }

    private static bool NonComInterfaceSource(HExpr operand, TypeSig? declared, MethodDef caller,
        TypeDef objectRoot, SigFactory sigs, Il2CppModel? model)
    {
        // Native x0 == null returns before reading either class. A CLI isinst
        // on the same null value likewise does not perform an interface query.
        if (operand is HConst { Value: null }) return true;
        // These declarations denote actual built-in managed runtime objects,
        // never an RCW carrying a source-interface annotation.
        if (declared is PrimitiveSig { Element: Il2CppTypeEnum.String } or SzArraySig or ArraySig)
            return true;
        if (operand is HTypeExpr { Op: HTypeOp.Box } box && BoxedManagedValue(box, caller, sigs, model))
            return true;
        if (declared == null || !NativeManagedClass(declared, objectRoot, sigs, model)) return false;
        if (declared.Definition!.IsSealed) return true;
        // A real newobj names the exact allocated class. A factory/HCall merely
        // returning an unsealed class does not provide that provenance.
        return operand is HNewObject fresh && fresh.Constructor.Name == ".ctor" &&
            !fresh.Constructor.IsStatic && !fresh.Constructor.IsVirtual && !fresh.Constructor.IsAbstract &&
            !fresh.Constructor.IsGenericDefinition && fresh.Constructor.ReturnType.IsVoid &&
            ReferenceEquals(fresh.Constructor.DeclaringType, declared.Definition);
    }

    private static bool NativeManagedClass(TypeSig source, TypeDef root, SigFactory sigs, Il2CppModel? model)
    {
        if (model == null || !CanonicalObject(root)) return false;
        var seen = new HashSet<TypeDef>();
        TypeSig? current = source;
        for (int depth = 0; current != null && depth < 64; depth++)
        {
            if (!ClosedReference(current) || current.Definition is not { IsInterface: false, IsValueType: false } type ||
                !seen.Add(type) || !NativeNonComDefinition(type, model)) return false;
            if (ReferenceEquals(type, root)) return true;
            if (type.BaseType == null) return false;
            current = sigs.Substitute(type.BaseType, (current as GenericInstSig)?.Arguments ?? [], []);
        }
        return false;
    }

    private static bool NativeNonComDefinition(TypeDef type, Il2CppModel model)
    {
        if ((type.Flags & (Import | WindowsRuntime)) != 0 ||
            (type.Namespace == "System" && type.Name is "__ComObject" or "__WinRTObject") ||
            type.Namespace.StartsWith("System.Runtime.InteropServices", StringComparison.Ordinal) ||
            type.Index < 0 || type.Index >= model.Types.Length || type.Index >= model.Metadata.Types.Length ||
            !ReferenceEquals(model.Types[type.Index], type)) return false;
        var row = model.Metadata.Types[type.Index];
        // Read the converter's native flag as well as reflection attributes.
        // Sealed alone, or a source TypeSig annotation, cannot prove this bit.
        return row.Flags == type.Flags && row.IsValueType == type.IsValueType && !row.IsImportOrWindowsRuntime;
    }

    private static bool BoxedManagedValue(HTypeExpr box, MethodDef caller, SigFactory sigs, Il2CppModel? model)
    {
        if (!box.Target.IsValueType || !ClosedType(box.Target) || box.Operand is not { } inner ||
            OperandType(inner, caller, sigs) is not { } actual || !SameType(actual, box.Target) ||
            inner.Type != null && !SameType(inner.Type, actual)) return false;
        // Primitive boxes have fixed managed classes. Other value types require
        // their genuine native metadata row; a bare value is never an object.
        if (box.Target is PrimitiveSig p)
            return p.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        return model != null && box.Target.Definition is { IsValueType: true } valueType &&
            NativeNonComDefinition(valueType, model);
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
    private bool TryManagedClassIsInst(Node call, Node? source, Node? klass, bool tail, bool fullRuntimeContract = false)
    {
        if (source == null || klass == null ||
            _m.FindType("System.Object") is not { } objectRoot) return false;
        // A rejected consumer must retain the original native class expression.
        // In particular, an interface/source rejection must not leave SKlass in
        // the load's shared semantic cache for this or another consumer.
        TypeSig? exactArrayElement = ExactArrayElementType(klass);
        TypeSig? target = exactArrayElement ?? EvalKlass(klass);
        if (target == null) return false;
        // The array-specific attempt only inspects an existing managed value.
        // Value(metadata) would report a new as-data problem before refusal.
        if (exactArrayElement != null && Eval(source) is not (SVal or SNewObject)) return false;
        HExpr operand = Value(source);
        HTypeExpr? test = exactArrayElement != null
            ? ManagedClassIsInstProof.CreateExactArrayElement(target, operand, _method, objectRoot, _m.Sigs, _m)
            : ManagedClassIsInstProof.Create(target, operand, _method, objectRoot, _m.Sigs, _m);
        if (test == null && fullRuntimeContract)
            test = ManagedClassIsInstProof.CreateRuntimeInterface(target, operand, _method, objectRoot, _m.Sigs)
                ?? ManagedClassIsInstProof.CreateRuntimeReferenceParameter(target, operand, _method, objectRoot, _m.Sigs)
                ?? ManagedClassIsInstProof.CreateRuntimeClassConstrainedParameter(target, operand, _method, objectRoot, _m);
        if (test == null) return false;
        HLocal value = ManagedClassIsInstProof.Capture(_h, _cur, test, call.Addr);
        FinishCall(call, value, ReturnKind.Integer, target, tail);
        RecordRuntimeInterfaceCast(call, source, klass, test, value, target, tail, fullRuntimeContract);
        return true;
    }
}
