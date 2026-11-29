using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A field formula matching an argument is not proof that the value has the argument's
/// declared type. Keep this proof local to constructor synthesis: uncertain expressions
/// retain their original stores/copies and the existing liveness rules.
/// </summary>
internal static class StructConstructorArguments
{
    internal static bool Compatible(MethodDef caller, TypeSig expected, HExpr value, ProgramAnalysis program) =>
        new Proof(caller, program.Model.Sigs).Accept(expected, value, 0);

    private sealed class Proof(MethodDef caller, SigFactory sigs)
    {
        private static bool Same(TypeSig? a, TypeSig? b) => a != null && ReferenceEquals(a, b);

        private static bool Closed(TypeSig? type) => type != null && !type.ContainsGenericParameter && (type switch
        {
            PrimitiveSig p => Number(p) || p.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.String or Il2CppTypeEnum.Object,
            TypeDefSig d => d.Definition.GenericParameters.Length == 0,
            GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length && g.Arguments.All(Closed),
            SzArraySig a => Closed(a.ElementType),
            ByRefSig r => Closed(r.ElementType),
            _ => false
        });

        private static bool Reference(TypeSig? type) => Closed(type) && !type!.IsValueType && type is not ByRefSig;
        private static bool Number(TypeSig? type) => type is PrimitiveSig { Element:
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 };
        private static bool Integer(TypeSig? type) => Number(type) && type is not PrimitiveSig
            { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 };
        private TypeSig Primitive(Il2CppTypeEnum element) => sigs.Primitive(element);
        private TypeSig? Annotated(HExpr value, TypeSig? declared) =>
            Closed(declared) && (value.Type == null || Same(value.Type, declared)) ? declared : null;

        private bool Assignable(TypeSig expected, TypeSig actual)
        {
            if (!Closed(expected) || !Closed(actual)) return false;
            if (Same(expected, actual)) return true;
            if (!Reference(expected) || !Reference(actual)) return false;
            // Object accepts proven managed references, never an unboxed value or a byref.
            if (expected is PrimitiveSig { Element: Il2CppTypeEnum.Object }) return true;
            bool SameInstantiation(TypeSig wanted, TypeSig found) =>
                ReferenceEquals(wanted.Definition, found.Definition) && wanted.Definition != null &&
                (wanted is GenericInstSig || found is GenericInstSig
                    ? ReferenceEquals(wanted, found)
                    : wanted.Definition.GenericParameters.Length == 0);
            TypeSig? Substitute(TypeSig current, TypeSig parent)
            {
                TypeSig result = current is GenericInstSig g ? sigs.Substitute(parent, g.Arguments, []) : parent;
                return Closed(result) ? result : null;
            }
            return InlineReceiverCompatibility.IsAssignable(expected, actual, SameInstantiation, Substitute);
        }

        internal bool Accept(TypeSig expected, HExpr value, int depth)
        {
            TypeSig? actual = Read(value, depth);
            return actual != null && (value is HConst { Value: null }
                ? Reference(expected) && Reference(actual) : Assignable(expected, actual));
        }

        private TypeSig? Owner(TypeDef definition, TypeSig? instantiated)
        {
            TypeSig owner = instantiated ?? definition.Sig;
            return Closed(owner) && ReferenceEquals(owner.Definition, definition) ? owner : null;
        }

        private TypeSig Substitute(TypeSig declared, TypeSig owner, TypeSig[]? methodArguments = null) =>
            sigs.Substitute(declared, owner is GenericInstSig g ? g.Arguments : [], methodArguments ?? []);

        private bool Receiver(TypeSig owner, HExpr? receiver, int depth)
        {
            if (receiver == null) return false;
            TypeSig? actual = Read(receiver, depth);
            if (owner.IsValueType && actual is ByRefSig byref) actual = byref.ElementType;
            return actual != null && Assignable(owner, actual);
        }

        private TypeSig? StackNumber(TypeSig? type) => Number(type) ? type is PrimitiveSig { Element:
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 }
                ? Primitive(Il2CppTypeEnum.I4) : type : null;

        private TypeSig? Read(HExpr value, int depth)
        {
            if (depth > 96) return null;
            int next = depth + 1;
            TypeSig? declared;
            switch (value)
            {
                case HLocal local:
                    declared = local.Variable.Type;
                    break;
                case HArg arg:
                    declared = arg.Index == -1 && !caller.IsStatic ? caller.DeclaringType.Sig :
                        arg.Index >= 0 && arg.Index < caller.Parameters.Length ? caller.Parameters[arg.Index].Type : null;
                    break;
                case HConst constant:
                    return Constant(constant);
                case HField field:
                {
                    TypeSig? owner = Owner(field.Field.DeclaringType, field.DeclaringType);
                    if (owner == null || (field.Field.IsStatic ? field.Object != null : !Receiver(owner, field.Object, next))) return null;
                    declared = Substitute(field.Field.Type, owner);
                    break;
                }
                case HCall call:
                {
                    TypeSig? owner = Owner(call.Method.DeclaringType, call.DeclaringType);
                    if (owner == null || call.Constrained != null ||
                        call.MethodArguments.Length != call.Method.GenericParameters.Length ||
                        !call.MethodArguments.All(Closed) || call.Arguments.Length != call.Method.Parameters.Length ||
                        (call.Method.IsStatic ? call.This != null : !Receiver(owner, call.This, next))) return null;
                    for (int k = 0; k < call.Arguments.Length; k++)
                        if (!Accept(Substitute(call.Method.Parameters[k].Type, owner, call.MethodArguments), call.Arguments[k], next)) return null;
                    declared = Substitute(call.Method.ReturnType, owner, call.MethodArguments);
                    break;
                }
                case HNewObject creation:
                {
                    TypeSig? owner = Owner(creation.Constructor.DeclaringType, creation.DeclaringType);
                    if (owner == null || !creation.Constructor.IsConstructor || creation.Constructor.IsStatic ||
                        creation.Arguments.Length != creation.Constructor.Parameters.Length) return null;
                    for (int k = 0; k < creation.Arguments.Length; k++)
                        if (!Accept(Substitute(creation.Constructor.Parameters[k].Type, owner), creation.Arguments[k], next)) return null;
                    declared = owner;
                    break;
                }
                case HConv conv:
                    if (!Number(Read(conv.Operand, next))) return null;
                    declared = Conversion(conv.Kind);
                    break;
                case HBinary binary:
                {
                    TypeSig? left = StackNumber(Read(binary.Left, next)), right = StackNumber(Read(binary.Right, next));
                    bool shift = binary.Op is HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn;
                    if (left == null || right == null || (shift
                        ? !Integer(left) || right is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 }
                        : !Same(left, right))) return null;
                    if (binary.Op is not (HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or HBinaryOp.Div or HBinaryOp.Rem) &&
                        !Integer(left)) return null;
                    declared = left;
                    break;
                }
                case HUnary unary:
                {
                    TypeSig? operand = Read(unary.Operand, next);
                    if (unary.Op == HUnaryOp.LogicalNot)
                    {
                        if (!Integer(operand) && operand is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean } && !Reference(operand)) return null;
                        declared = Primitive(Il2CppTypeEnum.Boolean);
                    }
                    else
                    {
                        declared = StackNumber(operand);
                        if (declared == null || unary.Op == HUnaryOp.Not && !Integer(declared)) return null;
                    }
                    break;
                }
                case HCompare compare:
                {
                    TypeSig? left = Read(compare.Left, next), right = Read(compare.Right, next);
                    if (left == null || right == null || !(Number(left) && Same(StackNumber(left), StackNumber(right)) ||
                        Reference(left) && Reference(right) && (compare.Op is HCompareOp.Eq or HCompareOp.Ne))) return null;
                    declared = Primitive(Il2CppTypeEnum.Boolean);
                    break;
                }
                case HSelect select:
                {
                    TypeSig? condition = Read(select.Condition, next);
                    if (condition is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } ||
                        !Closed(select.Type) || !Accept(select.Type!, select.WhenTrue, next) || !Accept(select.Type!, select.WhenFalse, next)) return null;
                    declared = select.Type;
                    break;
                }
                case HTypeExpr { Op: HTypeOp.Default, Operand: null } defaultValue:
                    declared = defaultValue.Target;
                    break;
                case HTypeExpr { Op: HTypeOp.CastClass or HTypeOp.IsInst, Operand: { } castOperand } cast:
                    if (!Reference(cast.Target) || !Reference(Read(castOperand, next))) return null;
                    declared = cast.Target;
                    break;
                case HAddressOf address:
                    if (address.Target is not (HLocal or HArg or HField or HElement) || Read(address.Target, next) is not { } addressedType) return null;
                    declared = sigs.ByRef(addressedType);
                    break;
                case HDeref dereference:
                    declared = Read(dereference.Pointer, next) is ByRefSig pointer ? pointer.ElementType : null;
                    break;
                case HElement element:
                    if (Read(element.Array, next) is not SzArraySig array ||
                        Read(element.Index, next) is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I or Il2CppTypeEnum.U }) return null;
                    declared = array.ElementType;
                    break;
                default:
                    // Opaque values and expression kinds without a declared-type proof are not
                    // new constructor inputs. This does not remove their original evaluation.
                    return null;
            }
            return Annotated(value, declared);
        }

        private TypeSig? Constant(HConst constant)
        {
            if (constant.Value == null) return Reference(constant.Type) ? constant.Type : null;
            if (constant.Type is not PrimitiveSig primitive) return null;
            bool valid = primitive.Element switch
            {
                Il2CppTypeEnum.String => constant.Value is string,
                Il2CppTypeEnum.Boolean => constant.Value is bool or 0 or 1,
                Il2CppTypeEnum.R4 => constant.Value is float,
                Il2CppTypeEnum.R8 => constant.Value is double,
                _ => IntegralConstant(constant.Value, primitive.Element)
            };
            return valid ? primitive : null;
        }

        private static bool IntegralConstant(object value, Il2CppTypeEnum type)
        {
            // BodyEmitter emits Int32/Int64 literals; an Int64 literal does not become
            // an Int32 stack value merely because its annotation claims a narrow type.
            if (value is not (int or long) || value is long && type is not
                (Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U)) return false;
            decimal number = value is int small ? small : (long)value;
            return type switch
            {
                Il2CppTypeEnum.I1 => number >= sbyte.MinValue && number <= sbyte.MaxValue,
                Il2CppTypeEnum.U1 => number >= byte.MinValue && number <= byte.MaxValue,
                Il2CppTypeEnum.I2 => number >= short.MinValue && number <= short.MaxValue,
                Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => number >= ushort.MinValue && number <= ushort.MaxValue,
                Il2CppTypeEnum.I4 => number >= int.MinValue && number <= int.MaxValue,
                Il2CppTypeEnum.U4 => number >= uint.MinValue && number <= uint.MaxValue,
                Il2CppTypeEnum.I8 or Il2CppTypeEnum.I => number >= long.MinValue && number <= long.MaxValue,
                Il2CppTypeEnum.U8 or Il2CppTypeEnum.U => number >= ulong.MinValue && number <= ulong.MaxValue,
                _ => false
            };
        }

        private TypeSig? Conversion(HConvKind kind) => kind switch
        {
            HConvKind.I1 or HConvKind.OvfI1 => Primitive(Il2CppTypeEnum.I1),
            HConvKind.U1 or HConvKind.OvfU1 => Primitive(Il2CppTypeEnum.U1),
            HConvKind.I2 or HConvKind.OvfI2 => Primitive(Il2CppTypeEnum.I2),
            HConvKind.U2 or HConvKind.OvfU2 => Primitive(Il2CppTypeEnum.U2),
            HConvKind.I4 or HConvKind.OvfI4 => Primitive(Il2CppTypeEnum.I4),
            HConvKind.U4 or HConvKind.OvfU4 => Primitive(Il2CppTypeEnum.U4),
            HConvKind.I8 or HConvKind.OvfI8 => Primitive(Il2CppTypeEnum.I8),
            HConvKind.U8 or HConvKind.OvfU8 => Primitive(Il2CppTypeEnum.U8),
            HConvKind.I => Primitive(Il2CppTypeEnum.I), HConvKind.U => Primitive(Il2CppTypeEnum.U),
            HConvKind.R4 => Primitive(Il2CppTypeEnum.R4),
            HConvKind.R8 or HConvKind.RUn => Primitive(Il2CppTypeEnum.R8),
            _ => null
        };
    }
}
