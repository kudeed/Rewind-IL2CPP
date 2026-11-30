using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Late generic binding can close a formal after its native integer lane was
    // translated. Rebuild only the exact two-word, padding-free aggregate here.
    // No arbitrary numeric-to-struct conversion and no memory reinterpretation.
    internal static void RebuildPackedCallArguments(ProgramAnalysis program, HMethod body)
    {
        static bool Word(TypeSig? type) => type is PrimitiveSig
            { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 };
        static HExpr? WordAtom(HExpr value) => value switch
        {
            // The emitted local's declared type is authoritative; a native
            // register-carrier annotation on its use cannot widen its storage.
            HLocal local when Word(local.Variable.Type) => new HLocal(local.Variable) { Type = local.Variable.Type },
            HConst or HArg when Word(value.Type) => value,
            _ => null,
        };
        static bool Atom(HExpr value) => WordAtom(value) != null;
        static bool Scalar(HExpr value) => Atom(value) ||
            value is HConv { Kind: HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 } c && Scalar(c.Operand);
        static bool Receiver(HExpr? value, int depth = 0) => depth <= 12 && (value == null || (value switch
        {
            HArg or HLocal => true,
            HField field => Receiver(field.Object, depth + 1),
            HAddressOf address => Receiver(address.Target, depth + 1),
            HDeref { Pointer: HArg or HLocal } => true,
            _ => false,
        }));
        TypeSig? ReceiverType(HExpr? value) => value switch
        {
            HAddressOf address => ReceiverType(address.Target),
            HLocal local => local.Variable.Type,
            // A field's original closed declaration survives native carrier
            // annotations. Instantiate only its own exact declaring type.
            HField field => program.Model.Sigs.Substitute(field.Field.Type,
                field.DeclaringType is GenericInstSig declaring ? declaring.Arguments : [], []),
            _ => value?.Type,
        };
        static HExpr? LowWord(HExpr value) =>
            value is HConv { Kind: HConvKind.U8, Operand: HConv { Kind: HConvKind.U4, Operand: var word } }
            ? WordAtom(word) : null;
        static bool Packed(HExpr value, out HExpr low, out HExpr high)
        {
            low = high = null!;
            if (value is not HBinary { Op: HBinaryOp.Or, Left: var left,
                    Right: HBinary { Op: HBinaryOp.Shl, Left: var upper, Right: HConst { Value: 32 or 32L } } }) return false;
            HExpr? a = LowWord(left), b = LowWord(upper);
            if (a == null || b == null) return false;
            low = a; high = b; return true;
        }

        foreach (HBlock block in body.Blocks)
        {
            for (int at = 0; at < block.Statements.Count; at++)
            {
                HStmt statement = block.Statements[at];
                HCall? call = statement switch
                {
                    HEval { Expression: HCall c } => c,
                    HAssign { Target: HLocal, Value: HCall c } => c,
                    _ => null,
                };
                if (call == null || call.NativeArgumentMap != null || call.NativeIndirectCdecl ||
                    call.Arguments.Length != call.Method.Parameters.Length || !Receiver(call.This)) continue;
                TypeSig? declaring = call.DeclaringType;
                TypeSig? receiver = ReceiverType(call.This);
                if (receiver is ByRefSig byref) receiver = byref.ElementType;
                if (receiver is GenericInstSig concrete && ReferenceEquals(concrete.Definition, call.Method.DeclaringType) && !Open(concrete))
                {
                    if (declaring is GenericInstSig prior && !Open(prior) && prior.Key != concrete.Key) continue;
                    if (declaring == null || Open(declaring)) declaring = concrete;
                }
                TypeSig[] classArguments = declaring is GenericInstSig owner ? owner.Arguments : [];
                for (int argument = 0; argument < call.Arguments.Length; argument++)
                {
                    TypeSig target = program.Model.Sigs.Substitute(call.Method.Parameters[argument].Type,
                        classArguments, call.MethodArguments);
                    if (target is ByRefSig || Open(target) ||
                        target.Definition is not { IsValueType: true, IsEnum: false } ||
                        !Packed(call.Arguments[argument], out HExpr low, out HExpr high)) continue;
                    // Earlier/later argument evaluation must not change either captured lane.
                    if (call.Arguments.Where((_, i) => i != argument).Any(x => !Scalar(x))) continue;
                    var layout = program.Layouts.Of(target);
                    if (!layout.Known || layout.Size != 8 || layout.Fields.Length != 2) continue;
                    var fields = layout.Fields.OrderBy(field => field.Offset).ToArray();
                    if (fields[0].Offset != 0 || fields[1].Offset != 4 ||
                        fields.Any(field => field.Size != 4 || !Word(field.Type) || field.Field.IsStatic ||
                            (field.Field.Attrs & FieldDef.AccessMask) != 6 ||
                            (field.Field.Attrs & FieldDef.InitOnly) != 0)) continue;
                    HVar local = body.NewLocal(target, "packedArgument");
                    local.AddressTaken = true;
                    HExpr[] words = [low, high];
                    for (int word = 0; word < 2; word++)
                    {
                        var field = fields[word];
                        var destination = new HField
                        {
                            Object = new HLocal(local) { Type = target },
                            Field = field.Field, DeclaringType = target, Type = field.Type,
                        };
                        // I4/U4 preserve the same low 32 bits including negative values.
                        var value = new HConv(field.Type is PrimitiveSig { Element: Il2CppTypeEnum.U4 }
                            ? HConvKind.U4 : HConvKind.I4, words[word]) { Type = field.Type };
                        block.Statements.Insert(at++, new HAssign(destination, value) { Address = statement.Address });
                    }
                    call.Arguments[argument] = new HLocal(local) { Type = target };
                    if (declaring is GenericInstSig) call.DeclaringType = declaring;
                }
            }
        }
    }
}
