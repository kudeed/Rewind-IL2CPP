using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

// Read-only inspection of the already recovered HMethod. This collector never
// owns or invokes ProgramAnalysis, Lift, Recover, Build, or BodyEmitter.
public static class NativeAddressTypeObserver276
{
    public sealed record Entry(string kind, string result, string left, string right,
        string path, string leftNode, string rightNode, bool nativeTypedResult);
    public sealed record Observation(int schema, int methodIndex, bool sameOriginalRecovery,
        bool additionalLift, bool additionalRecover, int nativeTypedCount, Entry[] entries);

    public static Observation Collect(HMethod method)
    {
        var entries = new List<Entry>();
        var ancestors = new HashSet<HExpr>(ReferenceEqualityComparer.Instance);
        string TypeName(TypeSig? type) => type switch
        {
            null => "<unannotated>",
            PrimitiveSig primitive => "PrimitiveSig:" + primitive.Element,
            _ => type.GetType().Name + ":" + type.ShortName
        };
        TypeSig? OperandType(HExpr expression) => expression is HLocal local ? local.Variable.Type : expression.Type;
        bool Native(TypeSig? type) => type is PointerSig or PrimitiveSig { Element: Il2CppTypeEnum.I or Il2CppTypeEnum.U };
        void Visit(HExpr? expression, string path)
        {
            if (expression == null) return;
            if (!ancestors.Add(expression)) throw new InvalidDataException("Cyclic HIR expression at " + path);
            if (ancestors.Count > 1024) throw new InvalidDataException("Excessive HIR expression depth at " + path);
            try
            {
                if (expression is HBinary binary && binary.Op is HBinaryOp.Add or HBinaryOp.Sub)
                    entries.Add(new Entry(binary.Op.ToString(), TypeName(binary.Type), TypeName(OperandType(binary.Left)),
                        TypeName(OperandType(binary.Right)), path, binary.Left.GetType().Name, binary.Right.GetType().Name,
                        Native(binary.Type)));
                switch (expression)
                {
                    case HConst or HArg or HLocal or HMemberToken: break;
                    case HField field: Visit(field.Object, path + ".object"); break;
                    case HElement element: Visit(element.Array, path + ".array"); Visit(element.Index, path + ".index"); break;
                    case HArrayLength length: Visit(length.Array, path + ".array"); break;
                    case HAddressOf address: Visit(address.Target, path + ".target"); break;
                    case HDeref dereference: Visit(dereference.Pointer, path + ".pointer"); break;
                    case HUnary unary: Visit(unary.Operand, path + ".operand"); break;
                    case HBinary operation: Visit(operation.Left, path + ".left"); Visit(operation.Right, path + ".right"); break;
                    case HCompare compare: Visit(compare.Left, path + ".left"); Visit(compare.Right, path + ".right"); break;
                    case HConv conversion: Visit(conversion.Operand, path + ".operand"); break;
                    case HCall call:
                        Visit(call.This, path + ".this");
                        for (int i = 0; i < call.Arguments.Length; i++) Visit(call.Arguments[i], path + ".arguments[" + i + "]");
                        break;
                    case HNewObject creation:
                        for (int i = 0; i < creation.Arguments.Length; i++) Visit(creation.Arguments[i], path + ".arguments[" + i + "]");
                        break;
                    case HNewArray array: Visit(array.Length, path + ".length"); break;
                    case HTypeExpr typed: Visit(typed.Operand, path + ".operand"); break;
                    case HMethodPointer methodPointer: Visit(methodPointer.VirtualOn, path + ".virtualOn"); break;
                    case HCachedDelegate cached: Visit(cached.Cache, path + ".cache"); Visit(cached.Creation, path + ".creation"); break;
                    case HSelect select:
                        Visit(select.Condition, path + ".condition"); Visit(select.WhenTrue, path + ".whenTrue"); Visit(select.WhenFalse, path + ".whenFalse");
                        break;
                    case HOpaque opaque:
                        for (int i = 0; i < opaque.Operands.Length; i++) Visit(opaque.Operands[i], path + ".operands[" + i + "]");
                        break;
                    default: throw new InvalidDataException("Unobserved HIR expression kind " + expression.GetType().Name);
                }
            }
            finally { ancestors.Remove(expression); }
        }
        for (int blockIndex = 0; blockIndex < method.Blocks.Count; blockIndex++)
        {
            HBlock block = method.Blocks[blockIndex];
            for (int statementIndex = 0; statementIndex < block.Statements.Count; statementIndex++)
            {
                HStmt statement = block.Statements[statementIndex];
                string path = "blocks[" + blockIndex + "](L" + block.Id + ").statements[" + statementIndex + "]";
                switch (statement)
                {
                    case HAssign assignment: Visit(assignment.Target, path + ".target"); Visit(assignment.Value, path + ".value"); break;
                    case HEval evaluate: Visit(evaluate.Expression, path + ".expression"); break;
                    case HReturn result: Visit(result.Value, path + ".value"); break;
                    case HThrow thrown: Visit(thrown.Exception, path + ".exception"); break;
                    case HBranch branch: Visit(branch.Condition, path + ".condition"); break;
                    case HSwitch selection: Visit(selection.Value, path + ".value"); break;
                    case HJump or HEndFinally: break;
                    default: throw new InvalidDataException("Unobserved HIR statement kind " + statement.GetType().Name);
                }
            }
        }
        return new Observation(1, method.Method.Index, true, false, false,
            entries.Count(entry => entry.nativeTypedResult), entries.ToArray());
    }
}
