using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ConstructorFolding
{
    // Allocation already initializes managed fields to default(T). Native code
    // can omit a constructor's redundant default-field store when the caller
    // overwrites that field before observing it. No effectful constructor may
    // be substituted on that basis.
    private static bool TryFoldZeroInitialized(HBlock block, int at, HLocal target, TypeSig type, MethodPipeline pipeline)
    {
        if (type.Definition is not { IsValueType: false } definition || target.Variable.AddressTaken ||
            at + 1 >= block.Statements.Count || block.Statements[at + 1] is not HEval
            { Expression: HCall { Method.Name: ".ctor", This: HLocal self, Arguments.Length: 0 } original } ||
            !ReferenceEquals(self.Variable, target.Variable) || original.Virtual ||
            original.Method.DeclaringType.FullName != "System.Object" || original.Method.IsStatic ||
            pipeline.ConstructorBody(original.Method, []) is not { Blocks: [{ Statements: [HReturn { Value: null }] }] }) return false;
        TypeSig[] arguments = type is GenericInstSig g ? g.Arguments : [];
        foreach (MethodDef constructor in definition.Methods)
        {
            if (constructor.Name != ".ctor" || constructor.IsStatic || constructor.Parameters.Length != 0 ||
                pipeline.ConstructorBody(constructor, arguments) is not { Blocks: [{ Statements: var statements }] } ||
                !IsZeroInitializedTemplate(statements, original.Method)) continue;
            var made = new HAssign(target, new HNewObject
            {
                Constructor = constructor, DeclaringType = type is GenericInstSig ? type : null,
                Arguments = [], Type = type,
            }) { Address = block.Statements[at].Address };
            block.Statements[at] = made;
            block.Statements.RemoveAt(at + 1);
            return true;
        }
        return false;
    }

    internal static bool IsZeroInitializedTemplate(IReadOnlyList<HStmt> statements, MethodDef emptyBase)
    {
        if (statements.Count == 0 || statements[^1] is not HReturn { Value: null }) return false;
        bool root(HExpr? e) => e is HArg { Index: -1 } || e is HField { Field.IsStatic: false, Type.IsValueType: true } f && root(f.Object);
        bool zero(HExpr value, TypeSig? target) => value switch
        {
            HTypeExpr { Op: HTypeOp.Default } d => target != null && d.Target.Key == target.Key,
            HConst c => c.Value switch
            {
                null => target != null && !target.IsValueType,
                bool v => !v,
                byte v => v == 0, sbyte v => v == 0, short v => v == 0, ushort v => v == 0,
                int v => v == 0, uint v => v == 0, long v => v == 0, ulong v => v == 0,
                float v => BitConverter.SingleToInt32Bits(v) == 0,
                double v => BitConverter.DoubleToInt64Bits(v) == 0,
                _ => false,
            },
            _ => false,
        };
        int baseCalls = 0;
        foreach (HStmt statement in statements.Take(statements.Count - 1))
        {
            if (statement is HEval { Expression: HCall call } && ReferenceEquals(call.Method, emptyBase) &&
                !call.Virtual && call.This is HArg { Index: -1 } && call.Arguments.Length == 0)
            { baseCalls++; continue; }
            if (statement is HAssign { Target: HField { Field.IsStatic: false } field, Value: var value } &&
                root(field.Object) && zero(value, field.Type)) continue;
            return false;
        }
        return baseCalls == 1;
    }
}
