using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A successful `d is Action` branch refines the invocation even though invoke_impl itself is
    // a field already present on System.Delegate, so ordinary field lookup needs no refinement.
    private HExpr? TestedDelegateReceiver(Node call, Node pointer, HExpr receiver)
    {
        TypeDef? basis = _m.FindType("System.Delegate");
        if (_ptr != 8 || basis == null || !ReferenceEquals(basis.Assembly, _object.Definition?.Assembly) ||
            call.Aux is not CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } info ||
            info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1) return null;
        FieldDef? Field(string name)
        {
            FieldDef[] fields = basis.Fields.Where(f => !f.IsStatic && f.Name == name && f.Offset >= _header).ToArray();
            return fields is [var field] && _p.Layouts.SizeOf(field.Type) is { Known: true, Size: 8 } ? field : null;
        }
        if (Field("invoke_impl") is not { } invokeField || Field("method_code") is not { } codeField ||
            Field("method") is not { } methodField || DelegateFieldObject(pointer, invokeField) is not { } obj ||
            !_sem.TryGetValue(obj, out Sem? bound) || bound is not SVal value ||
            !SameDelegateObject(receiver, value.Expr) || TestedType(obj) is not { Definition.IsDelegate: true } tested ||
            !IsReference(tested) || Open(tested) || !Nameable(tested)) return null;
        TypeDef definition = tested.Definition!;
        TypeSig[] classes = tested is GenericInstSig generic ? generic.Arguments : [];
        if (classes.Length != definition.GenericParameters.Length) return null;
        MethodDef[] methods = definition.Methods.Where(m => m.Name == "Invoke" && !m.IsStatic &&
            m.IsVirtual && m.GenericParameters.Length == 0).ToArray();
        if (methods is not [var invoke]) return null;
        MethodAbi abi = _p.Abi.For(invoke, classes, []);
        if (!abi.Known || abi.UsesFullGenericSharing || abi.This is not { Pass: PassKind.Integer, Count: 1, Size: 8 } self ||
            abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray() is not [var descriptor] ||
            descriptor.Pass != PassKind.Integer || descriptor.Count != 1 || descriptor.Size != 8 ||
            IntAt(call, self.Position) is not { } code || IntAt(call, descriptor.Position) is not { } method ||
            !ReferenceEquals(DelegateFieldObject(code, codeField), obj) ||
            !ReferenceEquals(DelegateFieldObject(method, methodField), obj)) return null;
        // The branch proves this cast on this exact captured object; the delegate and all arguments
        // remain the original SSA values. No DynamicInvoke wrapper or guessed delegate signature.
        return new HTypeExpr(HTypeOp.CastClass, tested, receiver) { Type = tested };
    }

    private Node? DelegateFieldObject(Node value, FieldDef field)
    {
        if (value.Op != Op.Load || !OrdinaryMetadataPointerLoad(value) ||
            value.In[0] is not { Op: Op.Add, In.Length: 2 } address ||
            !address.In[1].IsConst || IrBuilder.SImm(address.In[1]) != field.Offset) return null;
        return address.In[0];
    }

    private static bool SameDelegateObject(HExpr left, HExpr right) =>
        ReferenceEquals(left, right) ||
        left is HLocal a && right is HLocal b && ReferenceEquals(a.Variable, b.Variable) ||
        left is HArg x && right is HArg y && x.Index == y.Index;
}
