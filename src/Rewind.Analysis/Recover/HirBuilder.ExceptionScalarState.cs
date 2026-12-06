using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<ExceptionScalarState, HVar> _exceptionScalarLocals = [];
    private readonly HashSet<ExceptionScalarState> _failedExceptionScalars = [];
    private readonly HashSet<Node> _exceptionScalarInputLoads = [];
    private readonly HashSet<Node> _materializedExceptionScalars = [];
    private readonly HashSet<ExceptionScalarState> _exceptionScalarPlans = [];

    private static ExceptionScalarState? ExceptionScalarAddress(Node address) =>
        address is { Op: Op.Idiom, Type: VT.I64, In.Length: 0, Aux: ExceptionScalarState state } &&
        address.Imm == (long)IdiomKind.ExceptionScalarAddress && ReferenceEquals(address, state.Address) ? state : null;

    private bool ExceptionScalarCurrent(ExceptionScalarState state, string phase)
    {
        if (!ReferenceEquals(state.Owner, _fn) || _failedExceptionScalars.Contains(state)) return false;
        bool current = state.Current(out string reason);
        state.ObserveBuilderCurrent(phase, System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(_h), current, reason);
        return current;
    }

    private HVar ExceptionScalarLocal(ExceptionScalarState state)
    {
        if (!_exceptionScalarLocals.TryGetValue(state, out HVar? local))
            _exceptionScalarLocals[state] = local = _h.NewLocal(_int, "ehState");
        return local;
    }

    private void PlanExceptionScalarMaterialization()
    {
        var states = _fn.Blocks.SelectMany(block => block.Nodes)
            .Where(node => !node.Dead && node.Op is Op.Load or Op.Store && node.In.Length > 0)
            .Select(node => ExceptionScalarAddress(node.In[0])).Where(state => state != null)
            .Cast<ExceptionScalarState>().Distinct();
        foreach (ExceptionScalarState state in states)
        {
            if (!ReferenceEquals(state.Owner, _fn) || state.Read == null) continue;
            _exceptionScalarPlans.Add(state);
            // A landing read is a value snapshot, not an alias of the mutable
            // private cell. Likewise its original native loads keep their own
            // time even when later captures are their only remaining readers.
            _materialize.Add(state.Read);
            if (!ExceptionScalarCurrent(state, "plan-materialization")) continue;
            foreach (Node load in state.NativeLoads)
            {
                _exceptionScalarInputLoads.Add(load);
                _materialize.Add(load);
            }
        }
    }

    private static bool ExceptionInteger(TypeSig? type) => type is PrimitiveSig {
        Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 };

    // Captures copy already evaluated scalar values. They never delay a field
    // load, reinterpret an object pointer as an integer, or introduce a checked
    // conversion, call, dereference or other new possible exception.
    private bool ExceptionScalarValue(HExpr expression, int depth = 0)
    {
        if (depth > 64 || !ExceptionInteger(expression.Type)) return false;
        return expression switch
        {
            HConst c => c.Value is bool or char or sbyte or byte or short or ushort or int or uint or long or ulong,
            HLocal local => _h.Locals.Contains(local.Variable) && ExceptionInteger(local.Variable.Type) &&
                expression.Type!.Key == local.Variable.Type.Key,
            HArg argument => argument.Index >= 0 && argument.Index < _method.Parameters.Length &&
                ExceptionInteger(_method.Parameters[argument.Index].Type) &&
                expression.Type!.Key == _method.Parameters[argument.Index].Type.Key,
            HConv conversion when conversion.Kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or
                HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 => ExceptionScalarValue(conversion.Operand, depth + 1),
            HUnary unary when unary.Op is HUnaryOp.Neg or HUnaryOp.Not or HUnaryOp.LogicalNot =>
                ExceptionScalarValue(unary.Operand, depth + 1),
            HBinary binary when binary.Op is HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor =>
                ExceptionScalarValue(binary.Left, depth + 1) && ExceptionScalarValue(binary.Right, depth + 1),
            _ => false,
        };
    }

    private bool TryExceptionScalarRead(Node node, out Sem value)
    {
        value = SJunk.Instance;
        if (node.In.Length != 1 || ExceptionScalarAddress(node.In[0]) is not { } state) return false;
        value = state.OwnsRead(node) && ExceptionScalarCurrent(state, "landing-read")
            ? new SVal(new HLocal(ExceptionScalarLocal(state)) { Type = _int }) : SLostRegister.Instance;
        return true;
    }

    private bool TryMaterializeExceptionScalar(Node node)
    {
        if (node.Op != Op.Load) return false;
        bool privateRead = node.In.Length == 1 && ExceptionScalarAddress(node.In[0]) != null;
        if (!privateRead && !_exceptionScalarInputLoads.Contains(node)) return false;
        if (!_materializedExceptionScalars.Add(node)) return true;
        Sem value;
        if (privateRead)
        {
            TryExceptionScalarRead(node, out value);
            if (value is SLostRegister) { _sem[node] = value; return true; }
        }
        else value = Compute(node);
        if (value is not SVal scalar || !ExceptionInteger(scalar.Type))
        {
            foreach (ExceptionScalarState state in _exceptionScalarPlans.Where(state => state.NativeLoads.Contains(node)))
                _failedExceptionScalars.Add(state);
            _sem[node] = SLostRegister.Instance;
            Problem(LostRegisterUsed);
            return true;
        }
        HVar snapshot = Temp(scalar.Type, VT.I32);
        Emit(new HAssign(new HLocal(snapshot) { Type = snapshot.Type }, scalar.Expr), node.Addr);
        _sem[node] = new SVal(new HLocal(snapshot) { Type = snapshot.Type });

        return true;
    }

    private bool TryEmitExceptionScalarCapture(Node node)
    {
        if (node.In.Length == 0 || ExceptionScalarAddress(node.In[0]) is not { } state) return false;
        if (!state.ReadNeeded) return true;
        if (!state.OwnsStore(node, out bool active) || !ExceptionScalarCurrent(state, "emit-capture"))
        {
            if (_failedExceptionScalars.Add(state)) Problem(LostRegisterUsed);
            return true;
        }
        if (!active) return true;
        HExpr value = ValueFor(node.In[1], _int);
        if (!ExceptionScalarValue(value))
        {
            if (_failedExceptionScalars.Add(state)) Problem(LostRegisterUsed);
            return true;
        }
        Emit(new HAssign(new HLocal(ExceptionScalarLocal(state)) { Type = _int }, value), node.Addr);
        return true;
    }
}
