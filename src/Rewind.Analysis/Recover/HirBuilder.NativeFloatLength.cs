using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<ulong, NativeFloatLength?> _nativeFloatLengths = [];

    private bool TryEmitNativeFloatLength(Node call, ulong target, bool tail)
    {
        if (_ptr != 8 || _fn.Regs.SharedPositions ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            IntAt(call, 0) is not { } input) return false;
        if (!_nativeFloatLengths.TryGetValue(target, out NativeFloatLength? operation))
            _nativeFloatLengths[target] = operation = NativeFloatLength.Recognize(_p, target);
        if (operation == null || ClassConstructorRunner() is not { } runner) return false;

        HExpr? firstRead, pairRead;
        if (!NativeFloatFrameReads(call, input, out firstRead, out pairRead))
        {
            TypeSig type;
            HExpr? location = null;
            int? frameOffset = null;
            Sem meaning = Peek(input);
            if (meaning is SRef reference)
            {
                type = reference.Type;
                location = reference.Location;
            }
            else if (meaning is SFrame frame && !FrameConflicts.Contains(frame.Offset) &&
                     _frameTypes.TryGetValue(frame.Offset, out TypeSig? held))
            {
                type = held;
                frameOffset = frame.Offset;
            }
            else if (meaning is SVal { Type: ByRefSig byref } value)
            {
                type = byref.ElementType;
                location = new HDeref(value.Expr) { Type = type };
            }
            else return false;
            if (!type.IsValueType || type.ContainsGenericParameter ||
                !RuntimeIndependentStorage(type, unmanaged: true) ||
                _p.Layouts.Of(type) is not { Known: true, Size: 12, Fields.Length: 3 } layout) return false;
            for (int index = 0; index < 3; index++)
            {
                FieldSlot[] fields = layout.Fields.Where(field => field.Offset == index * 4 &&
                    field.Size == 4 && field.Type.Key == _float.Key).ToArray();
                if (fields.Length != 1 || (fields[0].Field.Attrs & FieldDef.AccessMask) != 6) return false;
            }
            if (frameOffset is int offset)
                location = new HLocal(FrameVar(offset, type)) { Type = type };
            if (location == null || !StableStorageAddress(location, 0) ||
                FieldPlace(location, type, 0, 4) is not PLocation { Location: HField firstField } ||
                firstField.Type?.Key != _float.Key) return false;
            firstRead = firstField;
            HExpr origin = new HAddressOf(location) { Type = _m.Sigs.ByRef(type) };
            HExpr pairAddress = new HBinary(HBinaryOp.Add, origin, new HConst(4L, _nint)) { Type = _m.Sigs.ByRef(_ulong) };
            pairRead = new HDeref(pairAddress) { Type = _ulong, Unaligned = true };
        }
        // Both original reads precede class initialization, which may throw or run managed code.
        HVar x = _h.NewLocal(_float, "lengthX"), yz = _h.NewLocal(_ulong, "lengthYZ");
        HExpr X() => new HLocal(x) { Type = _float };
        HExpr YZ() => new HLocal(yz) { Type = _ulong };
        Emit(new HAssign(X(), firstRead!), call.Addr);
        Emit(new HAssign(YZ(), pairRead!), call.Addr);
        var token = new HTypeExpr(HTypeOp.TypeToken, operation.InitializedType, null) { Type = runner.Parameters[0].Type };
        Emit(new HEval(new HCall { Method = runner, Arguments = [token], Type = _void }), call.Addr);
        HExpr Square(int index)
        {
            HExpr Value()
            {
                if (index == 0) return X();
                HExpr bits = index == 1 ? YZ() :
                    new HBinary(HBinaryOp.ShrUn, YZ(), new HConst(32, _int)) { Type = _ulong };
                return ValueFromBits(new HConv(HConvKind.I4, bits) { Type = _int }, _float, 4);
            }
            return new HBinary(HBinaryOp.Mul, Value(), Value()) { Type = _float };
        }
        HExpr first = new HBinary(HBinaryOp.Add, Square(0), Square(1)) { Type = _float };
        HExpr sum = new HBinary(HBinaryOp.Add, first, Square(2)) { Type = _float };
        FinishCall(call, MathCall("Sqrt", false, sum), ReturnKind.Float, _float, tail);
        return true;
    }
}
