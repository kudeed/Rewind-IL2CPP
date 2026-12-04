using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// A direct ARM64 tail branch may return an HFA with more FP registers than
    /// its caller observes (for example three floats followed by a two-float
    /// return). Both complete ABI contracts and flat public layouts must agree
    /// on the leading register lanes. Execute the callee once, then copy those
    /// scalar fields; never reinterpret a struct, duplicate a call, or synthesize
    /// a conversion operator.
    /// </summary>
    private HExpr? TailHfaPrefixReturn(Node site, HExpr value, ReturnKind kind, TypeSig aggregate)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_TAIL_HFA_PREFIX") != null ||
            _m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            site.Dead || site.Op != Op.TailCall ||
            site.Aux is not CallInfo { Indirect: false, NoReturn: false, Target: > 0 } native ||
            kind != ReturnKind.FloatAggregate || !_abi.Known ||
            _abi.Return != ReturnKind.FloatAggregate || _abi.UsesFullySharedReturnBuffer ||
            _abi.UsesFullySharedRuntime || _abi.ReturnBuffer != null ||
            _method.IsGenericDefinition || _method.DeclaringType.IsGenericDefinition ||
            _method.ReturnType.Key != _abi.ReturnType.Key ||
            value is not HCall callee || callee.Virtual || callee.Constrained != null ||
            callee.Method.IsGenericDefinition || callee.Method.DeclaringType.IsGenericDefinition ||
            callee.DeclaringType is GenericInstSig || callee.MethodArguments.Length != 0 ||
            callee.Method.Address != native.Target ||
            callee.Type?.Key != aggregate.Key || callee.Method.ReturnType.Key != aggregate.Key ||
            aggregate.Key == _abi.ReturnType.Key)
            return null;

        MethodAbi abi = _p.Abi.For(callee.Method, [], []);
        if (!abi.Known || abi.Return != ReturnKind.FloatAggregate ||
            abi.ReturnType.Key != aggregate.Key || abi.UsesFullySharedReturnBuffer ||
            abi.UsesFullySharedRuntime || abi.ReturnBuffer != null ||
            _abi.ReturnIsDouble != abi.ReturnIsDouble ||
            _abi.ReturnCount is < 1 or > 3 || abi.ReturnCount <= _abi.ReturnCount || abi.ReturnCount > 4)
            return null;

        int scalarBytes = abi.ReturnIsDouble ? 8 : 4;
        Il2CppTypeEnum scalarKind = abi.ReturnIsDouble ? Il2CppTypeEnum.R8 : Il2CppTypeEnum.R4;
        FieldSlot[]? Fields(TypeSig type, MethodAbi contract)
        {
            if (type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false } owner } ||
                owner.IsGenericDefinition || type.ContainsGenericParameter ||
                (owner.Flags & TypeDef.LayoutMask) != TypeDef.SequentialLayout ||
                !PointerAggregateScalars.Nameable(type, _method.DeclaringType))
                return null;
            TypeLayout layout = _p.Layouts.Of(type);
            FieldDef[] declared = owner.Fields.Where(f => !f.IsStatic && !f.IsLiteral).ToArray();
            if (!layout.Known || layout.Size != contract.ReturnSize ||
                layout.Size != contract.ReturnCount * scalarBytes ||
                layout.Fields.Length != contract.ReturnCount || declared.Length != layout.Fields.Length)
                return null;
            FieldSlot[] fields = layout.Fields.OrderBy(f => f.Offset).ToArray();
            for (int i = 0; i < fields.Length; i++)
            {
                FieldSlot slot = fields[i];
                // LayoutCalculator.FromRecorded removes the boxed object header
                // from value-type offsets. Recheck the live metadata as well as
                // its cached layout before accepting each ABI lane.
                if (slot.Field.Offset < _header || slot.Field.Offset - _header != slot.Offset ||
                    slot.Offset != i * scalarBytes || slot.Size != scalarBytes ||
                    slot.Field.IsStatic || slot.Field.IsLiteral ||
                    (slot.Field.Attrs & FieldDef.AccessMask) != 6 ||
                    !ReferenceEquals(slot.Field.DeclaringType, owner) ||
                    declared.Count(f => ReferenceEquals(f, slot.Field)) != 1 ||
                    fields.Count(f => ReferenceEquals(f.Field, slot.Field)) != 1 ||
                    slot.Type is not PrimitiveSig scalar || scalar.Element != scalarKind ||
                    slot.Field.Type.Key != slot.Type.Key)
                    return null;
            }
            return fields;
        }

        FieldSlot[]? source = Fields(aggregate, abi);
        FieldSlot[]? destination = Fields(_abi.ReturnType, _abi);
        if (source == null || destination == null ||
            destination.Any(f => (f.Field.Attrs & FieldDef.InitOnly) != 0)) return null;

        // Register both locals only after the entire source and destination have
        // been checked, including the discarded source lanes.
        HVar snapshot = _h.NewLocal(aggregate, "tailHfa");
        snapshot.AddressTaken = true;
        HVar result = _h.NewLocal(_abi.ReturnType, "tailPrefix");
        result.AddressTaken = true;
        var held = new HLocal(snapshot) { Type = aggregate };
        var returned = new HLocal(result) { Type = _abi.ReturnType };
        Emit(new HAssign(held, value), site.Addr);
        for (int i = 0; i < destination.Length; i++)
            Emit(new HAssign(
                new HField { Object = returned, Field = destination[i].Field,
                    DeclaringType = _abi.ReturnType, Type = destination[i].Type },
                new HField { Object = held, Field = source[i].Field,
                    DeclaringType = aggregate, Type = source[i].Type }), site.Addr);
        _h.Notes.Add("restored ARM64 HFA tail return from the exact leading FP registers");
        return returned;
    }
}
