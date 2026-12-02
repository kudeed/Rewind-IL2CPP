using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Preserve an original Int32 enum argument, including ARM64 W-register copies.
/// An integer with the same bits is not evidence of the declared enum type.
/// </summary>
internal static class TypedEnumDispatchArgumentProof
{
    internal static bool CanonicalI4(Il2CppModel model, LayoutCalculator layouts, TypeSig type)
    {
        if (type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: true,
                IsInterface: false, IsGenericDefinition: false, IsByRefLike: false } definition } ||
            definition.Index < 0 || definition.Index >= model.Types.Length ||
            !ReferenceEquals(model.Types[definition.Index], definition) ||
            !ReferenceEquals(definition.Sig, type) || type.Key != "D" + definition.Index ||
            !ReferenceEquals(definition.EnumUnderlyingType, model.Sigs.Primitive(Il2CppTypeEnum.I4)) ||
            definition.Sizes.InstanceSize != 20 || definition.Sizes.NativeSize != 4)
            return false;
        FieldDef[] fields = definition.Fields.Where(f => !f.IsStatic).ToArray();
        if (fields.Length != 1 || fields[0] is not { Name: "value__", Offset: 16 } value ||
            value.Index < 0 || value.Index >= model.Fields.Length ||
            !ReferenceEquals(model.Fields[value.Index], value) ||
            !ReferenceEquals(value.DeclaringType, definition) ||
            !ReferenceEquals(value.Type, definition.EnumUnderlyingType)) return false;
        var layout = layouts.SizeOf(type);
        return layout.Known && layout.Size == 4 && layout.Align == 4;
    }

    internal static Node? Origin(Node argument)
    {
        Node original = NarrowIntegerDispatchArgumentProof.Origin(argument, Il2CppTypeEnum.I4) ?? argument;
        return argument is { Dead: false, Type: VT.I64 } &&
            original is { Dead: false, Op: Op.Param, Type: VT.I64, Aux: null, In.Length: 0 }
                ? original : null;
    }

    internal static bool Unwritten(IEnumerable<HBlock> blocks, int index)
    {
        bool changed = false;
        foreach (HBlock block in blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign assignment && Contains(assignment.Target, index)) changed = true;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf address && Contains(address.Target, index)) changed = true;
                // BodyEmitter takes struct receivers and bare ref arguments by address.
                if (expression is HCall call &&
                    (Contains(call.This, index) || Escapes(call.Method, call.Arguments, index))) changed = true;
                if (expression is HNewObject created && Escapes(created.Constructor, created.Arguments, index))
                    changed = true;
            });
        }
        return !changed;
    }

    private static bool Escapes(MethodDef method, HExpr[] arguments, int index)
    {
        for (int i = 0; i < arguments.Length; i++)
            if (i < method.Parameters.Length && method.Parameters[i].Type is ByRefSig or PointerSig &&
                Contains(arguments[i], index)) return true;
        return false;
    }

    private static bool Contains(HExpr? expression, int index)
    {
        if (expression == null) return false;
        bool found = false;
        FinallyFolding.Visit(expression, value => found |= value is HArg argument && argument.Index == index);
        return found;
    }
}

public sealed partial class HirBuilder
{
    private bool TypedEnumDispatchArgument(Node call, Node argument, AbiParam parameter,
        ClosedInterfaceDispatchContract? binding)
    {
        if (!_building || _peeking != 0 || _ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            !ReferenceEquals(_node, call) || binding == null ||
            parameter is not { Role: ParamRole.Argument, Pass: PassKind.Integer,
                Count: 1, Size: 4, IsDouble: false, Position: >= 1 and <= 7, Type: { } expected } ||
            parameter.ArgumentIndex < 0 || parameter.ArgumentIndex >= binding.ParameterTypes.Length ||
            !ReferenceEquals(binding.ParameterTypes[parameter.ArgumentIndex], expected) ||
            !ReferenceEquals(RetainedInterfaceSearchProof.Argument(call, parameter.Position), argument) ||
            !TypedEnumDispatchArgumentProof.CanonicalI4(_m, _p.Layouts, expected) ||
            TypedEnumDispatchArgumentProof.Origin(argument) is not { } origin ||
            !_sem.TryGetValue(origin, out Sem? meaning) || meaning is not SVal { Expr: HArg source } ||
            source.Index < 0 || source.Index >= _method.Parameters.Length ||
            _method.Parameters[source.Index].Position != source.Index ||
            !ReferenceEquals(_method.Parameters[source.Index].Type, expected) ||
            !ReferenceEquals(source.Type, expected) ||
            _method.IsGenericDefinition || _method.DeclaringType.IsGenericDefinition ||
            _l.ClassArguments.Length != 0 || _l.MethodArguments.Length != 0 ||
            _method.Index < 0 || _method.Index >= _m.Methods.Length ||
            !ReferenceEquals(_m.Methods[_method.Index], _method)) return false;

        // SameAbi is the shared structural comparison only; no aggregate-argument
        // admission is reused. Fresh conventions still share the normal layout
        // service; CanonicalI4 above separately checks the actual enum definition.
        MethodAbi consumer = _p.Abi.For(binding.Method, binding.ClassArguments, []);
        if (!binding.MatchesAbi(binding.Method, consumer) ||
            !consumer.Params.Any(p => ReferenceEquals(p, parameter)) ||
            !WholeAggregateCallArgumentProof.SameAbi(consumer,
                new Aapcs64Abi(_m, _p.Layouts).For(binding.Method, binding.ClassArguments, [])) ||
            !_abi.Known || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer ||
            !WholeAggregateCallArgumentProof.SameAbi(_abi,
                new Aapcs64Abi(_m, _p.Layouts).For(_method, [], []))) return false;

        AbiParam[] incoming = _abi.Params.Where(p =>
            p.Role == ParamRole.Argument && p.ArgumentIndex == source.Index).ToArray();
        if (incoming.Length != 1 || incoming[0] is not
                { Pass: PassKind.Integer, Count: 1, Size: 4, IsDouble: false, Position: >= 0 and <= 7 } original ||
            !ReferenceEquals(original.Type, expected) || origin.Imm != original.Position ||
            !_fn.Params.TryGetValue(original.Position, out Node? physical) || !ReferenceEquals(physical, origin) ||
            !TypedEnumDispatchArgumentProof.Unwritten(_hblock.Values, source.Index)) return false;

        // BuildCall still uses the original argument and its existing ValueFor
        // coercion. No integer is retagged, no field is reread, no MIR or diagnostic
        // is removed, and all receiver/search/return/snapshot checks still apply.
        return true;
    }
}
