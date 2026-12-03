using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Burst's IL postprocessor emits a Cdecl calli with Invoke's exact signature,
    // beside a managed fallback. Recover that calli; the pointer acquisition,
    // IsEnabled/null guards and fallback all remain in their original blocks.
    private bool EmitBurstDirectCall(Node call, bool tail)
    {
        if (_m.Image.Format != ImageFormat.Elf || _m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            call.Aux is not CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } info ||
            info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            call.In.Length == 0 || BurstDirectContract() is not { } contract ||
            !BurstPointerOrigin(call.In[0], call, contract.Discard, contract.Getter)) return false;
        MethodAbi abi = _p.Abi.For(_method, [], []);
        if (!abi.Known || abi.This != null || abi.ReturnBuffer != null || abi.UsesFullySharedReturnBuffer ||
            abi.UsesFullySharedRuntime ||
            abi.Return is not (ReturnKind.Void or ReturnKind.Integer or ReturnKind.Float or ReturnKind.Double))
            return false;
        var parameters = _method.Parameters.Select(p => p.Type).ToArray();
        var arguments = new HExpr[parameters.Length];
        foreach (AbiParam parameter in abi.Params)
        {
            if (parameter.Role == ParamRole.MethodInfo) continue; // unmanaged calli has no hidden record
            if (parameter.Role != ParamRole.Argument || parameter.ArgumentIndex < 0 ||
                parameter.ArgumentIndex >= arguments.Length || parameter.Type == null ||
                parameter.Pass is not (PassKind.Integer or PassKind.Float) || parameter.Count != 1)
                return false;
            HExpr argument;
            if (parameter.Pass == PassKind.Float)
                argument = FloatAt(call, parameter.Position, parameter.IsDouble);
            else
            {
                Node? input = IntAt(call, parameter.Position);
                if (input == null) return false;
                if (parameter.Type is ByRefSig byRef)
                {
                    if (Peek(input) is not SRef reference || reference.Type.Key != byRef.ElementType.Key ||
                        !ForwardedBurstArgument(new HAddressOf(reference.Location) { Type = parameter.Type },
                            parameter.ArgumentIndex, parameter.Type)) return false;
                    argument = new HAddressOf(HirCopy.Of(reference.Location)) { Type = parameter.Type };
                }
                else argument = ValueFor(input, parameter.Type);
            }
            // The generator forwards the original arguments. Names alone must never
            // give an arbitrary native indirect call the enclosing method's signature.
            if (!ForwardedBurstArgument(argument, parameter.ArgumentIndex, parameter.Type)) return false;
            arguments[parameter.ArgumentIndex] = argument;
        }
        if (arguments.Any(a => a == null)) return false;
        HExpr pointer = Value(call.In[0]);
        if (pointer.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I or Il2CppTypeEnum.U }) return false;
        var indirect = new HIndirectCall
        {
            ParameterTypes = parameters, Operands = [.. arguments, pointer], Type = abi.ReturnType,
        };
        FinishCall(call, indirect, abi.Return, abi.ReturnType, tail);
        return true;
    }

    private (MethodDef Discard, MethodDef? Getter)? BurstDirectContract()
    {
        TypeDef wrapper = _method.DeclaringType;
        const string suffix = "$BurstDirectCall";
        if (_method.Name != "Invoke" || !_method.IsStatic || _method.IsVirtual ||
            _method.GenericParameters.Length != 0 || wrapper.GenericParameters.Length != 0 ||
            !wrapper.IsSealed || !wrapper.IsAbstract || wrapper.DeclaringType is not { } owner ||
            !wrapper.Name.EndsWith(suffix, StringComparison.Ordinal) ||
            _method.Parameters.Length > 64 || !BurstScalar(_method.ReturnType, allowVoid: true) ||
            _method.Parameters.Any(p => !BurstParameter(p.Type))) return null;
        string generated = wrapper.Name[..^suffix.Length];
        int separator = generated.LastIndexOf('_');
        if (separator <= 0 || generated.Length - separator != 9 ||
            !generated[(separator + 1)..].All(char.IsAsciiHexDigit)) return null;
        string name = generated[..separator];
        bool Signature(MethodDef method) => method.IsStatic && !method.IsVirtual && !method.IsAbstract &&
            (method.Flags & MethodDef.PInvokeImpl) == 0 &&
            method.GenericParameters.Length == 0 && method.ReturnType.Key == _method.ReturnType.Key &&
            method.Parameters.Length == _method.Parameters.Length &&
            method.Parameters.Zip(_method.Parameters).All(p => p.First.Type.Key == p.Second.Type.Key);
        if (owner.Methods.Count(m => m.Name == name && Signature(m)) != 1 ||
            owner.Methods.Count(m => m.Name == name + "$BurstManaged" && Signature(m)) != 1 ||
            wrapper.Fields.Count(f => f.Name == "Pointer" && f.IsStatic && !f.IsLiteral && !f.IsThreadStatic &&
                f.Type is PrimitiveSig { Element: Il2CppTypeEnum.I }) != 1) return null;
        MethodDef[] discards = wrapper.Methods.Where(m => m.Name == "GetFunctionPointerDiscard" &&
            m.IsStatic && m.GenericParameters.Length == 0 && m.ReturnType.IsVoid &&
            m.Parameters is [{ Type: ByRefSig { ElementType: PrimitiveSig { Element: Il2CppTypeEnum.I } } }]).ToArray();
        MethodDef[] getters = wrapper.Methods.Where(m => m.Name == "GetFunctionPointer" &&
            m.IsStatic && m.GenericParameters.Length == 0 && m.Parameters.Length == 0 &&
            m.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.I }).ToArray();
        return discards.Length == 1 && getters.Length <= 1 ? (discards[0], getters.SingleOrDefault()) : null;
    }

    private bool BurstParameter(TypeSig type) =>
        type is ByRefSig byRef ? !byRef.ElementType.ContainsGenericParameter && !Open(byRef.ElementType) && Nameable(byRef.ElementType) &&
            !byRef.ElementType.IsVoid && byRef.ElementType is not ByRefSig
        : BurstScalar(type, allowVoid: false);

    private bool BurstScalar(TypeSig type, bool allowVoid)
    {
        if (type.ContainsGenericParameter || Open(type) || !Nameable(type)) return false;
        if (type is PointerSig) return true;
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig primitive && (primitive.Element is
            Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 || allowVoid && primitive.Element == Il2CppTypeEnum.Void);
    }

    private bool ForwardedBurstArgument(HExpr expression, int index, TypeSig type)
    {
        if (expression is HAddressOf { Target: HDeref dereference } && type is ByRefSig byRef &&
            dereference.Type?.Key == byRef.ElementType.Key) expression = dereference.Pointer;
        int bits = type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean } ? 1 : BitsOf(type);
        for (int depth = 0; depth < 8; depth++)
        {
            if (expression is HArg argument) return argument.Index == index && argument.Type?.Key == type.Key;
            if (expression is HConv conversion &&
                conversion.Kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or
                    HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U &&
                bits > 0 && BitsOf(conversion.Type) >= bits && BitsOf(conversion.Operand.Type) >= bits &&
                !IsFloat(conversion.Type) && !IsFloat(conversion.Operand.Type))
            { expression = conversion.Operand; continue; }
            return false;
        }
        return false;
    }

    private bool BurstPointerOrigin(Node pointer, Node call, MethodDef discard, MethodDef? getter)
    {
        if (_fn.TryRegions.Count != 0) return false;
        if (pointer is { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } &&
            getter != null && ChosenCalls.TryGetValue(pointer.In[0], out var returned) &&
            ReferenceEquals(returned.Method, getter) && returned.Shift == 0 &&
            pointer.In[0].Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } source &&
            getter.Address != 0 && source.Target == getter.Address)
            return true;
        if (pointer.Op != Op.Load || !OrdinaryMetadataPointerLoad(pointer) ||
            !InvokerFrame(pointer.In[0], out int cell) || call.Block is not { } block ||
            !_cfg.IsReachable(block)) return false;
        int before = block.Nodes.IndexOf(call);
        if (before < 0 && ReferenceEquals(block.Terminator, call)) before = block.Nodes.Count;
        if (before < 0) return false;
        var seen = new HashSet<Block>();
        bool loaded = false;
        int budget = 256;
        while (seen.Add(block) && seen.Count <= 16)
        {
            for (int i = before - 1; i >= 0; i--)
            {
                Node node = block.Nodes[i];
                if (--budget < 0) return false;
                if (ReferenceEquals(node, pointer)) loaded = true;
                if (node.Op == Op.Call)
                    return loaded && node.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } producer &&
                        discard.Address != 0 && producer.Target == discard.Address &&
                        ChosenCalls.TryGetValue(node, out var chosen) && chosen.Shift == 0 &&
                        ReferenceEquals(chosen.Method, discard) && IntAt(node, 0) is { } address &&
                        InvokerFrame(address, out int pointerSlot) && pointerSlot == cell;
                if (node.Op == Op.Store && (!InvokerFrame(node.In[0], out int written) ||
                    (long)written < (long)cell + _ptr && (long)cell < (long)written + node.In[1].Type.Bytes()))
                    return false;
                if (node.Op is Op.TailCall or Op.Unreachable) return false;
            }
            if (block.Preds.Count != 1) return false;
            block = block.Preds[0];
            if (!_cfg.IsReachable(block)) return false;
            before = block.Nodes.Count;
        }
        return false;
    }


}
