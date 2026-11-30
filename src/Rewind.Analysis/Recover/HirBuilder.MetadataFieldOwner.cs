using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

[assembly: InternalsVisibleTo("MetadataFieldOwnerProofSmoke")]

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Resolve immutable metadata for a field-table proof without evaluating a runtime
    /// pointer as managed data. A previous failed value lookup can have cached SJunk for
    /// a metadata load; its original SSA inputs still identify the MethodInfo, RGCTX
    /// range and slot. No field owner is inferred from receiver shape or a generic name.
    /// </summary>
    private TypeSig? MetadataFieldOwnerType(Node root)
    {
        var cache = new Dictionary<Node, Sem?>();
        var active = new HashSet<Node>();
        var origins = new Dictionary<SRgctx, (GenericParam[] Classes, GenericParam[] Methods)>();
        int visited = 0;

        Sem? Visit(Node node)
        {
            if (cache.TryGetValue(node, out Sem? cached)) return cached;
            if (node.Dead || node.Type != VT.I64 || ++visited > 192 ||
                active.Count >= 32 || !active.Add(node)) return null;
            Sem? result = null;
            // The cached meaning of a derived Load/Phi can already have lost a
            // foreign RGCTX parameter through positional substitution. Revisit
            // original SSA for derived metadata, including volatile-load guards.
            if (node.Op == Op.SlotValue)
            {
                Sem slot = SlotSem(node); // authoritative original usage, not _sem
                if (slot is SKlass or SMethod && MetadataPhiJoin.Known(slot)) result = slot;
            }
            else if (node.Op == Op.Param && MetadataFieldEntryDescriptor(node) is { } descriptor)
                result = descriptor;
            else if (node.Op == Op.Phi)
            {
                if (node.Block != null && node.In.Length != 0 &&
                    node.In.Length == node.Block.Preds.Count)
                {
                    foreach (Node input in node.In)
                    {
                        Sem? value = Visit(input);
                        if (!MetadataPhiJoin.Known(value) ||
                            result != null && !MetadataPhiJoin.Same(result, value!))
                        { result = null; break; }
                        result ??= value;
                    }
                }
            }
            else if (node is { Op: Op.Load, In.Length: 1, Aux: null } &&
                     MetadataConstantOffset(node.In[0], out Node address, out long offset) &&
                     offset >= 0 && offset % _ptr == 0)
            {
                switch (Visit(address))
                {
                    case SMethod method when MetadataFieldMethodContext(method,
                        out TypeSig[] classes, out TypeSig[] methods):
                    {
                        int klassAt = (_m.Version >= Rewind.Metadata.MetaVersion.V29_0 ? 4 : 3) * _ptr;
                        if (offset == klassAt)
                        {
                            TypeDef definition = method.Method.DeclaringType;
                            result = new SKlass(classes.Length == 0 ? definition.Sig :
                                _m.Sigs.GenericInst(definition, classes));
                        }
                        else if (offset == klassAt + 3 * _ptr && methods.Length != 0)
                        {
                            var context = new SRgctx(_m.RgctxOf(method.Method.DeclaringType.Assembly.ImageName,
                                method.Method.Token), classes, methods);
                            origins[context] = (method.Method.DeclaringType.GenericParameters, method.Method.GenericParameters);
                            result = context;
                        }
                        break;
                    }
                    case SKlass klass when offset == _p.Klass.RgctxData:
                    {
                        TypeSig own = MetadataSelfType(klass.Type);
                        if (own is GenericInstSig instance &&
                            instance.Arguments.Length == instance.Definition.GenericParameters.Length &&
                            MetadataFieldType(own))
                        {
                            var context = new SRgctx(_m.RgctxOf(instance.Definition.Assembly.ImageName,
                                instance.Definition.Token), instance.Arguments, []);
                            origins[context] = (instance.Definition.GenericParameters, []);
                            result = context;
                        }
                        break;
                    }
                    case SRgctx context when offset / _ptr < context.Items.Count:
                    {
                        // A field table belongs to a class, not to a Type descriptor,
                        // MethodInfo or constrained-call descriptor at the same index.
                        RgctxItem item = context.Items[(int)(offset / _ptr)];
                        if (item.Kind == RgctxKind.Class && item.Type != null &&
                            origins.TryGetValue(context, out var original) &&
                            MetadataFieldContextType(item.Type, original.Classes, original.Methods) &&
                            context.ClassArguments.All(a => MetadataFieldType(a)) &&
                            context.MethodArguments.All(a => MetadataFieldType(a)))
                        {
                            TypeSig owner = _m.Sigs.Substitute(item.Type,
                                context.ClassArguments, context.MethodArguments);
                            if (MetadataFieldType(owner)) result = new SKlass(owner);
                        }
                        break;
                    }
                }
            }
            active.Remove(node);
            if (!MetadataPhiJoin.Known(result)) result = null;
            cache[node] = result;
            return result;
        }

        if (_ptr != 8 || Visit(root) is not SKlass found) return null;
        TypeSig type = MetadataSelfType(found.Type);
        return MetadataFieldType(type) ? type : null;
    }

    private SMethod? MetadataFieldEntryDescriptor(Node node)
    {
        if (!_abi.Known || node.Op != Op.Param || node.Type != VT.I64 ||
            !_sem.TryGetValue(node, out Sem? meaning) || meaning is not SMethod descriptor ||
            !ReferenceEquals(descriptor.Method, _method)) return null;
        AbiParam[] hidden = _abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        if (hidden.Length != 1 || hidden[0] is not
            { Pass: PassKind.Integer, Count: 1, Size: 8 } parameter) return null;
        int register = _fn.Regs.IntRegisterOf(parameter.Position);
        if (register < 0 || register >= _fn.Regs.IntArgs.Length ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[register], out Node? original) ||
            !ReferenceEquals(original, node)) return null;
        return descriptor;
    }

    private static bool MetadataFieldContextType(TypeSig type, GenericParam[] classes,
        GenericParam[] methods, int depth = 0) => depth < 16 && (type switch
    {
        PrimitiveSig p => !p.IsVoid && p.Element != Il2CppTypeEnum.TypedByRef,
        TypeDefSig d => d.Definition.GenericParameters.Length == 0,
        GenericParamSig p => p.Parameter.Position >= 0 &&
            p.Parameter.Position < (p.Parameter.IsMethodParameter ? methods : classes).Length &&
            ReferenceEquals((p.Parameter.IsMethodParameter ? methods : classes)[p.Parameter.Position], p.Parameter),
        GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(a => MetadataFieldContextType(a, classes, methods, depth + 1)),
        SzArraySig a => MetadataFieldContextType(a.ElementType, classes, methods, depth + 1),
        ArraySig a => MetadataFieldContextType(a.ElementType, classes, methods, depth + 1),
        _ => false
    });

    /// <summary>
    /// The actual descriptor supplies a context. Only this definition may synthesize
    /// its own parameter identities when the ABI represented its class by TypeDefSig.
    /// Foreign, erased and partially supplied argument vectors are not equivalent.
    /// </summary>
    private bool MetadataFieldMethodContext(SMethod descriptor,
        out TypeSig[] classes, out TypeSig[] methods)
    {
        classes = descriptor.Inst?.ClassArguments ?? [];
        methods = descriptor.Inst?.MethodArguments ?? [];
        MethodDef method = descriptor.Method;
        if (descriptor.Inst != null && !ReferenceEquals(descriptor.Inst.Method, method)) return false;
        bool current = ReferenceEquals(method, _method);
        if (!Arguments(method.DeclaringType.GenericParameters, ref classes, false) ||
            !Arguments(method.GenericParameters, ref methods, true)) return false;
        return true;

        bool Arguments(GenericParam[] parameters, ref TypeSig[] supplied, bool isMethod)
        {
            if (supplied.Length == parameters.Length)
                return supplied.All(a => MetadataFieldType(a));
            if (supplied.Length != 0 || !current || parameters.Length == 0) return false;
            for (int i = 0; i < parameters.Length; i++)
            {
                GenericParam parameter = parameters[i];
                if (parameter.Position != i || parameter.IsMethodParameter != isMethod ||
                    OwnParameters?.Contains(parameter) != true ||
                    (isMethod ? !ReferenceEquals(parameter.OwnerMethod, method) :
                        !ReferenceEquals(parameter.OwnerType, method.DeclaringType))) return false;
            }
            supplied = parameters.Select(p => (TypeSig)_m.Sigs.GenericParam(p)).ToArray();
            return true;
        }
    }
}
