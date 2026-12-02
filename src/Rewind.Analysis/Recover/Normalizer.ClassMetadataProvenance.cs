using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Metadata;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool ExactMetadataInitializer(Node node) =>
        node.Op == Op.Call && node.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } call &&
        program.Helpers.At(call.Target) is
        {
            Kind: HelperKind.ClassInitSlow, IntArgs: 1, FloatArgs: 0, IsDouble: false,
            NoReturn: false, BufferFirst: false, ReturnsValue: true,
        };

    private bool MetadataPointerSlot(Node value, out ulong slot)
    {
        value = Resolve(value);
        slot = 0;
        if (value is { Op: Op.SlotValue, Type: VT.I64 }) { slot = value.UImm; return true; }
        return value is { Op: Op.Load, Type: VT.I64, In.Length: 1 } &&
            (InvariantInteger(value.In[0], out slot) ||
             OrdinaryMetadataSlotRead(value) && ProvenMetadataSlotAddress(value.In[0], out slot));
    }

    /// <summary>Exact TypeInfo or MethodInfo::klass provenance; no ordinary object/pointer load is a class.</summary>
    private TypeSig? MetadataClassType(Node klass, int depth, HashSet<Node> open)
    {
        klass = Resolve(klass);
        if (klass.Dead || klass.Type != VT.I64 || depth > 24 || !open.Add(klass)) return null;
        try
        {
            if (MetadataPointerSlot(klass, out ulong slot))
            {
                if (program.Defaults.Slots.TryGetValue(slot, out TypeDef? known)) return known.Sig;
                if (program.Model.ResolveUsageSlot(slot) is { Kind: UsageKind.TypeInfo, Type: { } named }) return named;
            }
            if (RgctxClassType(klass, depth + 1, open) is { } contextClass) return contextClass;
            int classAt = (program.Model.Version >= MetaVersion.V29_0 ? 4 : 3) * program.Model.Image.PointerSize;
            if (klass is { Op: Op.Load, In.Length: 1 } && Resolve(klass.In[0]) is { Op: Op.Add, In.Length: 2 } address &&
                InvariantInteger(address.In[1], out ulong offset) && offset == (ulong)classAt &&
                MethodMetadataOf(address.In[0], 0, []) is { } metadata)
            {
                TypeSig[] arguments = metadata.ClassArguments;
                return arguments.Length == 0 ? metadata.Method.DeclaringType.Sig :
                    program.Model.Sigs.GenericInst(metadata.Method.DeclaringType, arguments);
            }
            if (klass is { Op: Op.Proj, In.Length: 1, Imm: CallResult.IntReturn } && ExactMetadataInitializer(klass.In[0]) &&
                IntArg(klass.In[0], 0) is { } original)
                return MetadataClassType(original, depth + 1, open);
            if (klass is not { Op: Op.Phi, Block: { } block } || klass.In.Length == 0 || klass.In.Length != block.Preds.Count || !ValidMetadataPhi(klass)) return null;
            TypeSig? common = null;
            foreach (Node input in klass.In)
            {
                if (ReferenceEquals(Resolve(input), klass)) continue;
                if (MetadataClassType(input, depth + 1, open) is not { } incoming || common != null && common.Key != incoming.Key) return null;
                common = incoming;
            }
            return common; // A direct self-cycle still needs a real, named incoming class.
        }
        finally { open.Remove(klass); }
    }

    private bool LoadedMetadataType(TypeSig type, int depth)
    {
        if (depth > 24 || CallingConvention.IsFullySharedPlaceholder(type)) return false;
        return type switch
        {
            PrimitiveSig => true,
            // The executing generic body already has these parameters reified by its CLR caller.
            GenericParamSig parameter => MetadataOwnParameter(parameter.Parameter),
            TypeDefSig named => named.Definition is { GenericParameters.Length: 0 },
            GenericInstSig instance => instance.Definition is { } definition &&
                definition.GenericParameters.Length == instance.Arguments.Length &&
                (definition.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout &&
                instance.Arguments.All(argument => LoadedMetadataType(argument, depth + 1)),
            SzArraySig array => LoadedMetadataType(array.ElementType, depth + 1),
            ArraySig array => LoadedMetadataType(array.ElementType, depth + 1),
            _ => false,
        };
    }
}
