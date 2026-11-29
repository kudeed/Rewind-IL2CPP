using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Metadata;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    /// <summary>
    /// Project a named, closed CLR type's metadata-ready state at an exact IL2CPP InitFromCodegen guard.
    /// ClassInitSlow builds class metadata; it is not Runtime::ClassInit and never executes the user's .cctor.
    /// A managed type used by the emitted code has passed the CLR loader's metadata setup, so this particular
    /// initialized_and_no_error control use takes its ready edge. This is a runtime-state translation, not
    /// load forwarding: the values read before and after the native helper are never equated or substituted.
    /// </summary>
    private bool ClassMetadataReadyPath(Block guard, Block slow, Block ready, Node klass)
    {
        if (guard.Scope != ready.Scope || MetadataClassType(klass, 0, []) is not { } type ||
            !LoadedMetadataType(type, 0)) return false;
        bool initialized = false, reloaded = false;
        var seen = new HashSet<Block>();
        Block? last = null;
        for (Block block = slow; !ReferenceEquals(block, ready); block = block.Succs[0])
        {
            // An EH gate or a second entry is not ordinary metadata setup. Keep its existing path proof.
            if (seen.Count == 8 || !seen.Add(block) || block.Scope != guard.Scope || block.Preds.Count != 1 ||
                block.Terminator is not { Op: Op.Jump } || block.Succs.Count != 1) return false;
            last = block;
            foreach (Node node in block.Nodes)
            {
                if (node.Dead || node.IsTerminator || !node.IsEffect) continue;
                if (node.Op == Op.Load && node.In.Length == 1)
                {
                    if (InvariantInteger(node, out _) ||
                        MetadataPointerSlot(node, out ulong slot) && IsMetadataSlot(slot) ||
                        InitializedPrivateStackRead(node, guard)) continue;
                    // Native register allocation may reload ordinary state after the slow helper. Do not
                    // move these loads, match them to earlier values, or use them on the CLR-ready edge.
                    if (!initialized || node.Type.Bytes() is not (1 or 2 or 4 or 8)) return false;
                    reloaded = true;
                    continue;
                }
                if (initialized || !ExactMetadataInitializer(node) || IntArg(node, 0) is not { } argument ||
                    !ReferenceEquals(Resolve(argument), Resolve(klass))) return false;
                initialized = true;
            }
        }
        // The fast edge keeps its own phi inputs. No slow value is re-labelled as the fast value, including
        // when an ordinary reload really could have observed another value after native initialization.
        return initialized && reloaded && last != null && ready.Preds.Count == 2 &&
            ready.Preds.Count(b => ReferenceEquals(b, guard)) == 1 && ready.Preds.Count(b => ReferenceEquals(b, last)) == 1 &&
            ready.Phis.All(phi => phi.Op == Op.Phi && phi.In.Length == 2 && phi.In.All(input => input.Type == phi.Type));
    }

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
             OrdinaryMetadataSlotRead(value) && MetadataSlotAddress(value.In[0], out slot));
    }

    /// <summary>Exact TypeInfo or MethodInfo::klass provenance; no ordinary object/pointer load is a class.</summary>
    private TypeSig? MetadataClassType(Node klass, int depth, HashSet<Node> open)
    {
        klass = Resolve(klass);
        if (klass.Type != VT.I64 || depth > 24 || !open.Add(klass)) return null;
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
            if (klass is not { Op: Op.Phi, Block: { } block } || klass.In.Length == 0 || klass.In.Length != block.Preds.Count) return null;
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
