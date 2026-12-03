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
        if (MetadataClassType(klass, 0, []) is not { } type || !LoadedMetadataType(type, 0) ||
            !ClassMetadataReadyJoin(guard, slow, ready, out Block join, out Block fastPredecessor)) return false;
        if (slow.Terminator is { Op: Op.Branch })
            return ClassMetadataReloadNullPath(guard, slow, join, fastPredecessor, klass);
        bool initialized = false, reloaded = false;
        var seen = new HashSet<Block>();
        Block? last = null;
        for (Block block = slow; !ReferenceEquals(block, join); block = block.Succs[0])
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
        return initialized && reloaded && last != null &&
            ClassMetadataReadyMerge(join, fastPredecessor, last);
    }





    /// <summary>Exact TypeInfo or MethodInfo::klass provenance; no ordinary object/pointer load is a class.</summary>



}
