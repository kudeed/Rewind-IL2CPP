using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A registered allocation is the managed heap object returned by the
    // already-proven allocation helper. Its class/vtable descriptors cannot
    // point into this invocation's private frame. Unknown pointer values,
    // unregistered allocations and descriptors over an unproved receiver
    // retain the original rejection path. Inspect existing facts only: do
    // not Eval here and manufacture a new proof while checking an escape.
    private bool FragmentKnownNonFrameRoot(Sem semantic)
    {
        var seen = new HashSet<Sem>();
        bool ObjectRoot(Node node) => _sem.TryGetValue(node, out Sem? known) && Root(known);
        bool Root(Sem value)
        {
            if (!seen.Add(value)) return false;
            return value switch
            {
                SVal typed => IsReference(typed.Type),
                SNewObject fresh => IsReference(fresh.Type) && _freshObjects.Contains(fresh),
                SObjKlass klass => ObjectRoot(klass.Object),
                SVTable entry => ObjectRoot(entry.Object),
                _ => false
            };
        }
        return Root(semantic);
    }
}
