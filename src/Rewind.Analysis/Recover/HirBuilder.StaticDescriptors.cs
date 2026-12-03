using Rewind.Analysis.Ir;
using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private SStatics? MergedStaticDescriptor(Node phi) => UniformPhiDescriptor.Resolve<SStatics>(phi, StaticLeaf,
        (one, two) => one.Type.Key == two.Type.Key);

    private SStatics? StaticLeaf(Node input)
    {
        if (_sem.TryGetValue(input, out Sem? known) && known is SStatics statics) return statics;
        if (input is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } ||
            input.In[0] is not { Op: Op.Add, In.Length: 2 } address ||
            !address.In[1].IsConstValue(_p.Klass.StaticFields)) return null;
        SKlass? klass = UniformPhiDescriptor.Resolve<SKlass>(address.In[0],
            leaf => MetadataInput(leaf, new HashSet<Node>()) as SKlass,
            (one, two) => one.Type.Key == two.Type.Key);
        return klass == null ? null : new SStatics(klass.Type);
    }

    // SStatics is a descriptor, never an ordinary pointer value. At offset zero
    // it can denote the first static field only after exact layout resolution.
    private Sem? SelectedStaticAddress(Node select)
    {
        if (NoStaticRefs || select.Op != Op.Select || select.In.Length != 3 ||
            !(Peek(select.In[1]) is SStatics || Peek(select.In[2]) is SStatics)) return null;
        if (ResolvePlace(select.In[1], -1) is not PLocation first ||
            ResolvePlace(select.In[2], -1) is not PLocation second ||
            first.Type.Key != second.Type.Key || Open(first.Type) ||
            !IsStaticFieldPath(first.Location) || !IsStaticFieldPath(second.Location) ||
            _p.Layouts.SizeOf(first.Type) is not { Known: true, Size: > 0 }) return null;
        TypeSig reference = _m.Sigs.ByRef(first.Type);
        var choice = new HSelect(Condition(select.In[0]),
            new HAddressOf(first.Location) { Type = reference },
            new HAddressOf(second.Location) { Type = reference }) { Type = reference };
        return new SVal(choice);
    }
}
