using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This pass runs before ProcessBlock. It never evaluates ordinary data, creates statements,
    // substitutes SSA values, or removes the calls/branches that initialize runtime metadata.
    private readonly Dictionary<Node, Sem?> _metadataMergeMeanings = [];

    private Sem? MergedMetadata(Node phi)
    {
        int budget = 4096;
        return MetadataMeaning(phi, new HashSet<Node>(), ref budget, 0);
    }

    private Sem? MetadataMeaning(Node node, HashSet<Node> active, ref int budget, int depth)
    {
        VT pointer = _ptr == 8 ? VT.I64 : VT.I32;
        if (--budget < 0 || depth > 64 || node.Dead || !node.Type.IsInt() || node.Type.Bits() < 8) return null;
        if (_metadataMergeMeanings.TryGetValue(node, out Sem? cached)) return cached;
        bool width = node.Op is Op.ZExt or Op.SExt or Op.Trunc;
        if (width && !DepthWidthPreserved(node)) return null;
        if (node.Op == Op.Load && !(node.Type == pointer
            ? OrdinaryMetadataPointerLoad(node) : OrdinaryMetadataDepthLoad(node))) return null;
        // A depth conversion must be proved from its original byte read, even if normal translation
        // already gave it a non-numeric meaning. In particular sign-extending bit 7 is not identity.
        if (!width && _sem.TryGetValue(node, out Sem? bound) && MetadataIdentity(bound) &&
            (bound is SDepth ? node.Op == Op.Load && node.Type == VT.I8 : node.Type == pointer)) return bound;
        if (!active.Add(node)) return null;
        Sem? result = null;
        try
        {
            if (node.Op == Op.Phi)
                result = MetadataPhiMeaning(node, active, ref budget, depth);
            else if (width && MetadataMeaning(node.In[0], active, ref budget, depth + 1) is SDepth depthValue)
                result = depthValue;
            else if (node is { Op: Op.Idiom, In.Length: 3, Imm: (long)IdiomKind.InterfaceEntry,
                         Aux: TypeSig { Definition.IsInterface: true } face } &&
                     node.Type == pointer && node.In[2].IsConst && node.In[2].UImm <= ushort.MaxValue)
                result = new SInterfaceEntry(node.In[0], face, (int)node.In[2].UImm);
            else if (node.Op == Op.SlotValue && node.Type == pointer && node.In.Length == 0)
            {
                Sem slot = SlotSem(node);
                if (MetadataIdentity(slot)) result = slot;
            }
            else if (node.Op == Op.Load && MetadataAddress(node.In[0], out Node? basis, out long offset) &&
                     MetadataMeaning(basis!, active, ref budget, depth + 1) is { } descriptor)
            {
                Sem? member = MetadataMember(descriptor, offset);
                if (member is SDepth ? node.Type == VT.I8 : node.Type == pointer) result = member;
            }
        }
        finally { active.Remove(node); }
        // A failure can depend on an enclosing recursive read. Cache only complete proofs.
        if (result != null) _metadataMergeMeanings[node] = result;
        return result;
    }

    private Sem? MetadataPhiMeaning(Node first, HashSet<Node> active, ref int budget, int depth)
    {
        var pending = new Stack<Node>();
        var phis = new HashSet<Node>();
        var reverse = new Dictionary<Node, List<Node>>();
        var grounded = new HashSet<Node>();
        Sem? same = null;
        pending.Push(first);
        while (pending.TryPop(out Node? phi))
        {
            if (!phis.Add(phi)) continue;
            if (--budget < 0 || phi.Dead || phi.Type != first.Type || phi.Block == null ||
                phi.In.Length == 0 || phi.In.Length != phi.Block.Preds.Count ||
                !phi.Block.Phis.Contains(phi) || (_cfg != null && !_cfg.IsReachable(phi.Block)))
                return null;
            foreach (Node input in phi.In)
            {
                if (input.Op == Op.Phi)
                {
                    pending.Push(input);
                    if (!reverse.TryGetValue(input, out List<Node>? users)) reverse[input] = users = [];
                    users.Add(phi);
                    continue;
                }
                Sem? meaning = MetadataMeaning(input, active, ref budget, depth + 1);
                if (meaning == null || (same != null && !SameMetadata(same, meaning))) return null;
                same ??= meaning;
                grounded.Add(phi);
            }
        }
        if (same == null) return null;
        // A cycle is meaningful only when each phi can reach a proved non-phi input.
        // An unrelated grounded input must not lend an identity to an ungrounded cycle.
        var ready = new Queue<Node>(grounded);
        while (ready.TryDequeue(out Node? phi))
            if (reverse.TryGetValue(phi, out List<Node>? users))
                foreach (Node user in users)
                    if (grounded.Add(user)) ready.Enqueue(user);
        if (grounded.Count != phis.Count) return null;
        foreach (Node phi in phis) _metadataMergeMeanings[phi] = same;
        return same;
    }

    private bool OrdinaryMetadataPointerLoad(Node node)
    {
        NativeImage image = _m.Image;
        if (node.In.Length != 1 || image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 ||
            _ptr != 8 || node.Type != VT.I64 || node.Addr < _fn.Address || node.Addr >= _fn.End ||
            _fn.End - node.Addr < 4 || (node.Addr & 3) != 0 || !image.TrySpan(node.Addr, 4, out _))
            return false;
        // Ordinary LDR X or either full-width result of an offset-mode LDP X. Both pair results
        // remain independent IR reads; only the one proved to name metadata receives this meaning.
        // Exclude non-temporal, writeback and acquire/atomic forms: IR Load alone does not say which.
        uint opcode = image.U32(node.Addr) & 0xFFC00000u;
        return opcode is 0xF9400000u or 0xA9400000u;
    }

    private bool MetadataAddress(Node address, out Node? basis, out long offset)
    {
        basis = null; offset = 0;
        VT pointer = _ptr == 8 ? VT.I64 : VT.I32;
        var pending = new Stack<Node>();
        pending.Push(address);
        int budget = 64;
        while (pending.TryPop(out Node? part))
        {
            if (--budget < 0 || part.Type != pointer || part.Dead) return false;
            if (part.IsConst)
            {
                try { offset = checked(offset + IrBuilder.SImm(part)); }
                catch (OverflowException) { return false; }
            }
            else if (part.Op == Op.Add && part.In.Length == 2)
            {
                pending.Push(part.In[0]); pending.Push(part.In[1]);
            }
            else if (basis == null) basis = part;
            else return false;
        }
        return basis != null && offset >= 0;
    }

    private Sem? MetadataMember(Sem descriptor, long offset)
    {
        switch (descriptor)
        {
            case SInterfaceEntry entry when offset == 0 || offset == _ptr:
                return new SVTable(entry.Object, entry.Slot, offset != 0) { Interface = entry.Interface };
            case SKlass klass when offset == _p.Klass.TypeHierarchyDepth:
                return new SDepth(klass.Type, null);
            case SObjKlass klass when offset == _p.Klass.TypeHierarchyDepth:
                return new SDepth(null, klass.Object);
            case SObjKlass klass when offset == _p.Klass.TypeHierarchy:
                return new SHierarchy(klass.Object);
            case SKlass { Type: GenericInstSig { Definition: { } type } instance }
                when offset == _p.Klass.RgctxData && instance.Arguments.Length == type.GenericParameters.Length &&
                     !Open(instance):
                return new SRgctx(_m.RgctxOf(type.Assembly.ImageName, type.Token), instance.Arguments, []);
            case SMethod method:
            {
                bool twoPointers = _m.Version >= Rewind.Metadata.MetaVersion.V29_0;
                int klassAt = (twoPointers ? 4 : 3) * _ptr;
                TypeSig[] classes = method.Inst?.ClassArguments ?? [];
                if (offset == 0 || (twoPointers && offset == _ptr))
                    return new SMethodCode(method.Method, method.Inst);
                if (offset == klassAt && classes.Length == method.Method.DeclaringType.GenericParameters.Length)
                    return new SKlass(classes.Length == 0 ? method.Method.DeclaringType.Sig
                        : _m.Sigs.GenericInst(method.Method.DeclaringType, classes));
                if (offset == klassAt + 3 * _ptr && method.Inst is { MethodArguments.Length: > 0 } inst)
                    return new SRgctx(_m.RgctxOf(method.Method.DeclaringType.Assembly.ImageName,
                        method.Method.Token), inst.ClassArguments, inst.MethodArguments);
                break;
            }
            case SRgctx context when offset % _ptr == 0 && offset / _ptr < context.Items.Count:
            {
                Sem entry = RgctxValue(context, (int)(offset / _ptr));
                return MetadataIdentity(entry) ? entry : null;
            }
        }
        return null;
    }

    private static bool MetadataIdentity(Sem meaning) => meaning is
        SKlass or SMethod or SMethodCode or SRgctx or SType or SFieldInfo or SConstrained or
        SObjKlass or SDepth or SHierarchy or SHierarchyEntry or SInterfaceEntry or SVTable;

    private static bool SameMetadata(Sem left, Sem right)
    {
        static bool Arguments(TypeSig[] a, TypeSig[] b) => a.Length == b.Length &&
            a.Zip(b).All(pair => ReferenceEquals(pair.First, pair.Second));
        static bool Inst(MethodInst? a, MethodInst? b) =>
            Arguments(a?.ClassArguments ?? [], b?.ClassArguments ?? []) &&
            Arguments(a?.MethodArguments ?? [], b?.MethodArguments ?? []);
        return (left, right) switch
        {
            (SInterfaceEntry a, SInterfaceEntry b) => ReferenceEquals(a.Object, b.Object) &&
                ReferenceEquals(a.Interface, b.Interface) && a.Slot == b.Slot,
            (SVTable a, SVTable b) => ReferenceEquals(a.Object, b.Object) &&
                ReferenceEquals(a.Interface, b.Interface) && a.Slot == b.Slot && a.MethodInfo == b.MethodInfo,
            (SKlass a, SKlass b) => ReferenceEquals(a.Type, b.Type),
            (SObjKlass a, SObjKlass b) => ReferenceEquals(a.Object, b.Object),
            (SHierarchy a, SHierarchy b) => ReferenceEquals(a.Object, b.Object),
            (SHierarchyEntry a, SHierarchyEntry b) => ReferenceEquals(a.Object, b.Object) && ReferenceEquals(a.Type, b.Type),
            (SDepth a, SDepth b) => ReferenceEquals(a.Type, b.Type) && ReferenceEquals(a.Object, b.Object) &&
                (a.Type != null && a.Object == null || a.Type == null && a.Object != null),
            (SType a, SType b) => ReferenceEquals(a.Type, b.Type),
            (SMethod a, SMethod b) => ReferenceEquals(a.Method, b.Method) && Inst(a.Inst, b.Inst),
            (SMethodCode a, SMethodCode b) => ReferenceEquals(a.Method, b.Method) && Inst(a.Inst, b.Inst),
            (SRgctx a, SRgctx b) => ReferenceEquals(a.Items, b.Items) &&
                Arguments(a.ClassArguments, b.ClassArguments) && Arguments(a.MethodArguments, b.MethodArguments),
            (SFieldInfo a, SFieldInfo b) => ReferenceEquals(a.Field, b.Field) &&
                ReferenceEquals(a.DeclaringType, b.DeclaringType),
            (SConstrained a, SConstrained b) => ReferenceEquals(a.On, b.On) &&
                (a.Target == null && b.Target == null || a.Target != null && b.Target != null && SameMetadata(a.Target, b.Target)),
            _ => false,
        };
    }
}
