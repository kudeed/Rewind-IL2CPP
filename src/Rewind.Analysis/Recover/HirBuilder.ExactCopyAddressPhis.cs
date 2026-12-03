using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A partial native snapshot can merge with the corresponding original
    // value address. The merge holds a managed byte reference, not a long-sized
    // object or a naked pointer across intervening calls. Its only consumers
    // must remain the original complete, constant-sized byte copies.
    private sealed record ExactCopyAddressPhi(int Frame, int Size, HExpr?[] References);
    private readonly Dictionary<Node, ExactCopyAddressPhi> _exactCopyAddressPhis = [];

    private void PlanExactCopyAddressPhis()
    {
        if (NoStackBuffers || _ptr != 8 || _fn.Blocks.Any(block => block.Scope != -1)) return;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes))
            .Where(node => !node.Dead).ToArray();
        var cfg = _cfg ?? new Cfg(_fn);
        bool Reaches(Block start, Block target)
        {
            var seen = new HashSet<Block>();
            var pending = new Stack<Block>(); pending.Push(start);
            while (pending.TryPop(out Block? at))
            {
                if (ReferenceEquals(at, target)) return true;
                if (!seen.Add(at)) continue;
                if (seen.Count > 4096) return true;
                foreach (Block next in at.Succs) pending.Push(next);
            }
            return false;
        }
        foreach (Node phi in _fn.Blocks.SelectMany(block => block.Phis))
        {
            if (phi.Dead || phi.Type != VT.I64 || phi.Block is not { } join ||
                phi.In.Length is < 2 or > 8 || phi.In.Length != join.Preds.Count ||
                !cfg.IsReachable(join) || join.Preds.Any(pred => Reaches(join, pred))) continue;
            Node[] users = nodes.Where(node => node.In.Any(input => ReferenceEquals(input, phi))).ToArray();
            if (users.Length == 0) continue;
            int size = 0; bool safe = true;
            foreach (Node user in users)
            {
                if (BlockCopies.Of(user, _p.Helpers, tail: true) is not { IsCopy: true, Bytes: >= 8 and <= 65536 } copy ||
                    !ReferenceEquals(copy.Operand, phi) ||
                    user.In.Count(input => ReferenceEquals(input, phi)) != 1 ||
                    !LeadingTransportResultUnused(user) || size != 0 && copy.Bytes != size)
                { safe = false; break; }
                size = copy.Bytes;
            }
            if (!safe) continue;
            var references = new HExpr?[phi.In.Length];
            int? frame = null; int frameWays = 0, managedWays = 0;
            for (int edge = 0; edge < phi.In.Length; edge++)
            {
                Node incoming = phi.In[edge];
                if (incoming.Block is { } producer && !cfg.Dominates(producer, join.Preds[edge]))
                { safe = false; break; }
                if (IsFrameAddress(incoming, out int at))
                {
                    if (at >= 0 || (long)at + size > 0 || frame.HasValue && frame.Value != at)
                    { safe = false; break; }
                    frame = at; frameWays++;
                }
                else if (ExactBoundValueByteReference(incoming, size) is { } reference)
                { references[edge] = reference; managedWays++; }
                else { safe = false; break; }
            }
            if (safe && frame.HasValue && frameWays != 0 && managedWays != 0)
                _exactCopyAddressPhis.Add(phi, new ExactCopyAddressPhi(frame.Value, size, references));
        }
    }

    // This is used only by the existing complete scratch-use scan. The frame
    // address has no other escape through this phi: every actual phi consumer
    // was independently certified as a complete original byte-copy source.
    private bool ExactCopyScratchPhiUse(Node node, int input, int start, int size) =>
        _exactCopyAddressPhis.TryGetValue(node, out ExactCopyAddressPhi? plan) &&
        plan.Frame == start && plan.Size == size && input < plan.References.Length &&
        plan.References[input] == null && IsFrameAddress(node.In[input], out int at) && at == start;

    private void SettleExactCopyAddressPhis()
    {
        foreach (var pair in _exactCopyAddressPhis.ToArray())
            if (!_stackBuffers.TryGetValue(pair.Value.Frame, out var buffer) ||
                buffer.Size != pair.Value.Size)
                _exactCopyAddressPhis.Remove(pair.Key);
    }

    // Only an original bound byref VALUE parameter and constant address
    // arithmetic enter here. No future Load/Eval, property, object-field chain
    // or native pointer is used to manufacture a managed reference.
    private HExpr? ExactBoundValueByteReference(Node address, int size)
    {
        Node root = address; long displacement = 0;
        for (int depth = 0; depth < 32 && root.Op is Op.Add or Op.Sub; depth++)
        {
            if (root.Type != VT.I64 || root.In.Length != 2 || !root.In[1].IsConst) return null;
            long delta = IrBuilder.SImm(root.In[1]);
            if (delta is < -1048576 or > 1048576) return null;
            displacement += root.Op == Op.Add ? delta : -delta;
            if (displacement is < 0 or > 1048576) return null;
            root = root.In[0];
        }
        if (root.Op != Op.Param || !_sem.TryGetValue(root, out Sem? known) || known is not SRef bound ||
            !bound.Type.IsValueType || Open(bound.Type)) return null;
        HExpr location = bound.Location; TypeSig type = bound.Type;
        int offset = checked((int)displacement);
        for (int depth = 0; depth < 16; depth++)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || offset < 0 || (long)offset + size > extent.Size) return null;
            if (ExactValueByteLayout(type, []))
            {
                HExpr reference = new HAddressOf(location) { Type = _m.Sigs.ByRef(type) };
                if (offset != 0)
                    reference = new HBinary(HBinaryOp.Add, reference,
                        new HConv(HConvKind.I, new HConst((long)offset, _long)) { Type = _nint })
                        { Type = _m.Sigs.ByRef(_byte) };
                // Address(HDeref) preserves the original managed pointer; this
                // is a byte reference view, not a byte read or an object copy.
                return new HAddressOf(new HDeref(reference) { Type = _byte })
                    { Type = _m.Sigs.ByRef(_byte) };
            }
            if (!IsStructType(type)) return null;
            FieldSlot[] matches = _p.Layouts.Of(type).Fields.Where(field => field.Offset <= offset &&
                (long)field.Offset + field.Size >= (long)offset + size).ToArray();
            if (matches.Length != 1) return null;
            FieldSlot field = matches[0];
            if (field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                (field.Field.Attrs & FieldDef.AccessMask) != 6 &&
                    !ReferenceEquals(field.Field.DeclaringType, _method.DeclaringType)) return null;
            location = new HField { Object = location, DeclaringType = type, Field = field.Field, Type = field.Type };
            type = field.Type; offset -= field.Offset;
        }
        return null;
    }

    private bool TryDeclareExactCopyAddressPhi(Node phi)
    {
        if (!_exactCopyAddressPhis.ContainsKey(phi)) return false;
        TypeSig reference = _m.Sigs.ByRef(_byte);
        HVar variable = _h.NewLocal(reference, "m");
        _phiVar[phi] = variable; _phiOfVar[variable] = phi;
        _sem[phi] = new SVal(new HLocal(variable) { Type = reference });
        PhiTypes[phi] = reference;
        return true;
    }

    private bool TryExactCopyAddressPhiCopy(Node phi, int edge, HVar variable, List<HAssign> copies)
    {
        if (!_exactCopyAddressPhis.TryGetValue(phi, out ExactCopyAddressPhi? plan)) return false;
        HExpr? reference = plan.References[edge];
        if (reference == null)
        {
            HExpr buffer = BufferAddress(plan.Frame) ??
                throw new InvalidOperationException("Proven partial-copy frame lost its exact byte buffer");
            reference = new HAddressOf(new HDeref(buffer) { Type = _byte }) { Type = variable.Type };
        }
        copies.Add(new HAssign(new HLocal(variable) { Type = variable.Type }, reference));
        return true;
    }
}
