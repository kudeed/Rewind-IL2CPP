using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private TypeSig? KnownClassForInit(Node value)
    {
        value = Resolve(value);
        if (value.Op == Op.SlotValue)
        {
            if (program.Defaults.Slots.TryGetValue(value.UImm, out TypeDef? type)) return type.Sig;
            return program.Model.ResolveUsageSlot(value.UImm) is { Kind: UsageKind.TypeInfo, Type: { } direct } ? direct : null;
        }
        if (value is not { Op: Op.Load, Type: VT.I64, In: [{ Op: Op.Add, In.Length: 2 } address] }) return null;
        Node descriptor, offset;
        if (address.In[0].IsConst) (descriptor, offset) = (Resolve(address.In[1]), address.In[0]);
        else (descriptor, offset) = (Resolve(address.In[0]), address.In[1]);
        if (!offset.IsConstValue(32) || descriptor.Op != Op.SlotValue ||
            program.Model.ResolveUsageSlot(descriptor.UImm) is not { Kind: UsageKind.MethodDef or UsageKind.MethodRef, Method: { } method } usage) return null;
        TypeSig[] arguments = usage.MethodInst?.ClassArguments ?? [];
        return arguments.Length == 0 ? method.DeclaringType.Sig : program.Model.Sigs.GenericInst(method.DeclaringType, arguments);
    }

    // This is metadata setup, not the managed .cctor. The independently
    // identified original service and its exact SSA argument establish the
    // class identity even when it comes from an rgctx rather than a type slot.
    // Managed type resolution owns metadata validity; .cctor triggers and
    // explicit exceptional/other cold-path actions are outside this matcher.
    private void FoldKnownClassInitFlags()
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Version != Rewind.Metadata.MetaVersion.V39) return;
        var image = program.Model.Image;
        foreach (Block block in _fn.Blocks)
        {
            if (block.Terminator is not { Op: Op.Branch } branch ||
                !image.TrySpan(branch.Addr, 4, out _) ||
                !TryClassInitBranch(image.U32(branch.Addr), branch.Addr, out _) ||
                ClassInitDiamond(block, program.Klass.Bitflags, Resolve, OriginalSlowCall, n => IntArg(n, 0)) is not { } condition) continue;
            _replace[condition] = _b.Const(VT.I1, condition.Op == Op.CmpNe ? 1 : 0);
            _result.ReceiverNotes.Add($"original metadata-only class initialization diamond at 0x{branch.Addr:X}");
        }

        bool OriginalSlowCall(Node call)
        {
            if (HelperOf(call) != HelperKind.ClassInitSlow || !image.TrySpan(call.Addr, 4, out _)) return false;
            uint word = image.U32(call.Addr);
            if ((word & 0xfc000000u) != 0x94000000u) return false;
            long relative = ((long)(int)(word << 6) >> 6) * 4;
            return program.Helpers.KindAt(unchecked((ulong)((long)call.Addr + relative))) == HelperKind.ClassInitSlow;
        }
    }

    internal static Node? ClassInitDiamond(Block head, int bitflags, Func<Node, Node> resolve,
        Func<Node, bool> isOriginalSlowCall, Func<Node, Node?> argument)
    {
        if (head.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || head.Succs.Count != 2) return null;
        Node condition = resolve(branch.In[0]);
        if (condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2 ||
            !resolve(condition.In[1]).IsConstValue(0)) return null;
        Node and = resolve(condition.In[0]);
        if (and.Op != Op.And || and.In.Length != 2 || !resolve(and.In[1]).IsConstValue(1)) return null;
        Node bits = resolve(and.In[0]);
        if (bits.Op is Op.ZExt or Op.SExt && bits.In.Length == 1) bits = resolve(bits.In[0]);
        if (bits.Op != Op.Load || bits.Type is not (VT.I8 or VT.I16) || bits.In.Length != 1) return null;
        Node address = resolve(bits.In[0]);
        if (address.Op != Op.Add || address.In.Length != 2 || !resolve(address.In[1]).IsConstValue(bitflags)) return null;
        Node klass = resolve(address.In[0]);
        int hotIndex = condition.Op == Op.CmpNe ? 0 : 1;
        Block hot = head.Succs[hotIndex], cold = head.Succs[1 - hotIndex];
        if (head.Scope != cold.Scope || head.Scope != hot.Scope || cold.Preds.Count != 1 ||
            !ReferenceEquals(cold.Preds[0], head) || cold.Succs.Count != 1 || !ReferenceEquals(cold.Succs[0], hot) ||
            cold.Terminator is not { Op: Op.Jump } || cold.Phis.Any(p => !p.Dead)) return null;
        Node[] nodes = cold.Nodes.Where(n => !n.Dead).ToArray();
        Node[] calls = nodes.Where(n => n.Op is Op.Call or Op.TailCall).ToArray();
        if (calls.Length != 1 || calls[0].Op != Op.Call ||
            calls[0].Aux is not CallInfo { NoReturn: false } || !isOriginalSlowCall(calls[0]) ||
            argument(calls[0]) is not { } arg || !ReferenceEquals(resolve(arg), klass)) return null;
        Node call = calls[0];
        int hi = hot.Preds.IndexOf(head), ci = hot.Preds.IndexOf(cold);
        if (hi < 0 || ci < 0) return null;
        var matchedLoads = new HashSet<Node>();
        foreach (Node phi in hot.Phis.Where(p => !p.Dead))
            if (phi.In.Length != hot.Preds.Count || !Same(phi.In[hi], phi.In[ci], 0)) return null;
        // A cold load is accepted only when it repeats the same load already
        // supplying the bypass edge. No arbitrary load or user effect vanishes.
        if (nodes.Any(n => n.Op switch
        {
            Op.Call => !ReferenceEquals(n, call),
            Op.Proj => n.In.Length != 1 || !ReferenceEquals(n.In[0], call) || n.Imm != CallResult.IntReturn,
            Op.Load => !matchedLoads.Contains(n),
            Op.Add or Op.Const or Op.Param or Op.Jump => false,
            _ => true
        })) return null;
        return condition;

        bool Same(Node left, Node right, int depth)
        {
            left = resolve(left); right = resolve(right);
            if (ReferenceEquals(left, right)) return true;
            if (depth >= 16 || left.Type != right.Type) return false;
            if (right.Op == Op.Proj && right.Imm == CallResult.IntReturn && right.In.Length == 1 &&
                ReferenceEquals(right.In[0], call)) return ReferenceEquals(left, klass);
            if (left.IsConst && right.IsConst) return left.UImm == right.UImm;
            if (left.Op != right.Op || left.In.Length != right.In.Length || left.Op is not (Op.Add or Op.Load)) return false;
            for (int i = 0; i < left.In.Length; i++) if (!Same(left.In[i], right.In[i], depth + 1)) return false;
            if (right.Op == Op.Load) matchedLoads.Add(right);
            return true;
        }
    }
}
