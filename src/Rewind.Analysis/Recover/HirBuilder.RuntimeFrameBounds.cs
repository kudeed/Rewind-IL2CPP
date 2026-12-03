using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record RuntimeBlockProof(BlockOp Operation, Node[] Inputs, TypeSig Type);
    private readonly Dictionary<Node, RuntimeBlockProof> _provenRuntimeBlocks = [];

    // Fully-shared value temporaries occupy [base-align16(sizeof(T)), base).
    // A bounded whole-value copy and a verified by-value invoker cannot reach
    // the guard above base. This proof accounts for every surviving pointer
    // use and for every alias of the private argument-table slot; it never
    // removes a canary branch itself or supplies a guessed sizeof(T).
    internal Dictionary<(Node User, int Input), int> ProvenRuntimeFrameUses()
    {
        var none = new Dictionary<(Node, int), int>();
        if (_fn.TryRegions.Count != 0 || _runtimeValueTemps.Count != 1 ||
            _provenRuntimeBlocks.Count != 1 || _originalInvokerFrameContracts.Count != 1) return none;
        var (allocation, variable) = _runtimeValueTemps.Single();
        if (allocation.Dead || allocation.Op != Op.Sub || allocation.In.Length != 2 ||
            !IsFrameAddress(allocation.In[0], out _) ||
            Eval(allocation.In[1]) is not SRuntimeExtent { Form: RuntimeExtent.StackAligned } extent ||
            extent.Type.Key != variable.Type.Key) return none;
        var (copyCall, copyProof) = _provenRuntimeBlocks.Single();
        if (copyCall.Dead || !copyCall.In.SequenceEqual(copyProof.Inputs) ||
            !copyProof.Operation.IsCopy || !ReferenceEquals(copyProof.Operation.Destination, allocation) ||
            copyProof.Type.Key != variable.Type.Key) return none;
        Node source = copyProof.Operation.Operand;
        if (source.Op != Op.Select || source.In.Length != 3 ||
            RuntimeValueTypeTest(source.In[0]) is not { } sourceType || sourceType.Key != variable.Type.Key ||
            !RuntimeArgumentSpill(source, source.In[2], source.In[1]) ||
            Eval(source.In[1]) is not SRef { Location: HArg } argument || argument.Type.Key != variable.Type.Key) return none;
        var nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).Distinct().ToArray();
        var users = new Dictionary<Node, List<Node>>();
        foreach (Node node in nodes)
            foreach (Node input in node.In.Distinct())
            {
                if (!users.TryGetValue(input, out var list)) users[input] = list = [];
                list.Add(node);
            }
        if (!users.TryGetValue(source, out var sourceUsers) || sourceUsers.Count != 1 ||
            !ReferenceEquals(sourceUsers[0], copyCall)) return none;
        var proved = new Dictionary<(Node, int), int>
        {
            [(allocation, 0)] = 0,
            [(source, 2)] = _ptr,
        };
        var active = new HashSet<Node>();
        var done = new HashSet<Node>();
        return UsesStayInValue(allocation) ? proved : none;

        bool RepresentsTemporary(Node node) =>
            MergedRuntimeRepresentation(node) is SRef { Location: HLocal local } &&
            ReferenceEquals(local.Variable, variable);

        bool UsesStayInValue(Node pointer)
        {
            if (done.Contains(pointer)) return true;
            if (!active.Add(pointer)) return false;
            if (!users.TryGetValue(pointer, out var actualUses) || actualUses.Count == 0) return false;
            foreach (Node use in actualUses)
            {
                if (ReferenceEquals(use, copyCall) && ReferenceEquals(pointer, allocation)) continue;
                if (use.Op == Op.Phi && RepresentsTemporary(use) && UsesStayInValue(use)) continue;
                if (use.Op == Op.Load && use.Type == VT.I64 && use.In.Length == 1 &&
                    ReferenceEquals(use.In[0], pointer) && users.TryGetValue(use, out var loadedUsers) &&
                    loadedUsers.Count != 0 && loadedUsers.All(n => n.Op == Op.Phi && RepresentsTemporary(n) && UsesStayInValue(n))) continue;
                if (use.Op == Op.Store && use.In.Length == 2 && ReferenceEquals(use.In[1], pointer) &&
                    PrivateInvokerTable(use)) continue;
                return false;
            }
            active.Remove(pointer); done.Add(pointer); return true;
        }

        bool PrivateInvokerTable(Node store)
        {
            if (!IsFrameAddress(store.In[0], out int offset) || store.In[1].Type.Bytes() != _ptr) return false;
            var (invoker, contract) = _originalInvokerFrameContracts.Single();
            int entry = Array.IndexOf(contract.ArgumentStores, store);
            if (entry < 0 || contract.ArgumentTypes[entry].Key != variable.Type.Key ||
                invoker.Dead || invoker.Aux is not CallInfo info || info.Slots.Count != invoker.In.Length ||
                contract.Inputs.Any(pair => !info.Slots.Contains(pair.Key) ||
                    !ReferenceEquals(invoker.In[info.Slots.IndexOf(pair.Key)], pair.Value))) return false;
            foreach (Node node in nodes)
            {
                // No other read or overwrite may recover or publish the native
                // temporary's address from the argument table.
                if (node.Op is Op.Load or Op.Store && node.In.Length > 0 &&
                    IsFrameAddress(node.In[0], out int at))
                {
                    int bytes = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    if (at < (long)offset + _ptr && offset < (long)at + bytes && !ReferenceEquals(node, store)) return false;
                }
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!IsFrameAddress(node.In[input], out int inputAt)) continue;
                    if (node.Op is Op.Load or Op.Store && input == 0) continue;
                    if (node.Op == Op.Add && IsFrameAddress(node, out _)) continue;
                    if (proved.ContainsKey((node, input))) continue;
                    if (node.Op == Op.Call && TryOriginalInvokerAccess(node, input, out int reach, out _))
                    {
                        if (reach == StackPromotion.NotTaken) continue;
                        if (reach <= 0) return false;
                        bool overlaps = inputAt < (long)offset + _ptr && offset < (long)inputAt + reach;
                        if (!overlaps || ReferenceEquals(node, invoker) &&
                            info.Slots[input] == new ArgSlot(ArgSlotKind.IntReg, 3)) continue;
                    }
                    // An additional frame-pointer store, unknown call, dynamic
                    // address, or returned address could alias this table.
                    return false;
                }
            }
            return true;
        }
    }
}
