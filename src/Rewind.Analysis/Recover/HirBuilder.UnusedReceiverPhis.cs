using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This is a use proof, not a declaration that any phi edge is dead. Every native call and
    // every observed return stays in its original block. Only the copies of a register which
    // all its consumers independently prove unused are left unread by the managed builder.
    private bool UnusedReceiverPhiCycle(Node root, Node at, MethodDef method, MethodAbi abi)
    {
        if (!abi.Known || root.Type != VT.I64 || !IntegerFlow(root) ||
            abi.This is not { Pass: PassKind.Integer, Size: 8, Count: 1, Position: var position } ||
            abi.UsesFullGenericSharing) return false;
        int slot = _fn.Regs.IntRegisterOf(position);
        if ((uint)slot >= (uint)_fn.Regs.IntArgs.Length) return false;
        var receiver = new ArgSlot(ArgSlotKind.IntReg, _fn.Regs.IntArgs[slot]);
        if (ProgramAnalysis.SlotsFrom(abi, _fn.Regs).Slots is not { } captured) return false;
        HashSet<ArgSlot> consumed = captured.ToHashSet();
        var phis = new HashSet<Node>();
        var leaves = new HashSet<Node>();
        var pending = new Queue<Node>();
        pending.Enqueue(root);
        bool calledHere = false;
        while (pending.TryDequeue(out Node? phi))
        {
            if (!phis.Add(phi)) continue;
            if (phis.Count > 256 || phi.Dead || !IntegerFlow(phi) ||
                phi.Block is not { } block || !_cfg.IsReachable(block)) return false;
            if (phi.Op == Op.Phi && (!block.Phis.Contains(phi) || phi.In.Length == 0 ||
                phi.In.Length != block.Preds.Count)) return false;
            foreach (Node input in phi.In)
                if (IntegerFlow(input)) pending.Enqueue(input);
                else leaves.Add(input);
            if (!_uses.TryGetValue(phi, out List<Node>? users)) continue;
            foreach (Node user in users)
            {
                if (user.Dead) continue;
                if (IntegerFlow(user)) { pending.Enqueue(user); continue; }
                if (!ReceiverCall(user, phi)) return false;
                calledHere |= ReferenceEquals(user, at);
            }
        }
        if (!calledHere || leaves.Count == 0 || leaves.Count > 256) return false;
        bool scratch = false;
        foreach (Node leaf in leaves)
        {
            if (leaf.Dead || !IntegerWord(leaf.Type)) return false;
            if (leaf.Op == Op.Undef || leaf.IsConst) { scratch = true; continue; }
            // Parameter reads are atoms; no deferred load, getter or allocation is evaluated here.
            if (leaf.Op == Op.Param && _fn.Params.Values.Contains(leaf)) continue;
            if (leaf.Op == Op.SlotValue && Peek(leaf) is SKlass klass &&
                UnusedReceiverProof.ClosedSignature(klass.Type) &&
                _m.ResolveUsageSlot(leaf.UImm) is { Kind: UsageKind.TypeInfo, Type: { } type } &&
                ReferenceEquals(type, klass.Type)) { scratch = true; continue; }
            // A completed managed void producer has already kept its call/effects in its own block.
            // Its native integer projection is scratch, including when an incoming edge carries it.
            // Never inspect or evaluate a future producer to establish this permission.
            if (leaf is { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In: [var completed] } &&
                _completedVoidCalls.Contains(completed) && Peek(leaf) is SJunk)
            { scratch = true; continue; }
            // A backedge may carry the same real call's integer result. It is independently stored,
            // so removing receiver-only copies cannot remove or move the call or its return read.
            // In particular, do not Eval a future producer from this earlier loop iteration.
            if (leaf is { Op: Op.Proj, Imm: CallResult.IntReturn, In: [var producer] } &&
                abi.Return == ReturnKind.Integer && ExactCall(producer) && ObservedReturn(leaf))
            { scratch = true; continue; }
            return false;
        }
        return scratch;

        // Integer width changes do not evaluate memory or call anything. They are common between
        // a W-register scratch phi and the X-register later captured as unused this. Follow them in
        // both directions, and still reject any real consumer other than the proved receiver calls.
        static bool IntegerWord(VT type) => type is VT.I8 or VT.I16 or VT.I32 or VT.I64;
        static bool IntegerFlow(Node value) => IntegerWord(value.Type) &&
            (value.Op == Op.Phi || value is { Op: Op.Trunc or Op.ZExt or Op.SExt, In: [var input] } &&
                IntegerWord(input.Type));

        bool ExactCall(Node call) => call.Op == Op.Call && !call.Dead && call.Block != null &&
            _cfg.IsReachable(call.Block) && call.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info &&
            info.Target == method.Address && info.Slots.Count == call.In.Length &&
            info.Slots.Distinct().Count() == info.Slots.Count &&
            info.Slots.All(s => s.Kind != ArgSlotKind.CheckedReceiver);

        bool ReceiverCall(Node call, Node phi)
        {
            if (!ExactCall(call) || call.Aux is not CallInfo info) return false;
            int thisReads = 0;
            for (int i = 0; i < call.In.Length; i++)
                if (ReferenceEquals(call.In[i], phi))
                {
                    if (info.Slots[i] == receiver) thisReads++;
                    else if (consumed.Contains(info.Slots[i])) return false;
                }
            return thisReads == 1;
        }

        bool ObservedReturn(Node value)
        {
            var seen = new HashSet<Node>();
            var todo = new Queue<Node>();
            todo.Enqueue(value);
            while (todo.TryDequeue(out Node? part))
            {
                if (!seen.Add(part)) continue;
                if (seen.Count > 32 || !_uses.TryGetValue(part, out List<Node>? users)) continue;
                foreach (Node user in users)
                {
                    if (user.Dead || user.Block == null || !_cfg.IsReachable(user.Block)) continue;
                    if (user.Op == Op.Store && user.In.Length == 2 && ReferenceEquals(user.In[1], part)) return true;
                    if (user.Op is Op.Trunc or Op.ZExt or Op.SExt && user.In.Length == 1)
                        todo.Enqueue(user);
                }
            }
            return false;
        }
    }
}
