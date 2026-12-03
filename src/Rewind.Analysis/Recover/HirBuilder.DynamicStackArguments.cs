using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A64 capture reads an outgoing stack word at the call PC. That synthetic Load has a BL/BLR
    // instruction, not an LDR. Require the exact same call, physical slot and common SP displacement.
    // A known ABI can also say which low bytes of that word are data rather than argument padding.
    private int PrivateStackArgumentBytes(Node load, IReadOnlyDictionary<Node, int> offsets)
    {
        if (load.Op != Op.Load || load.Type != VT.I64 || load.In.Length != 1 || load.Aux != null ||
            load.Block == null || !offsets.TryGetValue(load.In[0], out int at) ||
            !_uses.TryGetValue(load, out List<Node>? allUsers)) return 0;
        Node[] users = allUsers.Where(user => !user.Dead).Distinct().ToArray();
        if (users.Length != 1 || users[0] is not { Op: Op.Call, Aux: CallInfo info } call ||
            !ReferenceEquals(load.Block, call.Block) || load.Addr != call.Addr ||
            load.Block.Nodes.IndexOf(load) < 0 || load.Block.Nodes.IndexOf(load) >= load.Block.Nodes.IndexOf(call) ||
            info.Slots.Count != call.In.Length || call.Addr < _fn.Address || call.Addr >= _fn.End ||
            _fn.End - call.Addr < 4 || (call.Addr & 3) != 0 || !_m.Image.TrySpan(call.Addr, 4, out _)) return 0;
        uint word = _m.Image.U32(call.Addr);
        if (info.Indirect ? (word & 0xFFFFFC1Fu) != 0xD63F0000u : (word & 0xFC000000u) != 0x94000000u) return 0;
        if (!info.Indirect)
        {
            long displacement = (long)((int)(word << 6) >> 4);
            if (unchecked((ulong)((long)call.Addr + displacement)) != info.Target) return 0;
        }
        int bytes = 0;
        long? stackBase = null;
        for (int i = 0; i < call.In.Length; i++)
        {
            if (!ReferenceEquals(call.In[i], load)) continue;
            if (info.Slots[i] is not { Kind: ArgSlotKind.Stack, Index: >= 0 } slot ||
                info.Slots.Count(candidate => candidate == slot) != 1) return 0;
            long basis = (long)at - 8L * slot.Index;
            if (stackBase != null && stackBase != basis) return 0;
            stackBase = basis;
            int used = 8;
            if (ChosenCalls.TryGetValue(call, out var chosen) && chosen.Abi.Known && chosen.Shift == 0)
            {
                foreach (AbiParam parameter in chosen.Abi.Params)
                {
                    if (!_fn.Regs.IsStackPosition(parameter.Position)) continue;
                    int first = _fn.Regs.StackSlotOf(parameter.Position);
                    int words = parameter.Pass is PassKind.IntegerPair or PassKind.FloatAggregate ? (parameter.Size + 7) / 8 : 1;
                    if (slot.Index < first || slot.Index >= (long)first + words) continue;
                    if (parameter.Role == ParamRole.Argument && parameter.Pass != PassKind.Indirect &&
                        parameter.Type is { ContainsGenericParameter: false } type && type is not (ByRefSig or PointerSig) &&
                        RuntimeIndependentStorage(type, unmanaged: true) &&
                        _p.Layouts.SizeOf(type) is { Known: true, Size: > 0 } size && size.Size == parameter.Size)
                        used = Math.Clamp(size.Size - 8 * (slot.Index - first), 1, 8);
                    break;
                }
            }
            if (used is not (1 or 2 or 4 or 8)) used = 8;
            bytes = Math.Max(bytes, used);
        }
        if (bytes == 0 || stackBase == null) return 0;
        for (int i = 0; i < call.In.Length; i++)
        {
            if (info.Slots[i] is not { Kind: ArgSlotKind.Stack } slot ||
                call.In[i] is not { Op: Op.Load, In.Length: 1 } other || other.Addr != call.Addr) continue;
            if (!offsets.TryGetValue(other.In[0], out int offset) || (long)offset - 8L * slot.Index != stackBase) return 0;
        }
        return bytes;
    }

    private static Dictionary<Node, Node> PrivateStackWordSources(Node[] nodes, IReadOnlyDictionary<Node, int> offsets)
    {
        var sources = new Dictionary<Node, Node>();
        foreach (Node load in nodes)
        {
            if (load.Op != Op.Load || load.Type != VT.I64 || load.In.Length != 1 || load.Block == null ||
                !offsets.TryGetValue(load.In[0], out int start) || start >= 0) continue;
            for (int i = load.Block.Nodes.IndexOf(load) - 1; i >= 0; i--)
            {
                Node store = load.Block.Nodes[i];
                if (store.Dead || store.Op != Op.Store || store.In.Length != 2 ||
                    !offsets.TryGetValue(store.In[0], out int at) || at >= (long)start + 8 ||
                    start >= (long)at + store.In[1].Type.Bytes()) continue;
                // Any later partial overwrite breaks this exact identity. Calls and other memory
                // aliases are independently checked against the whole tail before it is promoted.
                if (at == start && store.In[1].Type == VT.I64) sources[load] = store.In[1];
                break;
            }
        }
        return sources;
    }

    private bool PrivateStackWordsRemainWhole(Node[] nodes, IReadOnlyDictionary<Node, int> offsets,
        IReadOnlySet<Node> words, IReadOnlyDictionary<Node, int> argumentBytes)
    {
        if (words.Count == 0) return true;
        foreach (Node load in nodes.Where(node => node.Op == Op.Load && node.In.Length == 1 &&
            offsets.TryGetValue(node.In[0], out int at) && at < 0))
        {
            int start = offsets[load.In[0]], needed = argumentBytes.GetValueOrDefault(load, load.Type.Bytes());
            bool Overlaps(Node store, int begin, int width) => offsets[store.In[0]] < (long)begin + width &&
                begin < (long)offsets[store.In[0]] + store.In[1].Type.Bytes();
            if (!words.Any(store => Overlaps(store, start, needed))) continue;
            if (load.Block == null) return false;
            var latest = new Node?[needed];
            int missing = needed;
            for (int i = load.Block.Nodes.IndexOf(load) - 1; i >= 0 && missing != 0; i--)
            {
                Node store = load.Block.Nodes[i];
                if (store.Dead || store.Op != Op.Store || store.In.Length != 2 ||
                    !offsets.TryGetValue(store.In[0], out int at) || !Overlaps(store, start, needed)) continue;
                int width = store.In[1].Type.Bytes();
                for (int b = 0; b < needed; b++)
                    if (latest[b] == null && (long)start + b >= at && (long)start + b < (long)at + width)
                    { latest[b] = store; missing--; }
            }
            // Unresolved predecessor bytes might still contain an address; do not manufacture its
            // low/high halves. Straight-line outgoing arguments have a complete set of real stores.
            for (int b = 0; b < needed; b++)
                if (latest[b] == null && words.Any(store => Overlaps(store, start + b, 1))) return false;
            Node[] touched = latest.Where(store => store != null && words.Contains(store)).Distinct().Cast<Node>().ToArray();
            if (touched.Length == 0) continue;
            if (touched.Length != 1 || needed != 8 || load.Type != VT.I64 ||
                offsets[touched[0].In[0]] != start || latest.Any(store => !ReferenceEquals(store, touched[0]))) return false;
            // SSA byte splitting reconstructs Concat(high(x), low(x)) to the original x. An address
            // is passed as that same typed value, never converted to a pair of integer expressions.
        }
        return true;
    }

    private bool NarrowPrivateStackArguments(IReadOnlyDictionary<Node, int> bytes)
    {
        bool changed = false;
        foreach (var (load, width) in bytes)
        {
            if (width is not (1 or 2 or 4) || load.Block == null) continue;
            Block block = load.Block;
            int position = block.Nodes.IndexOf(load);
            Node narrow = _fn.NewNode(Op.Load, VTExtensions.IntOfBytes(width), block, load.In[0]);
            narrow.Addr = load.Addr;
            Node wide = _fn.NewNode(Op.ZExt, VT.I64, block, narrow); wide.Addr = load.Addr;
            foreach (Node user in _uses[load].Where(user => !user.Dead))
                for (int i = 0; i < user.In.Length; i++)
                    if (ReferenceEquals(user.In[i], load)) user.In[i] = wide;
            block.Nodes.InsertRange(position, [narrow, wide]);
            load.Dead = true;
            changed = true;
        }
        return changed;
    }
}
