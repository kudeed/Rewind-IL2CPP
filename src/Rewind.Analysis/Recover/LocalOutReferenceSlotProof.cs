using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// One private, zero-initialized ARM64 frame word passed to an exact out-reference
/// interface parameter. This checks native storage only; it never creates a type,
/// rewrites a memory access or authorizes a different interface declaration.
/// </summary>
internal static class LocalOutReferenceSlotProof
{
    internal static bool Proves(Function function, Cfg cfg, Node call, Node argument, out int offset)
    {
        offset = 0;
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            call is not { Dead: false, Op: Op.Call, Addr: > 0, Block: { } block,
                Aux: CallInfo { Indirect: true, NoReturn: false, Intrinsic: null } } ||
            argument is not { Dead: false, Type: VT.I64 } ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(call) || !cfg.IsReachable(block) ||
            !function.Params.TryGetValue(function.Regs.StackPointer, out Node? stack) ||
            stack is not { Dead: false, Op: Op.Param, Type: VT.I64, In.Length: 0 } ||
            stack.Imm != function.Regs.StackPointer || function.Blocks.Count > 4096) return false;

        var uses = new Dictionary<Node, List<(Node User, int Input)>>();
        var seen = new HashSet<Node>();
        foreach (Block owner in function.Blocks)
        foreach (Node node in owner.Phis.Concat(owner.Nodes))
        {
            if (node.Dead) continue;
            if (!ReferenceEquals(node.Block, owner) || !seen.Add(node) || seen.Count > 32768) return false;
            for (int i = 0; i < node.In.Length; i++)
            {
                if (!uses.TryGetValue(node.In[i], out var list)) uses[node.In[i]] = list = [];
                list.Add((node, i));
            }
        }

        // Follow every use of the actual entry SP, not just the chosen address.
        // A prior escape of another frame address could let a callee reach this
        // word too. Unknown arithmetic, phis, stores of an address and every
        // other call taking any frame address therefore keep the native gap.
        var addresses = new Dictionary<Node, long> { [stack] = 0 };
        var pending = new Queue<Node>(); pending.Enqueue(stack);
        var accesses = new List<(Node Node, long At, int Size)>();
        int passed = 0;
        while (pending.TryDequeue(out Node? address))
        {
            if (!uses.TryGetValue(address, out var users)) continue;
            foreach (var (user, input) in users)
            {
                if (user is { Op: Op.Add or Op.Sub, Type: VT.I64, Aux: null, In.Length: 2 } &&
                    (user.Op == Op.Add || input == 0) &&
                    user.In[1 - input] is { Dead: false, IsConst: true, Type: VT.I64 } constant)
                {
                    long delta = IrBuilder.SImm(constant);
                    if (delta is < int.MinValue or > int.MaxValue) return false;
                    long at = addresses[address] + (user.Op == Op.Sub ? -delta : delta);
                    if (at is < int.MinValue or > int.MaxValue) return false;
                    if (addresses.TryGetValue(user, out long previous))
                    { if (previous != at) return false; }
                    else { addresses[user] = at; pending.Enqueue(user); }
                    continue;
                }
                if (input == 0 && user is { Op: Op.Load or Op.Store, Aux: null, Addr: > 0 } &&
                    user.In.Length == (user.Op == Op.Load ? 1 : 2))
                {
                    int bytes = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
                    if (bytes <= 0) return false;
                    accesses.Add((user, addresses[address], bytes));
                    continue;
                }
                if (ReferenceEquals(user, call) && ReferenceEquals(address, argument))
                { passed++; continue; }
                return false;
            }
        }
        if (passed != 1 || !addresses.TryGetValue(argument, out long target) ||
            target is < int.MinValue or > -8 || (target & 7) != 0) return false;
        offset = (int)target;

        Node? initialized = null;
        int reads = 0;
        foreach (var (node, at, size) in accesses)
        {
            if (at >= target + 8 || target >= at + size) continue;
            if (at != target || size != 8 || node.Block?.Scope != block.Scope) return false;
            if (node.Op == Op.Store)
            {
                if (initialized != null || node.Type != VT.None ||
                    node.In[1] is not { IsConst: true, Type: VT.I64, UImm: 0 } ||
                    !Before(node, call)) return false;
                initialized = node;
            }
            else
            {
                if (node.Type != VT.I64 || !Before(call, node)) return false;
                reads++;
            }
        }
        return initialized != null && reads > 0;

        bool Before(Node first, Node second) => first.Block is { } from && second.Block is { } to &&
            cfg.IsReachable(from) && cfg.IsReachable(to) && from.Scope == to.Scope &&
            (ReferenceEquals(from, to)
                ? from.Nodes.IndexOf(first) is int a && a >= 0 && a < from.Nodes.IndexOf(second)
                : cfg.Dominates(from, to));
    }
}

public sealed partial class HirBuilder
{
    private bool DispatchOutReferenceArgument(Node call, Node argument, AbiParam parameter,
        ClosedInterfaceDispatchContract binding)
    {
        if (parameter is not { Pass: PassKind.Integer, Count: 1, Size: 8, IsDouble: false,
                Type: ByRefSig { ElementType: { } held } } ||
            !ClosedInterfaceDispatchContract.IsLocalOutReferenceElement(_m, held) ||
            parameter.ArgumentIndex < 0 || parameter.ArgumentIndex >= binding.Method.Parameters.Length ||
            !binding.Method.Parameters[parameter.ArgumentIndex].IsOut ||
            !ReferenceEquals(parameter.Type, binding.ParameterTypes[parameter.ArgumentIndex]) ||
            !LocalOutReferenceSlotProof.Proves(_fn, _cfg, call, argument, out int offset) ||
            FrameConflicts.Contains(offset) ||
            _frameVotes.TryGetValue(offset, out HashSet<TypeSig>? votes) &&
                votes.Any(type => !SameDispatchType(type, held))) return false;
        foreach (var (at, type) in _frameTypes)
        {
            var size = _p.Layouts.SizeOf(type);
            if (!size.Known || size.Size <= 0) return false;
            if ((long)at < (long)offset + 8 && (long)offset < (long)at + size.Size &&
                (at != offset || size.Size != 8 || !SameDispatchType(type, held))) return false;
        }
        foreach (var (at, buffer) in _stackBuffers)
            if ((long)at < (long)offset + 8 && (long)offset < (long)at + buffer.Size) return false;
        // The existing LocationOf/BuildCall path supplies the address and requests
        // the normal frame-type rebuild. Do not evaluate LocationOf during proof,
        // invent a new local here, trim snapshots or change a native memory node.
        return Peek(argument) is SFrame frame && frame.Offset == offset;
    }
}
