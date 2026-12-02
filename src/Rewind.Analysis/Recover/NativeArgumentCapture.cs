using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A complete native-body proof that a physical argument is neither retained nor returned. Access
/// extent is a separate question: a sixteen-byte receiver can still be saved in a global variable.
/// The raw graph is never normalized, promoted or modified by this query.
/// </summary>
internal sealed class NativeArgumentCapture(ProgramAnalysis program)
{
    private sealed record Body(Function Raw, Dictionary<Node, List<(Node User, int Input)>> Uses, long GraphUnits);
    private readonly Dictionary<ulong, Body?> _bodies = [];
    private readonly LinkedList<ulong> _bodyOrder = [];
    private readonly Dictionary<ulong, LinkedListNode<ulong>> _bodyPositions = [];
    private readonly int _bodyCacheEntries = 128;
    private readonly long _bodyGraphBudget = 65536;
    private long _bodyGraphUnits, _bodyEvictions;

    internal NativeArgumentCapture(ProgramAnalysis program, int bodyCacheEntries, long bodyGraphBudget) : this(program)
    {
        if (bodyCacheEntries <= 0) throw new ArgumentOutOfRangeException(nameof(bodyCacheEntries));
        if (bodyGraphBudget <= 0) throw new ArgumentOutOfRangeException(nameof(bodyGraphBudget));
        _bodyCacheEntries = bodyCacheEntries;
        _bodyGraphBudget = bodyGraphBudget;
    }

    internal string CacheStatistics =>
        $"rawBodies={_bodies.Count}/{_bodyCacheEntries},rawGraphUnits={_bodyGraphUnits}/{_bodyGraphBudget},rawEvictions={_bodyEvictions},answers={_answers.Count}";

    private void RemoveBody(ulong address)
    {
        if (!_bodies.Remove(address, out Body? prior)) return;
        _bodyGraphUnits -= prior?.GraphUnits ?? 0;
        _bodyOrder.Remove(_bodyPositions[address]);
        _bodyPositions.Remove(address);
    }

    // Raw graphs are immutable, recomputable proof inputs. Eviction never becomes a proof answer:
    // keep the independent boolean summaries, including KnownNotRetained's established contracts.
    // Active recursive checks hold their own Body reference even if a child evicts its parent.
    private Body? RememberBody(ulong address, Body? body)
    {
        RemoveBody(address);
        long units = body?.GraphUnits ?? 0;
        if (units > _bodyGraphBudget) return body;
        while (_bodies.Count >= _bodyCacheEntries || _bodyGraphUnits + units > _bodyGraphBudget)
        {
            RemoveBody(_bodyOrder.First!.Value);
            _bodyEvictions++;
        }
        _bodies.Add(address, body);
        _bodyPositions.Add(address, _bodyOrder.AddLast(address));
        _bodyGraphUnits += units;
        return body;
    }

    private readonly Dictionary<(ulong Address, ArgSlot Slot), bool> _answers = [];
    private readonly HashSet<(ulong Address, ArgSlot Slot)> _active = [];
    private ulong? _excludedBody;

    // A late caller may seed an independent callee summary without re-reading itself through
    // a forwarding chain. The restriction follows every recursive query on this cache and is
    // restored even when a reader rejects or throws. It is never installed inside an active proof.
    internal bool DoesNotRetain(Node call, int input, ulong excludedBody)
    {
        if (excludedBody == 0 || _active.Count != 0 || _excludedBody != null) return false;
        ulong? prior = _excludedBody;
        _excludedBody = excludedBody;
        try { return DoesNotRetain(call, input); }
        finally { _excludedBody = prior; }
    }

    private bool Excluded(ulong address)
    {
        if (_excludedBody is not ulong excluded) return false;
        if (address == excluded) return true;
        try
        {
            if (program.RangeOf(address) is { Start: var start } && start == excluded) return true;
            CallTarget target = program.Resolve(address);
            return target.Methods.Any(method => method.Address == excluded) ||
                target.Insts.Any(instance => instance.Address == excluded || instance.BodyInstantiation?.Address == excluded);
        }
        catch (Exception exception) when (exception is not OutOfMemoryException and not StackOverflowException)
        {
            throw new InvalidOperationException($"Cannot resolve native argument-capture exclusion at 0x{address:X} (excluded body 0x{excluded:X})", exception);
        }
    }

    // A late memory proof may reuse an already established complete-body summary without
    // triggering another lift or resolving a new body. An unknown answer stays unknown.
    internal bool KnownNotRetained(Node call, int input)
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.Format != ImageFormat.Elf ||
            call.Op is not (Op.Call or Op.TailCall) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Slots.Count != call.In.Length || (uint)input >= (uint)info.Slots.Count ||
            info.Slots.Distinct().Count() != info.Slots.Count) return false;
        ArgSlot slot = info.Slots[input];
        if (Excluded(info.Target)) return false;
        if (KnownHelperDoesNotRetain(info.Target, slot)) return true;
        return slot.Kind == ArgSlotKind.IntReg && slot.Index is >= 0 and <= 8 &&
            _answers.TryGetValue((info.Target, slot), out bool known) && known;
    }

    internal bool DoesNotRetain(Node call, int input)
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.Format != ImageFormat.Elf ||
            call.Op is not (Op.Call or Op.TailCall) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Slots.Count != call.In.Length || (uint)input >= (uint)info.Slots.Count ||
            info.Slots.Distinct().Count() != info.Slots.Count)
            return false;
        // No inference about an indirect target, a shifted adapter, stack forwarding or FP-encoded
        // addresses. The callee's entry register must denote the original physical input exactly.
        ArgSlot slot = info.Slots[input];
        if (Excluded(info.Target)) return false;
        if (KnownHelperDoesNotRetain(info.Target, slot)) return true;
        return slot.Kind == ArgSlotKind.IntReg && slot.Index is >= 0 and <= 8 &&
            DoesNotRetain(info.Target, slot);
    }

    private bool KnownHelperDoesNotRetain(ulong address, ArgSlot slot) =>
        // memcpy reads the source bytes but neither saves nor returns its source pointer. Its
        // destination is deliberately excluded: the returned address must still be traced.
        slot.Kind == ArgSlotKind.IntReg &&
        (slot.Index == 1 && program.Helpers.At(address) is
        {
            Kind: HelperKind.Memcpy, IntArgs: 3, FloatArgs: 0, IsDouble: false,
            BufferFirst: false, NoReturn: false,
        } ||
        // The destination slot is reported only to native GC bookkeeping, which the existing CLR
        // write-barrier projection replaces. This is not a managed escape of the slot address.
        // The value in r1 is published by the store and must never inherit this contract.
        slot.Index == 0 && program.Helpers.At(address) is
        {
            Kind: HelperKind.WriteBarrier, IntArgs: 2, FloatArgs: 0, IsDouble: false,
            BufferFirst: false, NoReturn: false, ReturnsValue: false,
        });

    // A caller may use this only after independently proving every possible native target and
    // the unchanged physical slot. The original direct-call and complete-body gates still apply.
    internal bool DoesNotRetain(ulong address, ArgSlot slot)
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.Format != ImageFormat.Elf ||
            address == 0 || slot.Kind != ArgSlotKind.IntReg || slot.Index is < 0 or > 8) return false;
        var key = (address, slot);
        if (Excluded(address)) return false;
        // An unrestricted answer may depend on the body excluded by this query.
        // Recheck forwarding chains under the current scope instead of borrowing it.
        if (_excludedBody == null && _answers.TryGetValue(key, out bool known)) return known;
        if (_active.Count >= 6 || !_active.Add(key)) return false;
        bool result = false, failed = false;
        try
        {
            List<MethodAbi>? abis = ExactAbis(address);
            if (abis == null) return false;
            // Raw calls can carry stale argument-register captures. Only a complete ABI agreement
            // that this slot is absent permits ignoring it; parameter starts alone miss pair tails.
            if (abis.All(abi => !ProgramAnalysis.SlotsFrom(abi, program.Abi.Regs).Slots!.Contains(slot)))
                result = true;
            else if (CompleteBody(address, abis[0]) is { } body)
                result = Check(body, slot.Index, abis);
        }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
        {
            failed = true;
            RemoveBody(address);
            throw new InvalidOperationException($"Native argument-capture proof failed for 0x{address:X}, register x{slot.Index}", e);
        }
        finally
        {
            _active.Remove(key);
            // A scope restriction may be the only reason this otherwise independent query
            // failed. Do not poison a later unrestricted query with that contextual failure.
            if (!failed && _excludedBody == null) _answers[key] = result;
        }
        return result;
    }

    private List<MethodAbi>? ExactAbis(ulong address)
    {
        CallTarget target = program.Resolve(address);
        if (!target.IsManaged || target.Helper != null || target.Forwarded) return null;
        var abis = new List<MethodAbi>();
        foreach (var method in target.Methods)
        {
            if (method.Address != address) return null;
            abis.Add(program.Abi.For(method, [], []));
        }
        foreach (var instance in target.Insts)
        {
            // Resolve also recognizes thunks, copies and adapters. Their logical signatures do not
            // independently prove the register mapping of the actual bytes being read here.
            if (instance.Address != address) return null;
            abis.Add(program.Abi.For(instance));
        }
        return abis.Count != 0 && abis.All(a => a.Known && !a.UsesFullySharedRuntime && !a.UsesFullySharedReturnBuffer) ? abis : null;
    }

    private Body? CompleteBody(ulong address, MethodAbi abi)
    {
        if (Excluded(address)) return null;
        if (_bodies.TryGetValue(address, out Body? body)) return body;
        RememberBody(address, null);
        FunctionRange? range = program.RangeOf(address);
        if (range is not { Chained: false } bound || bound.Start != address || bound.End <= address ||
            bound.End - address > 16384 ||
            program.Model.Image is not ElfImage elf ||
            !elf.TryGetLsdaFreeUnwindRange(address, out FunctionRange native) || native.Chained ||
            native.Start != bound.Start || native.End != bound.End)
            return null;
        Function raw = program.NewLifter().Lift(address);
        if (!UnusedReceiverProof.CompleteBody(raw, address, abi, false, range, program.Model.Image))
            return null;
        Node[] nodes = raw.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
        if (nodes.Length > 8192 || nodes.Any(n => n.Dead)) return null;
        var uses = new Dictionary<Node, List<(Node User, int Input)>>();
        foreach (Node node in nodes)
            for (int i = 0; i < node.In.Length; i++)
            {
                if (!uses.TryGetValue(node.In[i], out var readers)) uses[node.In[i]] = readers = [];
                readers.Add((node, i));
            }
        return RememberBody(address, new Body(raw, uses,
            (long)nodes.Length + raw.Params.Count + nodes.Sum(node => (long)node.In.Length)));
    }

    private bool Check(Body body, int register, List<MethodAbi> abis)
    {
        if (!body.Raw.Params.TryGetValue(register, out Node? entry)) return true;
        if (entry.Type != VT.I64) return false;
        var pending = new Queue<Node>();
        var seen = new HashSet<Node>();
        pending.Enqueue(entry);
        while (pending.TryDequeue(out Node? value))
        {
            if (!seen.Add(value)) continue;
            if (!body.Uses.TryGetValue(value, out var readers)) continue;
            foreach (var (user, input) in readers)
            {
                switch (user.Op)
                {
                    case Op.Load when input == 0 && user.In.Length == 1:
                        // Reading the pointee is not saving its address. Address stores, including
                        // self-pointer stores and private stack spills, are rejected below.
                        continue;
                    case Op.Store when input == 0 && user.In.Length == 2:
                        continue;
                    case Op.Call or Op.TailCall:
                        if (DoesNotRetain(user, input)) continue;
                        return false;
                    case Op.Return:
                        if (!abis.Any(abi => Returned(abi, input))) continue;
                        return false;
                    case Op.Phi:
                    case Op.Add or Op.Sub or Op.Mul or Op.MulHiS or Op.MulHiU or Op.DivS or Op.DivU or Op.RemS or Op.RemU:
                    case Op.And or Op.Or or Op.Xor or Op.Shl or Op.ShrU or Op.ShrS or Op.Rol or Op.Ror or Op.Neg or Op.Not:
                    case Op.Bswap or Op.Popcnt or Op.Lzcnt or Op.Tzcnt:
                    case Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU:
                    case Op.AddOvfS or Op.AddOvfU or Op.SubOvfS or Op.SubOvfU or Op.MulOvfS or Op.MulOvfU:
                    case Op.FAdd or Op.FSub or Op.FMul or Op.FDiv or Op.FNeg or Op.FAbs or Op.FSqrt or Op.FMin or Op.FMax:
                    case Op.FCmpEq or Op.FCmpLt or Op.FCmpLe or Op.FCmpUnord:
                    case Op.ZExt or Op.SExt or Op.Trunc or Op.SIntToF or Op.UIntToF or Op.FToSInt or Op.FToUInt:
                    case Op.FExt or Op.FTrunc or Op.BitsToF or Op.FToBits or Op.Concat:
                    case Op.Select or Op.Flags or Op.FlagCond:
                        // Keep all representations tainted, including low/high words and FP bit
                        // copies. Even a control-dependent publication is outside this narrow proof.
                        pending.Enqueue(user);
                        continue;
                    default:
                        // This includes a stored address, a branch based on address bits, an idiom,
                        // an unsupported effect and an address exposed through an actual result.
                        return false;
                }
            }
        }
        return true;
    }

    // A64 ReturnValues includes speculative result lanes. Only the physical return contract may
    // dismiss one; disagreement among registered signatures keeps the union of their observations.
    private static bool Returned(MethodAbi abi, int index)
    {
        if (index >= 10) return true;
        return abi.Return switch
        {
            ReturnKind.Void or ReturnKind.Buffer => false,
            ReturnKind.Integer or ReturnKind.StructInRegister => index == 0,
            ReturnKind.StructInRegisterPair => index is 0 or 3,
            ReturnKind.Float => index == 1,
            ReturnKind.Double => index is 1 or 2,
            ReturnKind.FloatAggregate => index is not (0 or 3),
            _ => true,
        };
    }
}
