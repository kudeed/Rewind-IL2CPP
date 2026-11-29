using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private Cfg? _initializationCfg;

    // This runs while the original initializer calls are still present. A loop-carried address or one
    // is not yet a literal when RemoveInitFlagStores runs; later scalar cleanup exposes it too late.
    private void NormalizeInitializationGuards()
    {
        _initializationCfg = null;
        TraceInitialization($"begin bitflags=0x{program.Klass.Bitflags:X} cctor-finished=0x{program.Klass.CctorFinished:X}");
        foreach (Block guard in _fn.Blocks)
        {
            if (guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || guard.Succs.Count != 2) continue;
            if (!InitializationFlagTest(branch.In[0], out Node load, out bool nonzero, out bool lowBit))
            {
                TraceInitialization("flag-test/rejected", branch.In[0], guard);
                continue;
            }
            Block ready = guard.Succs[nonzero ? 0 : 1], slow = guard.Succs[nonzero ? 1 : 0];
            if (ReferenceEquals(ready, slow) || slow.Preds.Count != 1 || !ReferenceEquals(slow.Preds[0], guard))
            {
                TraceInitialization($"entry-shape/rejected ready={ready.Id} slow={slow.Id} slow-preds={string.Join(",", slow.Preds.Select(p => p.Id))}", load, guard);
                continue;
            }

            bool proved = false;
            Block? preservedExit = null;
            if (load.Type == VT.I8 && InvariantInteger(load.In[0], out ulong flag) &&
                program.Model.Image.SectionAt(flag) is { IsWritable: true, IsExecutable: false } section &&
                (section.Flags & SectionFlags.ZeroFill) != 0 && program.Model.Image.IsMapped(flag, 1) &&
                program.Model.Image.U8(flag) == 0 && program.Model.ResolveUsageSlot(flag) == null &&
                MetadataInitializationPath(guard, slow, ready, flag, out List<Node> stores))
            {
                foreach (Node store in stores) store.Dead = true;
                proved = true;
            }
            else if (lowBit && load.Type is VT.I8 or VT.I16 && load.In[0] is { Op: Op.Add, In.Length: 2 } address &&
                InvariantInteger(address.In[1], out ulong offset) && offset == (ulong)program.Klass.Bitflags)
            {
                // Bit zero is initialized_and_no_error. Do not replace the whole packed flag load:
                // other consumers may inspect unrelated bits, including the next byte of an LDRH.
                proved = ClassInitializationPath(guard, slow, ready, address.In[0], out preservedExit);
                if (!proved && ClassMetadataReadyPath(guard, slow, ready, address.In[0]))
                {
                    // CLR metadata readiness is separate from either path's ordinary data values. Select
                    // the already-ready edge; do not rewrite a reload, phi input or the packed class flags.
                    TraceInitialization("class-metadata/ready-projection", load, guard);
                    proved = true;
                }
            }
            if (!proved)
            {
                TraceInitialization($"guard/not-proved load-type={load.Type} low-bit={lowBit} nonzero={nonzero}", load, guard);
                continue;
            }
            TraceInitialization("guard/proved", load, guard);
            if (preservedExit != null)
            {
                // The initialized path supplies the values, as in AssumeClassesInitialized. Retain the
                // existing try gate and its handler by routing control through its proved normal path;
                // do not accidentally select the slow reloads' different join values. The exact helper
                // is removed by the existing ClassInitSlow rule, not called an additional time.
                int fast = ready.Preds.IndexOf(guard), retained = ready.Preds.IndexOf(preservedExit);
                foreach (Node phi in ready.Phis) phi.In[retained] = phi.In[fast];
            }
            // This proof is about this control-flow use. A shared comparison may have other consumers.
            branch.In[0] = _b.Const(VT.I1, nonzero != (preservedExit != null) ? 1 : 0);
            _result.GuardsRemoved++;
        }
        foreach (Block block in _fn.Blocks) block.Nodes.RemoveAll(n => n.Dead);
    }

    private bool InitializationFlagTest(Node condition, out Node load, out bool nonzero, out bool lowBit)
    {
        load = null!; nonzero = false; lowBit = false;
        condition = Resolve(condition);
        if (condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2) return false;
        Node value;
        if (condition.In[1].IsConstValue(0)) value = condition.In[0];
        else if (condition.In[0].IsConstValue(0)) value = condition.In[1];
        else return false;
        nonzero = condition.Op == Op.CmpNe;
        value = StripInitializationWidth(value);
        if (value.Op == Op.And && value.In.Length == 2)
        {
            if (value.In[1].IsConstValue(1)) value = value.In[0];
            else if (value.In[0].IsConstValue(1)) value = value.In[1];
            else return false;
            lowBit = true;
        }
        value = StripInitializationWidth(value);
        if (value.Op != Op.Load || value.In.Length != 1) return false;
        load = value;
        return true;
    }

    private Node StripInitializationWidth(Node value)
    {
        value = Resolve(value);
        for (int n = 0; n < 8 && value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1; n++)
            value = Resolve(value.In[0]);
        return value;
    }

    private bool MetadataInitializationPath(Block guard, Block slow, Block ready, ulong flag, out List<Node> stores)
    {
        stores = [];
        bool initializer = false;
        var seen = new HashSet<Block>();
        for (Block block = slow; !ReferenceEquals(block, ready); block = block.Succs[0])
        {
            if (seen.Count == 8 || !seen.Add(block) || block.Preds.Count != 1 ||
                block.Terminator is not { Op: Op.Jump } || block.Succs.Count != 1)
                return InitializationReject($"metadata-path/nonlinear blocks={seen.Count} preds={block.Preds.Count} succs={block.Succs.Count} terminator={block.Terminator?.Op}", block.Terminator, block);
            foreach (Node node in block.Nodes)
            {
                if (node.Dead || node.IsTerminator || !node.IsEffect) continue;
                if (node.Op == Op.Load)
                {
                    // The compiler may reload a read-only GOT entry to obtain the metadata slot address.
                    if (!InvariantInteger(node, out _) && !InitializedPrivateStackRead(node, guard))
                        return InitializationReject("metadata-path/unproved-load", node, block);
                }
                else if (node.Op == Op.Store && node.In.Length == 2 && node.In[1].Type == VT.I8 &&
                    InvariantInteger(node.In[0], out ulong destination) && destination == flag &&
                    InvariantInteger(node.In[1], out ulong one) && one == 1)
                {
                    if (!initializer) return InitializationReject("metadata-path/store-before-initializer", node, block);
                    stores.Add(node);
                }
                else if (stores.Count == 0 && IsMetadataInitializer(node)) initializer = true;
                else return InitializationReject($"metadata-path/unproved-effect helper={HelperOf(node)}", node, block);
            }
        }
        return initializer && stores.Count != 0 || InitializationReject($"metadata-path/incomplete initializer={initializer} stores={stores.Count}", block: slow);
    }

    private bool ClassInitializationPath(Block guard, Block slow, Block ready, Node klass, out Block? preservedExit,
        HelperKind acceptedKind = HelperKind.ClassInitSlow)
    {
        preservedExit = null;
        if (acceptedKind is not (HelperKind.ClassInit or HelperKind.ClassInitSlow)) return false;
        bool initialized = false;
        Block first = slow;
        int region = -1;
        if (slow.Terminator is { Op: Op.Branch, In.Length: 1 } branch && Function.IsTryEntry(branch.In[0]))
        {
            if (!InitializationTryGate(guard, slow, ready, out first, out region)) return false;
        }
        var seen = new HashSet<Block>();
        Block? last = null;
        for (Block block = first; !ReferenceEquals(block, ready); block = block.Succs[0])
        {
            if (seen.Count == 8 || !seen.Add(block) || block.Preds.Count != 1 ||
                block.Terminator is not { Op: Op.Jump } || block.Succs.Count != 1)
                return InitializationReject($"class-path/nonlinear blocks={seen.Count} preds={block.Preds.Count} succs={block.Succs.Count} terminator={block.Terminator?.Op}", block.Terminator, block);
            if (region >= 0 && block.Scope != 2 * region && block.Scope != guard.Scope)
                return InitializationReject("class-path/foreign-scope", block: block);
            last = block;
            foreach (Node node in block.Nodes)
            {
                if (node.Dead || node.IsTerminator || !node.IsEffect) continue;
                if (node.Op == Op.Load)
                {
                    if (InvariantInteger(node, out _)) continue;
                    if (node.Type == VT.I64 && InvariantInteger(node.In[0], out ulong slot) && IsMetadataSlot(slot)) continue;
                    if (InitializedPrivateStackRead(node, guard)) continue;
                    return InitializationReject("class-path/unproved-load", node, block);
                }
                if (initialized) return InitializationReject("class-path/extra-effect", node, block);
                if (HelperOf(node) != acceptedKind)
                    return InitializationReject($"class-path/wrong-helper actual={HelperOf(node)} expected={acceptedKind}", node, block);
                if (region >= 0 && block.Scope != 2 * region)
                    return InitializationReject("class-path/helper-outside-region", node, block);
                if (IntArg(node, 0) is not { } argument) return InitializationReject("class-path/missing-argument", node, block);
                if (!ReferenceEquals(Resolve(argument), Resolve(klass)))
                {
                    TraceInitialization("class-path/expected-klass", klass, guard);
                    return InitializationReject("class-path/klass-argument-mismatch", argument, block);
                }
                initialized = true;
            }
        }
        if (!initialized) return InitializationReject("class-path/no-initializer", block: slow);
        if (region >= 0)
        {
            // Exactly the original fast edge and the proved normal exit. Keeping the fast input on
            // the retained exit preserves results even when a spill's value cannot be forwarded.
            if (last == null || ready.Preds.Count != 2 || ready.Preds.Count(b => ReferenceEquals(b, guard)) != 1 ||
                ready.Preds.Count(b => ReferenceEquals(b, last)) != 1 ||
                ready.Phis.Any(phi => phi.Op != Op.Phi || phi.In.Length != 2 || phi.In.Any(input => input.Type != phi.Type)))
                return InitializationReject("class-path/ambiguous-normal-join", block: ready);
            preservedExit = last;
        }
        return true;
    }

    private bool InitializationTryGate(Block guard, Block gate, Block ready, out Block body, out int region)
    {
        body = null!; region = -1;
        if (gate.Start != gate.End || gate.Phis.Count != 0 || gate.Succs.Count != 2 ||
            gate.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || !Function.IsTryEntry(branch.In[0]) ||
            branch.In[0].Aux is not int r || (uint)r >= (uint)_fn.TryRegions.Count ||
            _fn.TryRegions[r].Index != r || _fn.TryRegions[r].Outer != gate.Scope || gate.Scope != guard.Scope ||
            ready.Scope != guard.Scope || ReferenceEquals(gate.Succs[0], gate.Succs[1]) ||
            gate.Nodes.Any(node => !node.Dead && node.IsEffect && !node.IsTerminator))
            return InitializationReject("class-path/invalid-try-gate", block: gate);
        Block handler = gate.Succs[0], entry = gate.Succs[1];
        if (handler.Scope != 2 * r + 1 || entry.Scope != 2 * r || handler.Preds.Count != 1 || entry.Preds.Count != 1 ||
            !ReferenceEquals(handler.Preds[0], gate) || !ReferenceEquals(entry.Preds[0], gate))
            return InitializationReject("class-path/invalid-try-entry", block: gate);
        body = entry; region = r;
        return true;
    }

    private bool InitializedPrivateStackRead(Node load, Block guard)
    {
        int width = load.Type.Bytes();
        if (load.Op != Op.Load || load.In.Length != 1 || width is not (1 or 2 or 4 or 8) ||
            !InitializationStackOffset(load.In[0], out long start) || start >= 0 || start + width > 0)
            return InitializationReject("stack-read/unproved-private-range", load);
        Cfg cfg = _initializationCfg ??= new Cfg(_fn);
        if (!cfg.IsReachable(guard)) return InitializationReject("stack-read/unreachable-guard", load, guard);
        // A complete explicit store dominating the guard proves these private frame bytes are mapped.
        // This does not forward the stored value or assume it is unchanged. Only the non-observable
        // reload is admitted to an otherwise proved initializer path; ordinary stores/calls still fail.
        foreach (Block block in _fn.Blocks)
        {
            if (!cfg.Dominates(block, guard)) continue;
            foreach (Node store in block.Nodes)
            {
                if (store.Dead || store.Op != Op.Store || store.In.Length != 2 || store.Aux is HandlerSave ||
                    !InitializationStackOffset(store.In[0], out long from)) continue;
                int stored = store.In[1].Type.Bytes();
                if (stored is not (1 or 2 or 4 or 8) || from >= 0 || from + stored > 0) continue;
                if (from <= start && start + width <= from + stored) return true;
            }
        }
        return InitializationReject($"stack-read/no-dominating-cover start={start} width={width}", load, guard);
    }

    private bool InitializationStackOffset(Node address, out long offset)
    {
        offset = 0;
        if (!_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp)) return false;
        for (int depth = 0; depth < 8; depth++)
        {
            address = Resolve(address);
            if (ReferenceEquals(address, sp)) return offset is > -0x4000000 and < 0;
            if (address.Op is not (Op.Add or Op.Sub) || address.In.Length != 2 || !address.In[1].IsConst) return false;
            long part = IrBuilder.SImm(address.In[1]);
            if (part is < -0x4000000 or > 0x4000000) return false;
            offset += address.Op == Op.Add ? part : -part;
            address = address.In[0];
        }
        return false;
    }

    // A direct self phi preserves a constant supplied on a real incoming edge. Arithmetic through a cycle,
    // unequal entries, unknown leaves and mutually recursive phis are deliberately not proved here.
    private bool InvariantInteger(Node value, out ulong result) => InvariantInteger(value, 0, [], out result);

    private bool InvariantInteger(Node value, int depth, HashSet<Node> open, out ulong result)
    {
        result = 0;
        value = Resolve(value);
        if (!value.Type.IsInt() || depth > 24) return false;
        if (value.IsConst) { result = value.UImm; return true; }
        if (!open.Add(value)) return false;
        try
        {
            if (value.Op == Op.Phi && value.Block is { } block && value.In.Length == block.Preds.Count && value.In.Length is >= 2 and <= 16)
            {
                bool seeded = false;
                foreach (Node input in value.In)
                {
                    Node entry = Resolve(input);
                    if (ReferenceEquals(entry, value)) continue;
                    if (entry.Type != value.Type || !InvariantInteger(entry, depth + 1, open, out ulong incoming)) return false;
                    if (seeded && result != incoming) return false;
                    result = incoming; seeded = true;
                }
                return seeded;
            }
            if (value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1 &&
                InvariantInteger(value.In[0], depth + 1, open, out ulong narrow))
            {
                int bits = value.In[0].Type.Bits();
                if (value.Op == Op.SExt && bits > 0 && bits < 64 && (narrow & (1UL << (bits - 1))) != 0)
                    narrow |= ~value.In[0].Type.Mask();
                result = narrow & value.Type.Mask();
                return true;
            }
            if (value.Op == Op.Add && value.In.Length == 2 &&
                InvariantInteger(value.In[0], depth + 1, open, out ulong left) &&
                InvariantInteger(value.In[1], depth + 1, open, out ulong right))
            {
                result = unchecked(left + right) & value.Type.Mask();
                return true;
            }
            if (value.Op == Op.Load && value.In.Length == 1 && value.Type.Bytes() is 1 or 2 or 4 or 8 &&
                InvariantInteger(value.In[0], depth + 1, open, out ulong address))
            {
                NativeImage image = program.Model.Image;
                int bytes = value.Type.Bytes();
                if (image.SectionAt(address) is not { IsExecutable: false } section || !image.IsMapped(address, bytes) ||
                    section.End - address < (ulong)bytes || section.IsWritable && !image.IsReadOnlyAfterLoad(address)) return false;
                result = bytes switch { 1 => image.U8(address), 2 => image.U16(address), 4 => image.U32(address), _ => image.U64(address) };
                return true;
            }
            return false;
        }
        finally { open.Remove(value); }
    }

    private HashSet<ulong>? _metadataInitializerCores;

    private bool IsMetadataInitializer(Node call)
    {
        if (call.Op != Op.Call || call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            IntArg(call, 0) is not { } argument || !InvariantInteger(argument, out ulong slot) || !IsMetadataSlot(slot)) return false;
        if (HelperOf(call) is HelperKind.MetadataInit or HelperKind.MetadataInitInline) return true;
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return false;
        _metadataInitializerCores ??= MetadataInitializerCores();
        if (_metadataInitializerCores.Contains(info.Target)) return true;
        return image.SectionAt(info.Target) is { IsExecutable: true } && image.TrySpan(info.Target, 4, out _) &&
            TryBranchTarget(image.U32(info.Target), info.Target, link: false, out ulong target) &&
            _metadataInitializerCores.Contains(target);
    }

    private HashSet<ulong> MetadataInitializerCores()
    {
        var cores = new HashSet<ulong>();
        NativeImage image = program.Model.Image;
        foreach (var (address, helper) in program.Helpers.ByAddress)
        {
            if (helper.Kind != HelperKind.MetadataInit || helper.IntArgs != 1 || helper.NoReturn || !image.TrySpan(address, 20, out _)) continue;
            // A trusted one-argument metadata wrapper: save LR; BL core; DMB ISH; restore LR; RET.
            // x0 and the core's result pass through unchanged. A tail branch to that exact core is the
            // same initializer without the wrapper's barrier, not an arbitrary call handed a pointer.
            if (image.U32(address) == 0xF81F0FFE && TryBranchTarget(image.U32(address + 4), address + 4, link: true, out ulong core) &&
                image.U32(address + 8) == 0xD5033BBF && image.U32(address + 12) == 0xF84107FE && image.U32(address + 16) == 0xD65F03C0)
                cores.Add(core);
        }
        return cores;
    }

    private static bool TryBranchTarget(uint word, ulong address, bool link, out ulong target)
    {
        target = 0;
        if ((word & 0xFC000000U) != (link ? 0x94000000U : 0x14000000U)) return false;
        long displacement = ((long)(int)(word << 6) >> 6) << 2;
        target = unchecked((ulong)((long)address + displacement));
        return true;
    }
}
