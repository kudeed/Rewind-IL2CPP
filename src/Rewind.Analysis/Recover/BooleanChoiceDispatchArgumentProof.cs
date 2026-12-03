using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

// An exact native W-register choice of 0 or 1 already is a canonical Boolean.
// Keep its Int32 phi, both predecessor effects and the original argument copy.
// This is a fresh proof at the use site, not a cached or annotation-only witness.
internal static class BooleanChoiceDispatchArgumentProof
{
    internal static Node? Origin(Function function, MethodDef caller, NativeImage image, RuntimeHelpers helpers, Node call, Node physical)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            !ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            caller.Address == 0 || caller.Address != function.Address || function.End <= function.Address ||
            (function.Address & 3) != 0 || (function.End & 3) != 0 ||
            function.Blocks.Count is 0 or > 512 || function.Blocks.Distinct().Count() != function.Blocks.Count ||
            function.Blocks.Sum(b => b.Nodes.Count + b.Phis.Count) > 65536 ||
            function.Blocks.Sum(b => b.Preds.Count + b.Succs.Count) > 4096 ||
            call is not { Op: Op.Call, Dead: false, Block: { } callBlock,
                Aux: CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } info } ||
            info.Slots.Count != call.In.Length || !callBlock.Nodes.Contains(call) ||
            physical is not { Op: Op.ZExt, Type: VT.I64, Dead: false, Imm: 0, Aux: null, In.Length: 1 } ||
            !ReferenceEquals(physical.Block, callBlock) || !callBlock.Nodes.Contains(physical) ||
            callBlock.Nodes.IndexOf(physical) >= callBlock.Nodes.IndexOf(call) ||
            physical.In[0] is not { Op: Op.Phi, Type: VT.I32, Dead: false, Imm: 0, Aux: null, In.Length: 2,
                Block: { Preds.Count: 2 } header } phi || !header.Phis.Contains(phi) ||
            header.Preds.Distinct().Count() != 2 || header.Start == function.Address ||
            !Scope(function, header.Scope) || callBlock.Scope != header.Scope ||
            !Constant(phi.In[0], out int first) || !Constant(phi.In[1], out int second) || first == second)
            return null;
        int position = -1;
        for (int i = 0; i < call.In.Length; i++)
            if (ReferenceEquals(call.In[i], physical))
            {
                if (position >= 0 || info.Slots[i] is not { Kind: ArgSlotKind.IntReg, Index: >= 1 and <= 7 }) return null;
                position = info.Slots[i].Index;
            }
        if (position < 0 || physical.Addr + 4 != call.Addr ||
            !Executable(image, physical.Addr, function) || !Executable(image, call.Addr, function)) return null;
        uint copy = image.U32(physical.Addr);
        int source = (int)((copy >> 16) & 31);
        if (source is < 19 or > 28 || copy != (0x2A0003E0u | (uint)(source << 16) | (uint)position) ||
            A64Decoder.Decode(image.U32(call.Addr), call.Addr).Op != A64Op.Blr) return null;

        var blocks = function.Blocks.ToHashSet();
        if (!blocks.Contains(header) || !blocks.Contains(callBlock) ||
            function.Blocks.Any(b => b.Preds.Distinct().Count() != b.Preds.Count ||
                b.Succs.Distinct().Count() != b.Succs.Count ||
                b.Preds.Any(p => !blocks.Contains(p) || !p.Succs.Contains(b)) ||
                b.Succs.Any(s => !blocks.Contains(s) || !s.Preds.Contains(b)))) return null;
        var cfg = new Cfg(function);
        if (!cfg.IsReachable(header) || !cfg.IsReachable(callBlock) || !cfg.Dominates(header, callBlock)) return null;
        for (int i = 0; i < 2; i++)
        {
            Block predecessor = header.Preds[i];
            if (ReferenceEquals(predecessor, header) || predecessor.Scope != header.Scope ||
                predecessor.Succs.Count != 1 || !ReferenceEquals(predecessor.Succs[0], header) ||
                !cfg.IsReachable(predecessor) || cfg.Dominates(header, predecessor) ||
                !Seed(image, function, predecessor, header, source, i == 0 ? first : second)) return null;
        }

        // Collect every real incoming path from the merge to this use, including
        // the interface-search loop. BL is admitted only with an existing explicit
        // normal runtime ABI or complete physical clobber contract. Unknown
        // outlined/private callees are never assumed to preserve this register.
        var corridor = new HashSet<Block>();
        var pending = new Stack<Block>(); pending.Push(callBlock);
        while (pending.TryPop(out Block? block))
        {
            if (!corridor.Add(block)) continue;
            if (corridor.Count > 16 || block.Scope != header.Scope || !cfg.Dominates(header, block)) return null;
            if (ReferenceEquals(block, header)) continue;
            if (block.Preds.Count == 0) return null;
            foreach (Block predecessor in block.Preds) pending.Push(predecessor);
        }
        if (!corridor.Contains(header)) return null;
        int budget = 256;
        foreach (Block block in corridor)
        {
            ulong end = ReferenceEquals(block, callBlock) ? call.Addr + 4 : block.End;
            if (block.Start % 4 != 0 || end % 4 != 0 || end <= block.Start || end > block.End ||
                end - block.Start > 1024 ||
                function.Blocks.Any(other => !ReferenceEquals(other, block) && other.Start > block.Start && other.Start < end))
                return null;
            for (ulong pc = block.Start; pc < end; pc += 4)
            {
                if (--budget < 0 || !Executable(image, pc, function)) return null;
                A64Instruction instruction = A64Decoder.Decode(image.U32(pc), pc);
                if (!Preserves(instruction, source, pc == call.Addr) ||
                    instruction.Op == A64Op.Bl && !PreservesHelper(helpers, instruction.Target, source) ||
                    !Transfer(block, pc, end, instruction, physical.Addr, call.Addr)) return null;
            }
        }
        return IncomingEdges(image, function, corridor, header.Preds, callBlock, physical.Addr, call.Addr) ? phi : null;
    }

    private static bool DirectBranch(A64Instruction instruction) => instruction.Op is
        A64Op.B or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz;

    private static bool Transfer(Block block, ulong pc, ulong end, A64Instruction instruction,
        ulong copyPc, ulong callPc)
    {
        if (pc == callPc) return instruction.Op == A64Op.Blr;
        if (DirectBranch(instruction))
        {
            ulong target = instruction.Target;
            if ((target & 3) != 0 || target == callPc) return false; // cannot bypass the W copy
            bool interior = target > block.Start && target < end;
            if (interior)
            {
                // Removed inline guards can branch forward inside one merged block;
                // every word of that interval is scanned and cannot rewrite the choice.
                if (target <= pc || target > copyPc && copyPc >= block.Start && copyPc < end) return false;
            }
            else if (pc + 4 != end || !block.Succs.Any(s => s.Start == target)) return false;
            if (pc + 4 == end)
            {
                if (instruction.Op == A64Op.B)
                    return block.Succs.Count == 1 && block.Succs[0].Start == target;
                return block.Succs.Count == 2 && target != end &&
                    block.Succs.Any(s => s.Start == target) && block.Succs.Any(s => s.Start == end);
            }
            return true;
        }
        return pc + 4 != end || block.Succs.Count == 1 && block.Succs[0].Start == end;
    }

    private static bool IncomingEdges(NativeImage image, Function function, HashSet<Block> corridor,
        IEnumerable<Block> seeds, Block callBlock, ulong copyPc, ulong callPc)
    {
        // Also reject a current direct branch from outside the scanned corridor
        // which enters it through an unrecorded edge or in the middle of a block.
        // Include both seed blocks: jumping past a MOV must not enter the merge.
        var entrances = corridor.Concat(seeds).ToHashSet();
        ulong size = function.End - function.Address;
        if (size > 65536 || (size & 3) != 0 ||
            !image.TrySpan(function.Address, checked((int)size), out _)) return false;
        for (ulong pc = function.Address; pc < function.End; pc += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(image.U32(pc), pc);
            if (!DirectBranch(instruction)) continue;
            ulong target = instruction.Target;
            Block[] destinations = entrances.Where(b => target >= b.Start &&
                target < (ReferenceEquals(b, callBlock) ? callPc + 4 : b.End)).ToArray();
            if (destinations.Length == 0) continue;
            if (destinations.Length != 1 || target == callPc) return false;
            Block destination = destinations[0];
            Block[] origins = function.Blocks.Where(b => pc >= b.Start && pc < b.End).ToArray();
            if (origins.Length != 1) return false;
            Block origin = origins[0];
            if (ReferenceEquals(origin, destination))
            {
                if (target == origin.Start)
                { if (!origin.Succs.Contains(origin)) return false; }
                else if (target <= pc || ReferenceEquals(origin, callBlock) && target > copyPc) return false;
            }
            else if (target != destination.Start || !origin.Succs.Contains(destination) ||
                !destination.Preds.Contains(origin)) return false;
        }
        foreach (Block entrance in entrances)
        {
            if (entrance.Start < function.Address + 4) return false;
            ulong preceding = entrance.Start - 4;
            A64Instruction instruction = A64Decoder.Decode(image.U32(preceding), preceding);
            if (instruction.Op is A64Op.B or A64Op.Br or A64Op.Ret) continue;
            // A current instruction which can fall through must have the same
            // recorded edge; in particular a stale B->NOP cannot add an entry.
            Block[] origins = function.Blocks.Where(b => preceding >= b.Start && preceding < b.End).ToArray();
            if (origins.Length != 1 || origins[0].End != entrance.Start ||
                !origins[0].Succs.Contains(entrance) || !entrance.Preds.Contains(origins[0])) return false;
        }
        return true;
    }

    private static bool Constant(Node node, out int value)
    {
        value = (int)node.Imm;
        return node is { Op: Op.Const, Type: VT.I32, Dead: false, Aux: null, In.Length: 0 } && node.UImm <= 1;
    }

    private static bool Seed(NativeImage image, Function function, Block predecessor, Block header, int register, int value)
    {
        if (predecessor.End <= predecessor.Start || predecessor.End - predecessor.Start is not (4 or 8) ||
            predecessor.Nodes.Count(n => !n.Dead) != 1 || predecessor.Terminator is not
                { Op: Op.Jump, Type: VT.None, Dead: false, Aux: null, In.Length: 0 } jump ||
            !ReferenceEquals(jump.Block, predecessor) || !Executable(image, predecessor.Start, function)) return false;
        uint seed = image.U32(predecessor.Start);
        if (seed != (0x52800000u | (uint)(value << 5) | (uint)register) &&
            !(value == 0 && seed == (0x2A1F03E0u | (uint)register))) return false;
        if (predecessor.End - predecessor.Start == 4)
            return predecessor.End == header.Start && jump.Addr == predecessor.Start;
        ulong branch = predecessor.Start + 4;
        return jump.Addr == branch && Executable(image, branch, function) &&
            A64Decoder.Decode(image.U32(branch), branch) is { Op: A64Op.B, Target: var target } && target == header.Start;
    }

    private static bool Preserves(A64Instruction instruction, int register, bool invocation)
    {
        // Conservative even for read-only Rd/Ra fields: no unknown opcode,
        // writeback, partial register update or intervening indirect transfer.
        if (instruction.Rd == register || instruction.Ra == register ||
            instruction.Rn == register && instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex) return false;
        return instruction.Op switch
        {
            A64Op.Blr => invocation,
            A64Op.Nop or A64Op.Adr or A64Op.Adrp or A64Op.AddImm or A64Op.SubImm or
            A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt or
            A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm or A64Op.MovZ or A64Op.MovN or A64Op.MovK or
            A64Op.And or A64Op.Bic or A64Op.Orr or A64Op.Orn or A64Op.Eor or A64Op.Eon or
            A64Op.Ubfm or A64Op.Sbfm or A64Op.Bfm or A64Op.Extr or
            A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp or A64Op.LdrLit or
            A64Op.B or A64Op.Bl or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz => true,
            _ => false
        };
    }

    private static bool PreservesHelper(RuntimeHelpers helpers, ulong target, int register)
    {
        HelperInfo? helper = helpers.At(target);
        if (helper is not { FloatArgs: 0, NoReturn: false, BufferFirst: false } ||
            helper.Arm64Clobbers is { } physical && (physical.IntegerRegisters & (1u << register)) != 0) return false;
        // These are full, registered runtime/API shapes, not guessed private-call ABIs.
        // Mark-only barriers use their separately proved complete physical writes.
        return helper switch
        {
            { Kind: HelperKind.InterfaceInvokeDataEntry, IntArgs: 3, ReturnsValue: true } => true,
            { Kind: HelperKind.ClassInit or HelperKind.RuntimeClassConstructor, IntArgs: 1, ReturnsValue: false } => true,
            { Kind: HelperKind.ClassInitSlow, IntArgs: 1, ReturnsValue: true } => true,
            { Kind: HelperKind.WriteBarrier, IntArgs: 1, ReturnsValue: false, ManagedStoreBarrierOnly: true,
                Arm64Clobbers: { } clobbers } => (clobbers.IntegerRegisters & (1u << register)) == 0,
            _ => false
        };
    }

    private static bool Executable(NativeImage image, ulong pc, Function function) =>
        (pc & 3) == 0 && pc >= function.Address && pc < function.End && function.End - pc >= 4 &&
        image.IsMapped(pc, 4) && image.SectionAt(pc) is { IsExecutable: true } section && pc + 4 <= section.End;

    private static bool Scope(Function function, int scope)
    {
        var seen = new HashSet<int>();
        while (scope >= 0)
        {
            if (seen.Count >= 32 || !seen.Add(scope) || scope / 2 >= function.TryRegions.Count) return false;
            scope = function.TryRegions[scope / 2].Outer;
        }
        return scope == -1;
    }
}

public sealed partial class HirBuilder
{
    private readonly Dictionary<(Node Call, Node Physical), HLocal> _booleanChoiceDispatchLocals = [];

    private bool BooleanChoiceDispatchArgument(Node physical, TypeSig expected)
    {
        if (_node is not { } call || BooleanChoiceDispatchLocal(physical, expected) is not { } local) return false;
        Node phi = physical.In[0];
        if (local.Type == null)
        {
            // Rebuild through the existing canonical Int32 refinement protocol.
            // Do not relabel the variable Boolean or mutate a live expression.
            if (_knownPhiTypes?.ContainsKey(phi) == true ||
                PhiTypes.TryGetValue(phi, out TypeSig? pending) && !ReferenceEquals(pending, _int)) return false;
            PhiTypes[phi] = _int;
            PhiTypesRefined = true;
            return false;
        }
        _booleanChoiceDispatchLocals[(call, physical)] = local;
        return true;
    }

    // Only an argument accepted at this exact invocation may use the HIR local.
    // Recheck the complete current native/CFG proof and local identity at consumption;
    // a later argument/call or a changed source cannot borrow an earlier acceptance.
    private HExpr? BooleanChoiceDispatchValue(Node physical, TypeSig expected)
    {
        if (!ReferenceEquals(expected, _bool) || _node == null ||
            !_booleanChoiceDispatchLocals.TryGetValue((_node, physical), out HLocal? original) ||
            !ReferenceEquals(original.Type, _int) ||
            BooleanChoiceDispatchLocal(physical, expected) is not { } current ||
            !ReferenceEquals(current, original)) return null;
        // Both native choices are canonical 0/1 and the original local is Int32.
        // ValueFor's general byte truncation would allocate an unattached scratch
        // MIR node and invalidate earlier interface epochs through Function.NextId.
        // Keep all epochs strict and express this already-proved value in HIR only.
        return Coerce(original, expected);
    }

    private HLocal? BooleanChoiceDispatchLocal(Node physical, TypeSig expected)
    {
        if (!_building || _peeking != 0 || !ReferenceEquals(expected, _bool) ||
            !ReferenceEquals(_h.Method, _method) || !ReferenceEquals(_l.Method, _method) || !ReferenceEquals(_l.Function, _fn) ||
            _node is not { Op: Op.Call } call ||
            !_m.MethodsByAddress.TryGetValue(_fn.Address, out var callers) || callers.Count != 1 ||
            !ReferenceEquals(callers[0], _method) ||
            BooleanChoiceDispatchArgumentProof.Origin(_fn, _method, _m.Image, _p.Helpers, call, physical) is not { } phi ||
            !_phiVar.TryGetValue(phi, out HVar? variable) || variable.AddressTaken ||
            !ReferenceEquals(variable.Type, _int) || !_h.Locals.Contains(variable) ||
            !_phiOfVar.TryGetValue(variable, out Node? origin) || !ReferenceEquals(origin, phi) ||
            !_sem.TryGetValue(phi, out Sem? meaning) || meaning is not SVal { Expr: HLocal local } ||
            !ReferenceEquals(local.Variable, variable) || local.Type != null && !ReferenceEquals(local.Type, _int) ||
            !BooleanChoicePhysicalSnapshot(physical, variable))
            return null;
        return local;
    }

    private bool BooleanChoicePhysicalSnapshot(Node physical, HVar variable)
    {
        if (_materialize.Contains(physical) || _lookedAt.ContainsKey(physical)) return false;
        if (!_sem.TryGetValue(physical, out Sem? current)) return true;
        return current is SVal { Expr: HConv { Kind: HConvKind.U8, Operand: HLocal operand } conversion } &&
            ReferenceEquals(conversion.Type, _ulong) && ReferenceEquals(operand.Variable, variable) &&
            (operand.Type == null || ReferenceEquals(operand.Type, _int));
    }
}
