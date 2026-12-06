using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    private readonly Dictionary<(int Region, int Register), ExceptionScalarState> _exceptionScalarStates = [];
    private readonly Dictionary<ulong, List<(ExceptionScalarState State, ScalarEdgeValue Value)>> _exceptionScalarCalls = [];
    private readonly record struct ScalarEdgeValue(int Register, uint Constant)
    {
        internal static ScalarEdgeValue FromRegister(int register) => new(register, 0);
        internal static ScalarEdgeValue FromConstant(uint value) => new(-1, value);
    }

    private void PlanExceptionScalarStates(int region, IEnumerable<int> lost,
        ItaniumExceptionTable table, List<ulong> pads, int[] regionOfPad, int[] primary,
        List<HashSet<Block>> reach, Dictionary<Block, A64Block> rawOf,
        Dictionary<ulong, Block> blockAt, Dictionary<Block, int> handlerOf,
        HashSet<Block> dropped, Func<ulong, int> regionOfCall)
    {
        if (_fn.Problems.Count != 0 || region < 0 || region >= primary.Length) return;
        Block primaryBlock = blockAt[pads[primary[region]]];
        HashSet<Block> main = reach[primary[region]];
        var instructions = rawOf.Where(pair => !dropped.Contains(pair.Key))
            .SelectMany(pair => pair.Value.Instructions.Select(instruction => (Block: pair.Key, Instruction: instruction)))
            .GroupBy(pair => pair.Instruction.Address).ToArray();
        if (instructions.Any(group => group.Count() != 1)) return;
        var at = instructions.ToDictionary(group => group.Key, group => group.Single());
        CallSite[] originalSites = table.CallSites.ToArray();
        var words = rawOf.Values.SelectMany(raw => raw.Instructions).GroupBy(i => i.Address)
            .Select(group => group.First()).Select(i => (i.Address, i.Word)).ToArray();
        if (words.Length == 0 || words.Length > 32768) return;
        Function owner = _fn;
        ulong functionAddress = owner.Address, functionEnd = owner.End,
            functionLimit = _ctx.NextFunctionStart(_fn.Address);

        int Owner(int scope)
        {
            var seen = new HashSet<int>();
            while (scope >= 0 && seen.Add(scope) && (scope >> 1) < _fn.TryRegions.Count)
            {
                if ((scope & 1) == 0) return scope >> 1;
                scope = _fn.TryRegions[scope >> 1].Outer;
            }
            return -1;
        }

        bool NativeCurrent() => owner.Address == functionAddress && owner.End == functionEnd &&
            _ctx.NextFunctionStart(functionAddress) == functionLimit && table.CallSites.SequenceEqual(originalSites) &&
            words.All(word => _image.IsMapped(word.Address, 4) && _image.U32(word.Address) == word.Word);

        foreach (int register in lost.Where(r => r is >= 19 and <= 28))
        {
            // Re-entering through the primary prefix must not overwrite the value
            // we reconstruct at its landing. A different primary register setup
            // is not a permission to reuse a secondary pad's last value.
            if (main.Any(block => rawOf[block].Instructions.Any(i => A64Cfg.Writes(i, (byte)register))) ||
                !OnlyLowWordReads(primaryBlock, register, table, rawOf, blockAt)) continue;
            var captures = new Dictionary<ulong, ScalarEdgeValue>();
            bool valid = true;
            foreach (CallSite site in originalSites)
            {
                int padIndex = pads.IndexOf(CanonicalPad(site.LandingPad));
                if (!site.Catches || padIndex < 0 || regionOfPad[padIndex] != region) continue;
                var calls = at.Values.Where(pair => pair.Instruction.IsCall &&
                    pair.Instruction.Address >= site.Start && pair.Instruction.Address < site.End).ToArray();
                if (calls.Length == 0) continue;
                if (!blockAt.TryGetValue(site.LandingPad, out Block? pad) ||
                    !ScalarPrefixValue(pad, main, register, site.Filter, rawOf, out ScalarEdgeValue value))
                { valid = false; break; }
                foreach (var (block, instruction) in calls)
                {
                    int scope = handlerOf.TryGetValue(block, out int handler) ? 2 * handler + 1 : block.Scope;
                    if (IsUnwindCall(instruction) || regionOfCall(instruction.Address) != region || Owner(scope) != region ||
                        originalSites.Count(s => instruction.Address >= s.Start && instruction.Address < s.End) != 1 ||
                        !captures.TryAdd(instruction.Address, value)) { valid = false; break; }
                }
                if (!valid) break;
            }
            if (!valid || captures.Count == 0 || captures.Count > 512 ||
                at.Values.Any(pair => pair.Instruction.IsCall && !IsUnwindCall(pair.Instruction) &&
                    regionOfCall(pair.Instruction.Address) == region && !captures.ContainsKey(pair.Instruction.Address))) continue;
            var state = new ExceptionScalarState(_fn, region, register, captures.Keys, NativeCurrent);
            _exceptionScalarStates.Add((region, register), state);
            foreach (var (pc, value) in captures)
            {
                if (!_exceptionScalarCalls.TryGetValue(pc, out var list)) _exceptionScalarCalls[pc] = list = [];
                list.Add((state, value));
            }
            ObserveExceptionPlan("exception-scalar-state-planned", () => new {
                region, register, width = 32, primary = $"0x{primaryBlock.Start:X}",
                captures = captures.OrderBy(pair => pair.Key).Select(pair => new {
                    pc = $"0x{pair.Key:X}", source_register = pair.Value.Register,
                    constant = pair.Value.Register < 0 ? (uint?)pair.Value.Constant : null
                }).ToArray(), physical_frame_slot = false
            });
        }
    }

    private static bool ScalarPrefixValue(Block pad, HashSet<Block> main, int register,
        long selector, Dictionary<Block, A64Block> rawOf, out ScalarEdgeValue result)
    {
        var values = new ScalarEdgeValue?[31];
        for (int r = 19; r <= 29; r++) values[r] = ScalarEdgeValue.FromRegister(r);
        values[1] = ScalarEdgeValue.FromConstant((uint)selector);
        ScalarEdgeValue? Source(byte r) => r == A64Instruction.Zr ? ScalarEdgeValue.FromConstant(0)
            : r < 31 ? values[r] : null;
        var seen = new HashSet<Block>();
        Block block = pad;
        while (!main.Contains(block))
        {
            if (!seen.Add(block) || seen.Count > 64 || !rawOf.TryGetValue(block, out A64Block? raw) ||
                block.Succs.Count != 1) { result = default; return false; }
            foreach (A64Instruction i in raw.Instructions)
            {
                if (i.Op is A64Op.Nop or A64Op.B) continue;
                if (i.Rd >= 31 || i.SetFlags) { result = default; return false; }
                if (i.Op == A64Op.Orr && i.Rn == A64Instruction.Zr && i.Amount == 0)
                    values[i.Rd] = Source(i.Rm);
                else if (i.Op == A64Op.AddImm && i.Imm == 0)
                    values[i.Rd] = Source(i.Rn);
                else if (i.Op == A64Op.MovZ)
                    values[i.Rd] = ScalarEdgeValue.FromConstant(unchecked((uint)(i.Imm << i.Amount)));
                else { result = default; return false; }
            }
            block = block.Succs[0];
        }
        if (values[register] is not { } value) { result = default; return false; }
        result = value;
        return true;
    }

    // This walks ordinary successors and original catching LSDA edges. An
    // unmodelled cleanup-only root cannot return into this retained graph: the
    // full native-root preflight was required before PlanRegions. This width
    // proof grants no extra permission to delete or execute a cleanup prefix.
    private static bool OnlyLowWordReads(Block entry, int register, ItaniumExceptionTable table,
        Dictionary<Block, A64Block> rawOf, Dictionary<ulong, Block> blockAt)
    {
        var seen = new HashSet<Block>();
        var pending = new Stack<Block>();
        pending.Push(entry);
        bool used = false;
        while (pending.TryPop(out Block? block))
        {
            if (!seen.Add(block)) continue;
            if (seen.Count > 4096 || !rawOf.TryGetValue(block, out A64Block? raw)) return false;
            bool killed = false;
            foreach (A64Instruction i in raw.Instructions)
            {
                if (!ScalarRegisterUse(i, (byte)register, out int readWidth, out bool writes) || readWidth > 32) return false;
                used |= readWidth != 0;
                if (writes) { killed = true; break; }
                if (!i.IsCall) continue;
                CallSite[] sites = table.CallSites.Where(site => i.Address >= site.Start && i.Address < site.End).ToArray();
                if (sites.Length > 1) return false;
                if (sites.Length == 1 && sites[0].Catches)
                {
                    if (!blockAt.TryGetValue(sites[0].LandingPad, out Block? landing)) return false;
                    pending.Push(landing);
                }
            }
            if (!killed) foreach (Block successor in block.Succs) pending.Push(successor);
        }
        return used;
    }

    private static bool ScalarRegisterUse(in A64Instruction i, byte register,
        out int readWidth, out bool writes)
    {
        readWidth = 0; writes = false;
        int width = i.Is64 ? 64 : 32;
        switch (i.Op)
        {
            case A64Op.Nop or A64Op.B or A64Op.BCond or A64Op.Bl or A64Op.Brk or A64Op.Udf or A64Op.Hlt:
                return true;
            case A64Op.Br or A64Op.Blr or A64Op.Ret:
                readWidth = i.Rn == register ? 64 : 0; return true;
            case A64Op.Cbz or A64Op.Cbnz:
                readWidth = i.Rd == register ? width : 0; return true;
            case A64Op.Tbz or A64Op.Tbnz:
                readWidth = i.Rd == register ? i.Imm < 32 ? 32 : 64 : 0; return true;
            case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN:
                writes = i.Rd == register; return true;
            case A64Op.MovK:
                readWidth = i.Rd == register ? width : 0; writes = i.Rd == register; return true;
            case A64Op.LdrLit:
                writes = !i.Vector && i.Rd == register; return true;
            case A64Op.Ldr or A64Op.Ldp or A64Op.Str or A64Op.Stp:
            {
                if (i.Rn == register) readWidth = 64;
                if (i.Mode == A64Mode.RegOffset && i.Rm == register)
                    readWidth = Math.Max(readWidth, i.Extend is A64Extend.Uxtw or A64Extend.Sxtw ? 32 : 64);
                if (!i.Vector)
                {
                    if (i.Op is A64Op.Str or A64Op.Stp && (i.Rd == register || i.Op == A64Op.Stp && i.Ra == register))
                        readWidth = Math.Max(readWidth, i.Size <= 4 ? 32 : 64);
                    if (i.Op is A64Op.Ldr or A64Op.Ldp && (i.Rd == register || i.Op == A64Op.Ldp && i.Ra == register)) writes = true;
                }
                writes |= i.Mode is A64Mode.PreIndex or A64Mode.PostIndex && i.Rn == register;
                return true;
            }
            case A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm:
                readWidth = i.Rn == register ? width : 0; writes = i.Rd == register; return true;
            case A64Op.AddExt or A64Op.SubExt:
                if (i.Rn == register) readWidth = width;
                if (i.Rm == register) readWidth = Math.Max(readWidth,
                    i.Extend is A64Extend.Uxtb or A64Extend.Uxth or A64Extend.Uxtw or A64Extend.Sxtb or A64Extend.Sxth or A64Extend.Sxtw ? 32 : 64);
                writes = i.Rd == register; return true;
            case A64Op.AddReg or A64Op.SubReg or A64Op.And or A64Op.Bic or A64Op.Orr or A64Op.Orn or A64Op.Eor or A64Op.Eon:
            case A64Op.Adc or A64Op.Sbc or A64Op.Lslv or A64Op.Lsrv or A64Op.Asrv or A64Op.Rorv:
            case A64Op.Udiv or A64Op.Sdiv or A64Op.Csel or A64Op.Csinc or A64Op.Csinv or A64Op.Csneg:
                readWidth = i.Rn == register || i.Rm == register ? width : 0; writes = i.Rd == register; return true;
            case A64Op.Sbfm or A64Op.Ubfm:
                readWidth = i.Rn == register ? width : 0; writes = i.Rd == register; return true;
            default:
                // In particular do not use the generic Writes helper to infer
                // that CAS/CASP/LDXP's extra destinations preserve this value.
                return false;
        }
    }

    private List<(ExceptionScalarState State, Node Store)> CaptureExceptionScalars(in A64Instruction instruction)
    {
        var captures = new List<(ExceptionScalarState, Node)>();
        if (!_exceptionScalarCalls.TryGetValue(instruction.Address, out var planned)) return captures;
        foreach (var (state, value) in planned)
        {
            Node scalar = value.Register < 0 ? C(VT.I32, value.Constant) : R((byte)value.Register, false);
            captures.Add((state, _b.Store(state.Address, scalar)));
        }
        return captures;
    }

    private bool ReadExceptionScalar(int region, int register)
    {
        if (!_exceptionScalarStates.TryGetValue((region, register), out ExceptionScalarState? state)) return false;
        Node read = _b.Load(state.Address, VT.I32);
        state.RecordRead(read);
        SetVar(register, _b.ZExt(read, VT.I64));
        return true;
    }
}
