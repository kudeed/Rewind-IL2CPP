using System.Collections.Frozen;
using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private sealed class UnityRegistryNodeAnswers
    {
        internal readonly Dictionary<(ulong Register, ulong Unregister), FrozenSet<ulong>?> Values = [];
    }
    private static readonly ConditionalWeakTable<ElfImage, UnityRegistryNodeAnswers> UnityRegistryNodes = new();

    // This is only a source/cardinality proof. It does not assert an allocator contract, successful
    // allocation, or that a callback can be removed. The caller checks the actual registry bodies
    // and asks the independently bound manager domain about the resulting buffer size/labels.
    private static bool UnityTlsRegistryNodeSources(ElfImage image, ulong register, ulong unregister,
        out FrozenSet<ulong> nodes)
    {
        var answers = UnityRegistryNodes.GetValue(image, _ => new()).Values;
        lock (answers)
        {
            if (!answers.TryGetValue((register, unregister), out var result))
            {
                result = new UnityRegistrySourceAnalysis(image, register, unregister).Run();
                answers[(register, unregister)] = result;
            }
            nodes = result ?? Array.Empty<ulong>().ToFrozenSet();
            return result != null;
        }
    }

    private sealed partial class UnityRegistrySourceAnalysis(ElfImage image, ulong register, ulong unregister)
    {
        private const int MaxFunctionBytes = 131072;
        private const int MaxNodes = 16384;
        private IReadOnlyDictionary<ulong, FrozenSet<ulong>> _incoming = new Dictionary<ulong, FrozenSet<ulong>>();
        private readonly Dictionary<ulong, RegistryFunction?> _functions = [];
        private readonly Dictionary<(ulong Function, int Parameter), HashSet<ulong>?> _parameters = [];
        private readonly HashSet<(ulong Function, int Parameter)> _resolving = [];
        private readonly HashSet<ulong> _closedEntries = [];
        private bool _tooMany;

        internal FrozenSet<ulong>? Run()
        {
            if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
                Body(image, register, UnityTlsKeyRegister) == null ||
                Body(image, unregister, UnityTlsKeyUnregister) == null ||
                !IndexDirectEdges() || !_incoming.TryGetValue(register, out var sites)) return null;
            _closedEntries.Add(register);
            _closedEntries.Add(unregister);
            var nodes = new HashSet<ulong>();
            foreach (ulong site in sites)
            {
                if (!TryCaller(site, register, out RegistryFunction? owner, out RegistryValue?[]? state,
                        out bool isCall)) return null;
                if (!isCall) continue;
                if (state == null || !Resolve(owner!.Range.Start, state[0], nodes, 0)) return null;
            }
            if (_tooMany || nodes.Count is 0 or > MaxNodes) return null;
            ulong previousEnd = 0;
            foreach (ulong node in nodes.Order())
            {
                if (node > ulong.MaxValue - 56 || node < previousEnd || (node & 7) != 0 ||
                    image.SectionAt(node) is not { IsWritable: true, IsExecutable: false } section ||
                    node + 56 > section.End || !image.TrySpan(node, 56, out _)) return null;
                previousEnd = node + 56;
            }
            if (!EntryAddressesClosed()) return null;
            return nodes.ToFrozenSet();
        }

        private bool IndexDirectEdges()
        {
            if (!UnityDirectEdgeSources(image, out var incoming)) return false;
            _incoming = incoming!;
            return true;
        }

        private RegistryFunction? FunctionAt(ulong site)
        {
            int lo = 0, hi = image.FunctionTable.Count;
            while (lo < hi)
            {
                int mid = (lo + hi) / 2;
                if (image.FunctionTable[mid].Start <= site) lo = mid + 1; else hi = mid;
            }
            if (lo == 0) return null;
            ulong start = image.FunctionTable[lo - 1].Start;
            if (!_functions.TryGetValue(start, out var function))
            {
                function = Analyze(start);
                _functions[start] = function;
            }
            return function != null && site >= function.Range.Start && site < function.Range.End
                ? function : null;
        }

        private bool TryCaller(ulong site, ulong target, out RegistryFunction? owner,
            out RegistryValue?[]? state, out bool isCall)
        {
            state = null; isCall = false;
            owner = FunctionAt(site);
            if (owner == null || (site - owner.Range.Start) % 4 != 0) return false;
            int index = checked((int)((site - owner.Range.Start) / 4));
            A64Instruction instruction = owner.Code[index];
            if (instruction.Target != target) return false;
            bool inside = target >= owner.Range.Start && target < owner.Range.End;
            if (instruction.Op != A64Op.Bl && inside) return true; // An ordinary local CFG edge.
            if (instruction.Op is not (A64Op.Bl or A64Op.B or A64Op.BCond or
                A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz)) return false;
            // Unreachable original bytes are not silently assumed to be an additional call root.
            // All actual control-flow roots are covered by the exact no-LSDA FDE analysis.
            if (!owner.States.TryGetValue(index, out state)) return true;
            isCall = true;
            return true;
        }

        private bool Resolve(ulong owner, RegistryValue? value, HashSet<ulong> output, int depth)
        {
            if (value == null || depth > 16) return false;
            foreach (RegistryTerm term in value.Terms)
            {
                if (term.Parameter < 0)
                {
                    output.Add(term.Bits);
                }
                else
                {
                    if (term.Parameter > 8 || !ParameterValues(owner, term.Parameter, depth + 1,
                            out HashSet<ulong>? inputs)) return false;
                    foreach (ulong input in inputs!)
                        output.Add(unchecked(input + term.Bits));
                }
                if (output.Count > MaxNodes) { _tooMany = true; return false; }
            }
            return true;
        }

        private bool ParameterValues(ulong owner, int parameter, int depth, out HashSet<ulong>? values)
        {
            var key = (owner, parameter);
            if (_parameters.TryGetValue(key, out values)) return values != null;
            if (depth > 16 || !_resolving.Add(key)) { values = null; return false; }
            _closedEntries.Add(owner);
            var collected = new HashSet<ulong>();
            bool valid = _incoming.TryGetValue(owner, out var calls);
            if (valid)
            {
                foreach (ulong site in calls!)
                {
                    if (!TryCaller(site, owner, out RegistryFunction? caller,
                            out RegistryValue?[]? state, out bool isCall)) { valid = false; break; }
                    if (!isCall) continue;
                    if (state == null || !Resolve(caller!.Range.Start, state[parameter], collected, depth + 1))
                    { valid = false; break; }
                }
            }
            _resolving.Remove(key);
            values = valid && collected.Count > 0 ? collected : null;
            _parameters[key] = values;
            return values != null;
        }

        private sealed class RegistryFunction(FunctionRange range, A64Instruction[] code)
        {
            internal readonly FunctionRange Range = range;
            internal readonly A64Instruction[] Code = code;
            internal readonly Dictionary<int, RegistryValue?[]> States = [];
            internal readonly HashSet<(ulong Site, ulong Target)> IslandReturns = [];
        }

        private RegistryFunction? Analyze(ulong start)
        {
            if (!image.TryGetLsdaFreeUnwindRange(start, MaxFunctionBytes, out FunctionRange range) ||
                range.Chained || range.Start != start || range.End <= start ||
                (range.End - start) % 4 != 0 ||
                image.SectionAt(start) is not { IsExecutable: true } section ||
                range.End > section.End || !image.TrySpan(start, (int)(range.End - start), out _))
                return null;
            int count = checked((int)((range.End - start) / 4));
            var code = new A64Instruction[count];
            for (int i = 0; i < count; i++) code[i] = A64Decoder.Decode(image.U32(start + (uint)i * 4), start + (uint)i * 4);
            var function = new RegistryFunction(range, code);
            var entry = new RegistryValue?[33];
            // x0..x7 are the AAPCS argument words; x8 is the optional indirect-result address.
            // Incoming callee-saved registers and stack-derived addresses are not invented constants.
            for (int i = 0; i <= 8; i++) entry[i] = RegistryValue.One(new(i, 0));
            entry[A64Instruction.Zr] = RegistryValue.Constant(0);
            function.States[0] = entry;
            var pending = new Queue<int>(); pending.Enqueue(0);
            var queued = new HashSet<int> { 0 };
            long steps = 0, maxSteps = (long)count * 512;
            bool Put(ulong pc, RegistryValue?[] state)
            {
                if (pc < start || pc >= range.End || (pc - start) % 4 != 0) return false;
                int index = checked((int)((pc - start) / 4));
                bool changed;
                if (!function.States.TryGetValue(index, out var old))
                {
                    function.States[index] = (RegistryValue?[])state.Clone();
                    changed = true;
                }
                else
                {
                    changed = false;
                    for (int i = 0; i < 33; i++)
                    {
                        RegistryValue? joined = RegistryValue.Join(old[i], state[i]);
                        if (!RegistryValue.Same(old[i], joined)) { old[i] = joined; changed = true; }
                    }
                }
                if (changed && queued.Add(index)) pending.Enqueue(index);
                return true;
            }
            bool External(ulong pc) => image.TryGetLsdaFreeUnwindRange(pc, MaxFunctionBytes, out var target) &&
                target.Start == pc && !target.Chained;
            while (pending.TryDequeue(out int index))
            {
                queued.Remove(index);
                if (++steps > maxSteps) return null;
                A64Instruction instruction = code[index];
                RegistryValue?[] before = function.States[index];
                if (!Transfer(instruction, before, out RegistryValue?[] after)) return null;
                ulong next = instruction.NextAddress;
                switch (instruction.Op)
                {
                    case A64Op.Ret:
                        if (instruction.Rn != 30) return null;
                        continue;
                    case A64Op.Brk or A64Op.Hlt or A64Op.Udf:
                        continue;
                    case A64Op.Br:
                        return null; // No guessed internal jump-table or indirect continuation.
                    case A64Op.B:
                        if (instruction.Target >= start && instruction.Target < range.End)
                        { if (!Put(instruction.Target, after)) return null; }
                        else if (StoreIsland(instruction, range))
                        {
                            function.IslandReturns.Add((instruction.Target + 4, next));
                            if (!Put(next, after)) return null;
                        }
                        else if (!External(instruction.Target) && !image.ImportStubs.ContainsKey(instruction.Target))
                            return null;
                        continue;
                    case A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                        if (instruction.Target >= start && instruction.Target < range.End)
                        { if (!Put(instruction.Target, after)) return null; }
                        else if (!External(instruction.Target) && !image.ImportStubs.ContainsKey(instruction.Target))
                            return null;
                        if (instruction.Op != A64Op.BCond || instruction.Cond < 14)
                            if (!Put(next, after)) return null;
                        continue;
                    case A64Op.Bl or A64Op.Blr:
                        if (instruction.Op == A64Op.Bl && instruction.Target > start &&
                            instruction.Target < range.End) return null;
                        if (next >= range.End)
                        {
                            if (instruction.Op != A64Op.Bl ||
                                !image.ImportStubs.TryGetValue(instruction.Target, out string? name) ||
                                name is not ("abort" or "exit" or "_exit" or "__stack_chk_fail" or
                                    "__cxa_throw" or "__cxa_rethrow" or "_Unwind_Resume")) return null;
                            continue;
                        }
                        break;
                }
                if (!Put(next, after)) return null;
            }
            return function;
        }

        private bool StoreIsland(A64Instruction branch, FunctionRange owner)
        {
            ulong target = branch.Target, resume = branch.NextAddress;
            if (branch.Op != A64Op.B || target > ulong.MaxValue - 8 ||
                resume <= owner.Start || resume >= owner.End ||
                image.SectionAt(target) is not { IsExecutable: true } section ||
                target + 8 > section.End || !image.TrySpan(target, 8, out _)) return false;
            A64Instruction store = A64Decoder.Decode(image.U32(target), target);
            A64Instruction back = A64Decoder.Decode(image.U32(target + 4), target + 4);
            // An actual ordinary fixed-offset store followed by an exact branch back to this
            // original continuation. It changes no GP register and its memory effect is retained;
            // this static address query is not rewriting or deleting the out-of-line store.
            return store.Op == A64Op.Str && store.Mode == A64Mode.Offset &&
                store.Size is 1 or 2 or 4 or 8 or 16 &&
                (store.Word & 0x3b000000u) == 0x39000000u &&
                back.Op == A64Op.B && back.Target == resume;
        }
    }
}
