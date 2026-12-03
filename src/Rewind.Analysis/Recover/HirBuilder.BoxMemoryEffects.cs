using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This is a certificate for the original source STORAGE address. A boxed value may contain
    // pointers, and boxing a reference returns its stored object. Neither fact licenses publishing
    // a frame address in that value: the separate store/parking/carrier audits must still succeed.
    private sealed record CompletedBoxSource(Node Call, CallInfo Info, HelperInfo Helper, ulong Target,
        Node[] Inputs, ArgSlot[] Slots, int SourceInput, Node Klass, Node Source, TypeSig Type,
        HLocal Location, HVar Variable, HTypeExpr Expression, Node Allocation, InvokerRegion Region,
        int Ceiling, BoxIrSnapshot Snapshot);

    private readonly Dictionary<Node, CompletedBoxSource> _completedBoxSources = [];

    // FixedCarrierSnapshot covers live block nodes and edges. Also freeze the complete input
    // closure: constants and Params often have no block, but changing one in place can change an
    // allocation's size or address without changing any input reference in the block snapshot.
    private sealed class BoxIrSnapshot
    {
        private sealed record InputState(int Id, Op Op, VT Type, long Imm, ulong Addr, object? Aux,
            Block? Block, bool Dead, Node[] Inputs, ulong Target, bool Indirect, bool NoReturn,
            string? Intrinsic, ArgSlot[]? Slots);
        private readonly Function _owner;
        private readonly ulong _start, _end;
        private readonly RegisterModel _regs;
        private readonly int[] _intArgs, _calleeSaved;
        private readonly Dictionary<int, Node> _params, _stackParams;
        private readonly KeyValuePair<int, Node>[] _parameters, _stackParameters;
        private readonly List<TryRegionInfo> _regionList;
        private readonly (TryRegionInfo Region, int Index, int Outer, ulong Funclet)[] _regions;
        private readonly (Block Block, int Id, ulong Start, ulong End, int Scope)[] _blocks;
        private readonly object? _exceptionInputs, _nativeExceptionFlow;
        private readonly string[] _problems;
        private readonly FixedCarrierSnapshot _graph;
        private readonly Dictionary<Node, InputState> _inputs = [];
        private readonly bool _complete;

        internal BoxIrSnapshot(Function owner)
        {
            _owner = owner; _start = owner.Address; _end = owner.End; _regs = owner.Regs;
            _intArgs = _regs.IntArgs.ToArray(); _calleeSaved = _regs.CalleeSaved.ToArray();
            _params = owner.Params; _stackParams = owner.StackParams;
            _parameters = owner.Params.ToArray(); _stackParameters = owner.StackParams.ToArray();
            _regionList = owner.TryRegions;
            _regions = owner.TryRegions.Select(r => (r, r.Index, r.Outer, r.Funclet)).ToArray();
            _blocks = owner.Blocks.Select(b => (b, b.Id, b.Start, b.End, b.Scope)).ToArray();
            _exceptionInputs = owner.ExceptionInputs; _nativeExceptionFlow = owner.NativeExceptionFlow;
            _problems = owner.Problems.ToArray();
            _graph = new FixedCarrierSnapshot(owner);
            var pending = new Stack<Node>(owner.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
                .Where(n => !n.Dead).Concat(owner.Params.Values).Concat(owner.StackParams.Values));
            while (pending.TryPop(out Node? node))
            {
                if (_inputs.ContainsKey(node)) continue;
                if (_inputs.Count == 65_536) return;
                CallInfo? call = node.Aux as CallInfo;
                _inputs[node] = new(node.Id, node.Op, node.Type, node.Imm, node.Addr, node.Aux,
                    node.Block, node.Dead, node.In.ToArray(), call?.Target ?? 0,
                    call?.Indirect ?? false, call?.NoReturn ?? false, call?.Intrinsic, call?.Slots.ToArray());
                foreach (Node input in node.In) pending.Push(input);
            }
            _complete = true;
        }

        internal bool Matches(Function owner)
        {
            if (!_complete || !ReferenceEquals(owner, _owner) || owner.Address != _start || owner.End != _end ||
                !ReferenceEquals(owner.Regs, _regs) || !_regs.IntArgs.SequenceEqual(_intArgs) ||
                !_regs.CalleeSaved.SequenceEqual(_calleeSaved) || !ReferenceEquals(owner.Params, _params) ||
                !ReferenceEquals(owner.StackParams, _stackParams) || !Parameters(owner.Params, _parameters) ||
                !Parameters(owner.StackParams, _stackParameters) || !ReferenceEquals(owner.TryRegions, _regionList) ||
                owner.TryRegions.Count != _regions.Length || owner.Blocks.Count != _blocks.Length ||
                !ReferenceEquals(owner.ExceptionInputs, _exceptionInputs) ||
                !ReferenceEquals(owner.NativeExceptionFlow, _nativeExceptionFlow) ||
                !owner.Problems.SequenceEqual(_problems) || !_graph.Matches(owner)) return false;
            for (int i = 0; i < _regions.Length; i++)
            {
                var old = _regions[i]; TryRegionInfo now = owner.TryRegions[i];
                if (!ReferenceEquals(now, old.Region) || now.Index != old.Index || now.Outer != old.Outer ||
                    now.Funclet != old.Funclet) return false;
            }
            for (int i = 0; i < _blocks.Length; i++)
            {
                var old = _blocks[i]; Block now = owner.Blocks[i];
                if (!ReferenceEquals(now, old.Block) || now.Id != old.Id || now.Start != old.Start ||
                    now.End != old.End || now.Scope != old.Scope) return false;
            }
            foreach (var (node, old) in _inputs)
            {
                if (node.Id != old.Id || node.Op != old.Op || node.Type != old.Type || node.Imm != old.Imm ||
                    node.Addr != old.Addr || !ReferenceEquals(node.Aux, old.Aux) ||
                    !ReferenceEquals(node.Block, old.Block) || node.Dead != old.Dead ||
                    !node.In.SequenceEqual(old.Inputs)) return false;
                if (old.Slots != null && (node.Aux is not CallInfo call || call.Target != old.Target ||
                    call.Indirect != old.Indirect || call.NoReturn != old.NoReturn ||
                    call.Intrinsic != old.Intrinsic || !call.Slots.SequenceEqual(old.Slots))) return false;
            }
            return true;
        }

        private static bool Parameters(Dictionary<int, Node> current, KeyValuePair<int, Node>[] saved) =>
            current.Count == saved.Length && saved.All(pair =>
                current.TryGetValue(pair.Key, out Node? node) && ReferenceEquals(node, pair.Value));
    }

    private static bool OrdinaryBoxHelper(HelperInfo helper) => helper is
        { Kind: HelperKind.Box, IntArgs: 2, FloatArgs: 0, NoReturn: false, ReturnsValue: true,
          IsDouble: false, BufferFirst: false, MathName: "" };

    // Called only after the existing Box case has resolved the actual class and source location,
    // and FinishCall has consumed this exact expression. A helper address or object-typed Proj
    // alone is never a ticket. A fresh builder records a fresh ticket after any IR rewrite.
    private void RememberCompletedBoxSource(Node call, HelperInfo helper, Node klass, Node source,
        TypeSig type, HExpr location, HTypeExpr expression, bool tail)
    {
        _completedBoxSources.Remove(call);
        if (tail || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Format != ImageFormat.Elf ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) || !ReferenceEquals(_p.Abi.Regs, _fn.Regs) ||
            _fn.TryRegions.Count != 0 || _fn.Blocks.Any(block => block.Scope != -1) ||
            _p.ExceptionInfo(_fn.Address) != null ||
            call.Dead || call.Op != Op.Call || call.Block == null || !_fn.Blocks.Contains(call.Block) ||
            !call.Block.Nodes.Contains(call) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            !OrdinaryBoxHelper(helper) || !ReferenceEquals(_p.Helpers.At(info.Target), helper) ||
            info.Slots.Count != 2 || call.In.Length != 2 || info.Slots.Distinct().Count() != 2 ||
            !info.Slots.Contains(new(ArgSlotKind.IntReg, 0)) || !info.Slots.Contains(new(ArgSlotKind.IntReg, 1)) ||
            klass.Dead || source.Dead || klass.Type != VT.I64 || source.Type != VT.I64 ||
            !ReferenceEquals(call.In[info.Slots.IndexOf(new(ArgSlotKind.IntReg, 0))], klass) ||
            !ReferenceEquals(call.In[info.Slots.IndexOf(new(ArgSlotKind.IntReg, 1))], source) ||
            expression.Op != HTypeOp.Box || !ReferenceEquals(expression.Target, type) ||
            !ReferenceEquals(expression.Operand, location) || !ReferenceEquals(expression.Type, _object) ||
            location is not HLocal local || !ReferenceEquals(local.Type, type) ||
            !ReferenceEquals(local.Variable.Type, type) ||
            _invokerRegionCeiling is not int ceiling ||
            !InvokerRegionAddress(source, out Node? allocation, out long offset) || offset != 0 ||
            !_invokerRegions.TryGetValue(allocation!, out InvokerRegion? region) || region.Box ||
            !ReferenceEquals(region.Type, type)) return;
        var snapshot = new BoxIrSnapshot(_fn);
        if (!snapshot.Matches(_fn)) return; // an over-budget dependency closure has no partial certificate
        _completedBoxSources[call] = new(call, info, helper, info.Target, call.In.ToArray(),
            info.Slots.ToArray(), info.Slots.IndexOf(new(ArgSlotKind.IntReg, 1)), klass, source,
            type, local, local.Variable, expression, allocation!, region, ceiling, snapshot);
    }

    // No metadata reevaluation, native body analysis, or new allocation proof here. Reuse only the
    // exact ordinary whole-T region and ceiling that existed when the actual Box was lowered.
    private bool TryCompletedBoxSource(Node call, int input, out int ceiling)
    {
        ceiling = 0;
        if (!_completedBoxSources.TryGetValue(call, out CompletedBoxSource? held) ||
            input != held.SourceInput || !ReferenceEquals(call, held.Call) || call.Dead || call.Op != Op.Call ||
            !ReferenceEquals(call.Aux, held.Info) || held.Info.Target != held.Target ||
            held.Info.Indirect || held.Info.Intrinsic != null || held.Info.NoReturn ||
            !ReferenceEquals(_p.Helpers.At(held.Target), held.Helper) || !OrdinaryBoxHelper(held.Helper) ||
            !call.In.SequenceEqual(held.Inputs) || !held.Info.Slots.SequenceEqual(held.Slots) ||
            !ReferenceEquals(call.In[input], held.Source) || held.Source.Type != VT.I64 || held.Klass.Type != VT.I64 ||
            held.Expression.Op != HTypeOp.Box || !ReferenceEquals(held.Expression.Target, held.Type) ||
            !ReferenceEquals(held.Expression.Operand, held.Location) || !ReferenceEquals(held.Expression.Type, _object) ||
            !ReferenceEquals(held.Location.Type, held.Type) || !ReferenceEquals(held.Location.Variable, held.Variable) ||
            !ReferenceEquals(held.Variable.Type, held.Type) || _invokerRegionCeiling != held.Ceiling ||
            !_invokerRegions.TryGetValue(held.Allocation, out InvokerRegion? region) ||
            !ReferenceEquals(region, held.Region) || region.Box || !ReferenceEquals(region.Type, held.Type) ||
            !held.Snapshot.Matches(_fn)) return false;
        ceiling = held.Ceiling;
        return true;
    }

    // The final stack-protector alias closure is the sole consumer. This must never become a
    // global non-retention answer or a PrivatePointerStore/carrier payload-publication license.
    internal bool TryBoxSourceCallAliases(Node call, int input, out Node[] aliases)
    {
        aliases = [];
        return TryCompletedBoxSource(call, input, out _);
    }
}
