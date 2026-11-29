using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed class PointerContainer(Node root, DynamicByteBuffer buffer, int slot, Node slice,
        Node count, Node arrayLength, TypeSig type)
    {
        internal readonly Node Root = root, Slice = slice, Count = count, ArrayLength = arrayLength;
        internal readonly DynamicByteBuffer Buffer = buffer;
        internal readonly int Slot = slot;
        internal readonly TypeSig Type = type;
        internal readonly HashSet<Node> Pointers = [], Stores = [], Sorts = [], Noops = [];
        internal readonly Dictionary<Node, int> Lengths = []; // 1: original array count, 2: successful slice count
    }
    private bool _pointerContainersPlanned;
    private readonly List<PointerContainer> _pointerContainers = [];

    // A numeric element may be copied to the comparer, but it may not hide another pointer/byref
    // or a GC reference. Prove every byte and every declared field, including nested value fields.
    // The motivating tuple is exactly two 32-bit fields (float and uint). Native-sized integers
    // are excluded too; the complete carrier closure also rejects a frame-derived value stored
    // into the payload, so copied numeric words cannot secretly publish this buffer's address.
    private bool PointerContainerElement(TypeSig type, int wanted, int depth = 0)
    {
        if (depth > 8 || type.ContainsGenericParameter || Open(type) || !Nameable(type)) return false;
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or
                Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or
                Il2CppTypeEnum.U8 or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 &&
                _p.Layouts.SizeOf(type) is { Known: true } scalar && scalar.Size == wanted;
        if (!IsStructType(type) || _p.Layouts.Of(type) is not { Known: true } layout ||
            layout.Size != wanted || layout.DataSize != wanted ||
            type.Definition!.Fields.Count(field => !field.IsStatic) != layout.Fields.Length) return false;
        int at = 0;
        foreach (var field in layout.Fields.OrderBy(field => field.Offset))
        {
            if (field.Offset != at || field.Size <= 0 || !PointerContainerElement(field.Type, field.Size, depth + 1)) return false;
            at += field.Size;
        }
        return at == wanted;
    }

    private bool PointerContainerType(TypeSig type)
    {
        if (!IsStructType(type) || Open(type) || !Nameable(type) || type.ContainsGenericParameter ||
            _p.Layouts.Of(type) is not { Known: true, Size: 16, DataSize: 16, Fields.Length: 3 } layout ||
            type.Definition!.Fields.Count(field => !field.IsStatic) != 3) return false;
        var fields = layout.Fields.OrderBy(field => field.Offset).ToArray();
        return fields[0] is { Offset: 0, Size: 8, Type: PointerSig pointer } &&
            PointerContainerElement(pointer.ElementType, 8) &&
            fields[1] is { Offset: 8, Size: 4, Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } &&
            fields[2].Offset == 12 && fields[2].Size == 4 && PointerContainerElement(fields[2].Type, 4);
    }

    private bool PointerContainerSlice(Node call, out int slot, out TypeSig type, out Node count)
    {
        slot = 0; type = null!; count = null!;
        if (call.Op != Op.Call || call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            !ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 || chosen.Method.IsStatic ||
            !chosen.Abi.Known || chosen.Abi.UsesFullGenericSharing ||
            chosen.Abi.Return != ReturnKind.StructInRegisterPair || chosen.Abi.ReturnSize != 16 ||
            chosen.Abi.This is not { Position: 0, Type: { } receiver } ||
            chosen.Abi.ReturnType.Key != receiver.Key || !PointerContainerType(receiver) ||
            chosen.Abi.Params.ToArray() is not
            [{ Role: ParamRole.This, Position: 0 },
             { Role: ParamRole.Argument, ArgumentIndex: 0, Position: 1, Count: 1, Pass: PassKind.Integer, Size: 4,
                 Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } },
             { Role: ParamRole.Argument, ArgumentIndex: 1, Position: 2, Count: 1, Pass: PassKind.Integer, Size: 4,
                 Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } },
             { Role: ParamRole.MethodInfo, Position: 3 }] ||
            IntAt(call, 0) is not { } address || !InvokerFrame(address, out slot) || slot >= -16 ||
            IntAt(call, 1) is not { } start || !start.IsConstValue(0) || IntAt(call, 2) is not { } length ||
            !NativeBoundedPointerOperations.Slice8(_p, info.Target)) return false;
        type = receiver; count = length; return true;
    }

    // All paths reaching a read must have the same complete latest store. A loop without a store
    // is followed to its entering definition; a path reaching entry uninitialized is rejected.
    // The separate whole-frame closure below rejects calls/aliases that could modify this cell.
    private bool PointerCellDefinition(Node site, int slot, int bytes, out Node store, out int displacement)
    {
        store = null!; displacement = 0;
        if (site.Block == null || !_position.TryGetValue(site, out int before)) return false;
        var pending = new Stack<(Block Block, int Before)>(); pending.Push((site.Block, before));
        var seen = new HashSet<(Block, int)>();
        var grounded = new HashSet<(Block, int)>();
        var parents = new Dictionary<(Block, int), List<(Block, int)>>();
        Node? definition = null; int part = 0, budget = 8192;
        while (pending.TryPop(out var point))
        {
            if (!seen.Add(point)) continue;
            bool found = false;
            for (int i = point.Before - 1; i >= 0; i--)
            {
                if (--budget < 0) return false;
                Node node = point.Block.Nodes[i];
                if (node.Dead || node.Op != Op.Store || node.In.Length != 2 ||
                    !InvokerFrame(node.In[0], out int at)) continue;
                int width = node.In[1].Type.Bytes();
                if ((long)at >= (long)slot + bytes || (long)slot >= (long)at + width) continue;
                if (at > slot || (long)at + width < (long)slot + bytes || !PlainMemoryPartOperation(node, width)) return false;
                if (definition != null && (!ReferenceEquals(definition, node) || part != slot - at)) return false;
                definition = node; part = slot - at; found = true; break;
            }
            if (found) { grounded.Add(point); continue; }
            if (point.Block.Preds.Count == 0) return false;
            foreach (Block pred in point.Block.Preds)
            {
                var predecessorPoint = (pred, pred.Nodes.Count);
                if (!parents.TryGetValue(predecessorPoint, out var parentPoints)) parents[predecessorPoint] = parentPoints = [];
                parentPoints.Add(point); pending.Push(predecessorPoint);
            }
        }
        var proof = new Queue<(Block, int)>(grounded);
        while (proof.TryDequeue(out var groundedPoint))
            if (parents.TryGetValue(groundedPoint, out var dependents))
                foreach (var parent in dependents) if (grounded.Add(parent)) proof.Enqueue(parent);
        if (definition == null || !seen.All(grounded.Contains)) return false;
        store = definition; displacement = part; return true;
    }

    private static Node PointerLowWord(Node value)
    {
        for (int depth = 0; depth < 16; depth++)
        {
            if (value.Op is Op.Trunc or Op.ZExt or Op.SExt && value.In.Length == 1 &&
                value.In[0].Type is VT.I32 or VT.I64) { value = value.In[0]; continue; }
            if (value.Op == Op.Concat && value.In.Length == 2 && value.In[1].Type == VT.I32)
            { value = value.In[1]; continue; }
            if (value.Op == Op.Or && value.Type == VT.I64 && value.In.Length == 2)
            {
                bool Upper(Node n) => n.IsConst && (n.UImm & uint.MaxValue) == 0 ||
                    n.Op == Op.Shl && n.In.Length == 2 && n.In[1].IsConstValue(32);
                if (Upper(value.In[0])) { value = value.In[1]; continue; }
                if (Upper(value.In[1])) { value = value.In[0]; continue; }
            }
            if (value.Op == Op.And && value.Type == VT.I64 && value.In.Length == 2 &&
                value.In[1].IsConstValue(uint.MaxValue)) { value = value.In[0]; continue; }
            break;
        }
        return value;
    }

    private int PointerLength(PointerContainer plan, Node value)
    {
        var work = new Stack<Node>(); work.Push(value);
        var seen = new HashSet<Node>();
        var grounded = new HashSet<Node>();
        var parents = new Dictionary<Node, List<Node>>();
        int meaning = 0;
        while (work.TryPop(out Node? raw))
        {
            Node current = PointerLowWord(raw);
            if (!seen.Add(current)) continue;
            int leaf;
            if (current.Op == Op.Phi && current.In.Length > 0 &&
                current.Block != null && current.In.Length == current.Block.Preds.Count)
            {
                foreach (Node input in current.In)
                {
                    Node canonicalChild = PointerLowWord(input);
                    if (!parents.TryGetValue(canonicalChild, out var parentValues)) parents[canonicalChild] = parentValues = [];
                    parentValues.Add(current); work.Push(canonicalChild);
                }
                continue;
            }
            if (current is { Op: Op.Proj, Imm: CallResult.IntReturn2, In.Length: 1 } &&
                ReferenceEquals(current.In[0], plan.Slice)) leaf = 2;
            else if (plan.Lengths.TryGetValue(current, out int known)) leaf = known;
            else if (SameByteLength(current, plan.ArrayLength)) leaf = 1;
            else return 0;
            if (meaning != 0 && meaning != leaf) return 0;
            meaning = leaf; grounded.Add(current);
        }
        // Every participating phi/SCC needs a path to an actual known count. A valid leaf
        // on one arm cannot validate another arm consisting only of an uninitialized cycle.
        var pending = new Queue<Node>(grounded);
        while (pending.TryDequeue(out Node? knownLeaf))
            if (parents.TryGetValue(knownLeaf, out var dependents))
                foreach (Node parent in dependents) if (grounded.Add(parent)) pending.Enqueue(parent);
        return seen.All(grounded.Contains) ? meaning : 0;
    }

    private void PlanPointerContainers()
    {
        if (_pointerContainersPlanned) return;
        _pointerContainersPlanned = true;
        if (_ptr != 8 || _dynamicByteBuffers.Count == 0 || _fn.TryRegions.Count != 0 ||
            _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 }) return;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)).Where(node => !node.Dead).ToArray();
        if (nodes.Any(node => node.Op is Op.Call or Op.TailCall &&
            (node.Aux is not CallInfo info || info.Slots.Count != node.In.Length || info.Slots.Distinct().Count() != info.Slots.Count))) return;
        foreach (Node call in nodes)
        {
            if (!PointerContainerSlice(call, out int slot, out TypeSig type, out Node count) ||
                !PointerCellDefinition(call, slot, 8, out Node first, out int firstPart) || firstPart != 0 ||
                !PointerCellDefinition(call, slot + 8, 4, out Node length, out int lengthPart) || lengthPart != 0) continue;
            foreach (var (root, buffer) in _dynamicByteBuffers)
            {
                var terms = new Dictionary<Node, long>(); long constant = 0;
                if (!ByteBufferSingleLifetime(root) || !SameByteBuffer(first.In[1], root, buffer.Bytes, []) ||
                    !ByteIndexForm(buffer.Bytes, 1, terms, ref constant) || constant != 0 || terms.Count != 1 ||
                    terms.Single() is not { Value: 8 } countTerm ||
                    !ByteBufferArrayLength(ByteLengthAtom(countTerm.Key)) ||
                    !SameByteLength(PointerLowWord(length.In[1]), ByteLengthAtom(countTerm.Key))) continue;
                var plan = new PointerContainer(root, buffer, slot, call, count, ByteLengthAtom(countTerm.Key), type);
                plan.Pointers.Add(first.In[1]);
                foreach (Node node in nodes)
                    if (node is { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1 } &&
                        ReferenceEquals(node.In[0], call)) plan.Pointers.Add(node);
                bool valid = true;
                // Header contents can change, but every observed pointer must be the same allocation
                // and every observed length must come from the real checked slice or initial count.
                foreach (Node node in nodes)
                {
                    if (node.Op is not (Op.Load or Op.Store) || node.In.Length == 0 ||
                        !InvokerFrame(node.In[0], out int at)) continue;
                    int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    if ((long)at >= (long)slot + 16 || (long)slot >= (long)at + width) continue;
                    if (at < slot || (long)at + width > (long)slot + 16 || !PlainMemoryPartOperation(node, width))
                    { valid = false; break; }
                    if (node.Op == Op.Store)
                    {
                        Node value = node.In[1];
                        if (value.IsConstValue(0)) continue;
                        if (at == slot && width == 8 &&
                            (plan.Pointers.Contains(value) || SameByteBuffer(value, root, buffer.Bytes, [])))
                        { plan.Stores.Add(node); plan.Pointers.Add(value); continue; }
                        if (at == slot + 8 && width is 4 or 8 && PointerLength(plan, value) != 0 ||
                            at == slot + 12 && width == 4 && value.IsConst) continue;
                        valid = false; break;
                    }
                    if (!PointerCellDefinition(node, at, width, out Node definition, out int part))
                    { valid = false; break; }
                    if (at == slot && width == 8 && part == 0 &&
                        (plan.Pointers.Contains(definition.In[1]) || SameByteBuffer(definition.In[1], root, buffer.Bytes, [])))
                    { plan.Pointers.Add(node); continue; }
                    if (at == slot + 8 && width is 4 or 8 && part == 0 && PointerLength(plan, definition.In[1]) is > 0 and var meaning)
                    { plan.Lengths[node] = meaning; continue; }
                    if (at == slot + 12 && width == 4) continue;
                    valid = false; break;
                }
                if (!valid || !plan.Stores.Contains(first)) continue;
                foreach (Node node in nodes.Where(node => node.Op == Op.Call))
                {
                    if (PointerContainerSort(plan, node)) plan.Sorts.Add(node);
                    if (PointerContainerNoop(node)) plan.Noops.Add(node);
                }
                if (plan.Sorts.Count == 0 || !PrivatePointerContainer(plan, nodes)) continue;
                _pointerContainers.Add(plan);
            }
        }
    }

    private bool PointerContainerSort(PointerContainer plan, Node call)
    {
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            !ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 || !chosen.Method.IsStatic ||
            !chosen.Abi.Known || chosen.Abi.UsesFullGenericSharing || chosen.Abi.Return != ReturnKind.Void ||
            PointerContainerHasResult(call) ||
            chosen.Abi.Params.ToArray() is not
            [{ Role: ParamRole.Argument, ArgumentIndex: 0, Position: 0, Pass: PassKind.IntegerPair, Count: 2, Size: 16, Type: { } type },
             { Role: ParamRole.MethodInfo, Position: 2 }] || type.Key != plan.Type.Key ||
            IntAt(call, 0) is not { } pointer || !plan.Pointers.Contains(pointer) ||
            IntAt(call, 1) is not { } high || PointerLength(plan, high) != 2 ||
            plan.Slice.Block == null || call.Block == null ||
            (ReferenceEquals(plan.Slice.Block, call.Block) ? _position[plan.Slice] >= _position[call]
                : !_cfg.Dominates(plan.Slice.Block, call.Block))) return false;
        return NativeBoundedPointerOperations.Sort8(_p, info.Target);
    }

    private bool PointerContainerHasResult(Node call) => _uses.TryGetValue(call, out var projections) &&
        projections.Any(projection => !projection.Dead && projection.Op == Op.Proj &&
            _uses.TryGetValue(projection, out var uses) && uses.Any(user => !user.Dead));

    private bool PointerContainerNoop(Node call) =>
        call.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info &&
        ChosenCalls.TryGetValue(call, out var chosen) && chosen.Abi.Return == ReturnKind.Void &&
        !PointerContainerHasResult(call) &&
        NativeBoundedPointerOperations.EmptyVoid(_p, info.Target);

    private bool PointerContainerAddress(PointerContainer plan, Node value, Dictionary<Node, long> terms,
        ref long offset, HashSet<Node> active, int depth = 0)
    {
        if (depth > 32 || !active.Add(value)) return false;
        try
        {
            if (plan.Pointers.Contains(value) || SameByteBuffer(value, plan.Root, plan.Buffer.Bytes, [])) return true;
            if (value.Type != VT.I64 || value.In.Length != 2 || value.Op is not (Op.Add or Op.Sub)) return false;
            for (int side = 0; side < (value.Op == Op.Sub ? 1 : 2); side++)
            {
                var proposed = new Dictionary<Node, long>(terms); long extra = offset;
                if (!PointerContainerAddress(plan, value.In[side], proposed, ref extra, active, depth + 1) ||
                    !ByteIndexForm(value.In[1 - side], value.Op == Op.Sub ? -1 : 1, proposed, ref extra)) continue;
                terms.Clear(); foreach (var pair in proposed) terms[pair.Key] = pair.Value;
                offset = extra; return true;
            }
            return false;
        }
        finally { active.Remove(value); }
    }

    private bool PointerContainerIndex(PointerContainer plan, Node index, Node use)
    {
        index = ByteIndexAtom(index);
        if (use.Block == null) return false;
        foreach (Block test in _fn.Blocks)
        {
            if (test.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || test.Succs.Count != 2 ||
                ReferenceEquals(test.Succs[0], test.Succs[1]) || branch.In[0] is not { In.Length: 2 } comparison) continue;
            if (comparison.Op is not (Op.CmpLtU or Op.CmpLeU) &&
                (comparison.Op is not (Op.CmpLtS or Op.CmpLeS) || NativeIndexRange(index, false, 0).Low < 0)) continue;
            bool left = ReferenceEquals(ByteIndexAtom(comparison.In[0]), index) && PointerLength(plan, comparison.In[1]) != 0;
            bool right = ReferenceEquals(ByteIndexAtom(comparison.In[1]), index) && PointerLength(plan, comparison.In[0]) != 0;
            int way = left && comparison.Op is Op.CmpLtU or Op.CmpLtS ? 0
                : right && comparison.Op is Op.CmpLeU or Op.CmpLeS ? 1 : -1;
            if (way < 0) continue;
            Block yes = test.Succs[way];
            if (yes.Preds.Count == 1 && ReferenceEquals(yes.Preds[0], test) && _cfg.Dominates(yes, use.Block)) return true;
        }
        return false;
    }

    private bool PointerContainerAccess(PointerContainer plan, Node user, int input)
    {
        if ((uint)input >= (uint)user.In.Length) return false;
        if (plan.Noops.Contains(user)) return true; // full RET body, no memory and no meaningful result
        if (plan.Sorts.Contains(user) && user.Aux is CallInfo info && info.Slots[input] == new ArgSlot(ArgSlotKind.IntReg, 0))
            return true;
        if (input != 0 || user.Op is not (Op.Load or Op.Store)) return false;
        int width = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
        var terms = new Dictionary<Node, long>(); long offset = 0;
        return width is 1 or 2 or 4 or 8 && PlainMemoryPartOperation(user, width) &&
            PointerContainerAddress(plan, user.In[0], terms, ref offset, []) && offset >= 0 && offset + width <= 8 &&
            terms.Count == 1 && terms.Single() is var index && index.Value == 8 && PointerContainerIndex(plan, index.Key, user);
    }

    private int PointerContainerReach(Node call, int input, IReadOnlyDictionary<Node, InvokerProtocol> protocols)
    {
        if (call.Aux is CallInfo info && (uint)input < (uint)info.Slots.Count &&
            ChosenCalls.TryGetValue(call, out var chosen) && chosen.Shift == 0 && chosen.Abi.Known &&
            !ProgramAnalysis.SlotsFrom(chosen.Abi, _fn.Regs).Slots!.Contains(info.Slots[input])) return 0;
        return InvokerInputReach(call, input, protocols);
    }

    private bool PrivatePointerContainer(PointerContainer plan, Node[] nodes)
    {
        if (!_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp)) return false;
        var uses = DeadCode.Uses(_fn);
        var values = new HashSet<Node> { sp };
        var work = new Queue<Node>(); work.Enqueue(sp);
        while (work.TryDequeue(out Node? value))
        {
            if (!uses.TryGetValue(value, out var users)) continue;
            foreach (Node user in users)
            {
                if (user.Dead) continue;
                if (plan.Stores.Contains(user) && user.In.Length == 2 && ReferenceEquals(user.In[1], value))
                    foreach (Node alias in plan.Pointers) if (values.Add(alias)) work.Enqueue(alias);
                if (user.Op is Op.Load or Op.Store || user.IsTerminator) continue;
                if (ReferenceEquals(user, plan.Slice) || plan.Sorts.Contains(user) || plan.Noops.Contains(user)) continue;
                if (user.Op == Op.Call && user.In.Select((input, i) => (input, i)).Where(pair => ReferenceEquals(pair.input, value))
                    .All(pair => PointerContainerReach(user, pair.i, new Dictionary<Node, InvokerProtocol>()) == 0)) continue;
                if (values.Add(user)) work.Enqueue(user);
            }
        }
        bool Overlaps(long at, int bytes) => at < (long)plan.Slot + 16 && plan.Slot < at + bytes;
        var protocols = new Dictionary<Node, InvokerProtocol>();
        foreach (Node user in nodes)
        {
            for (int i = 0; i < user.In.Length; i++)
            {
                Node value = user.In[i];
                if (!values.Contains(value)) continue;
                bool exact = InvokerFrame(value, out int at);
                if (i == 0 && user.Op is Op.Load or Op.Store)
                {
                    int bytes = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
                    if (exact)
                    {
                        if (bytes <= 0 || Overlaps(at, bytes) &&
                            (at < plan.Slot || (long)at + bytes > (long)plan.Slot + 16 || !PlainMemoryPartOperation(user, bytes))) return false;
                    }
                    else if (!PointerContainerAccess(plan, user, i) &&
                        (!TryDynamicByteBufferAccess(user, i, out long upper) || upper > plan.Slot)) return false;
                    continue;
                }
                if (user.Op is Op.Call or Op.TailCall)
                {
                    if (ReferenceEquals(user, plan.Slice) && user.Aux is CallInfo sliceInfo &&
                        sliceInfo.Slots[i] == new ArgSlot(ArgSlotKind.IntReg, 0) && exact && at == plan.Slot) continue;
                    if (PointerContainerAccess(plan, user, i)) continue;
                    if (!exact && TryDynamicByteBufferAccess(user, i, out long dynamicEnd) && dynamicEnd <= plan.Slot) continue;
                    int reach = PointerContainerReach(user, i, protocols);
                    if (reach == 0) continue;
                    if (!exact || reach <= 0 || Overlaps(at, reach)) return false;
                    continue;
                }
                if (user.Op == Op.Store && i == 1 && plan.Stores.Contains(user)) continue;
                if (user.Op is Op.Store or Op.Return) return false;
            }
        }
        return true;
    }

    internal bool TryPointerContainerStore(Node store, long protectedStart, out Node[] aliases)
    {
        aliases = []; PlanPointerContainers();
        PointerContainer? plan = _pointerContainers.FirstOrDefault(plan => plan.Stores.Contains(store) &&
            plan.Buffer.UpperExclusive <= protectedStart &&
            ((long)plan.Slot + 16 <= protectedStart || plan.Slot >= protectedStart + 8));
        if (plan == null) return false;
        aliases = plan.Pointers.Where(node => node.Op is Op.Load or Op.Proj).ToArray();
        return true;
    }

    internal bool TryPointerContainerCall(Node call, int input, out Node[] aliases)
    {
        aliases = []; PlanPointerContainers();
        return call.Aux is CallInfo info && (uint)input < (uint)info.Slots.Count &&
            _pointerContainers.Any(plan => ReferenceEquals(plan.Slice, call) &&
                info.Slots[input] == new ArgSlot(ArgSlotKind.IntReg, 0) ||
            plan.Sorts.Contains(call) || plan.Noops.Contains(call));
    }

    private bool TryPointerContainerAccess(Node user, int input, out long upper)
    {
        upper = 0; PlanPointerContainers();
        foreach (PointerContainer plan in _pointerContainers)
            if (PointerContainerAccess(plan, user, input))
            { upper = plan.Buffer.UpperExclusive; return true; }
        return false;
    }
}
