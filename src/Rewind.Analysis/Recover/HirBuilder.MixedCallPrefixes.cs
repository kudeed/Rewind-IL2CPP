using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    public HashSet<Node> MergedCallPrefixes { get; } = [];

    // The same BLR can be reached with a delegate protocol on one edge and a class/interface slot
    // on another. Request a structural split only after proving every complete input protocol.
    // Rebuilding each copy still uses the ordinary call resolver; this request supplies no call body.
    private bool RequestMixedCallPrefixSplit(Node call, Node target)
    {
        if (NoMergedDispatch || _ptr != 8 || call.Op != Op.Call || target.Op != Op.Phi || target.Dead ||
            call.Block is not { } block || !ReferenceEquals(target.Block, block) ||
            _fn.TryRegions.Count != 0 || block.Scope != -1 || block.Preds.Count is < 2 or > 4 ||
            block.Nodes.Count > 64 || !_cfg.IsReachable(block) ||
            call.Aux is not CallInfo { Indirect: true, Target: 0, Intrinsic: null, NoReturn: false } info ||
            info.Slots.Count != call.In.Length || info.Slots.Count == 0 || info.Slots[0].Kind != ArgSlotKind.Target ||
            !ReferenceEquals(call.In[0], target) || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 || !VirtualSplitBlock(block, allowCycle: true)) return false;
        TypeDef? basis = _m.FindType("System.Delegate");
        FieldDef? Field(string name) => basis?.Fields.Where(f => !f.IsStatic && f.Name == name &&
            f.Offset >= _header && _p.Layouts.SizeOf(f.Type) is { Known: true, Size: 8 }).ToArray() is [var field] ? field : null;
        FieldDef? invokeField = Field("invoke_impl"), codeField = Field("method_code"), methodField = Field("method");
        int budget = 64;
        var active = new HashSet<Node>();
        var edges = new Dictionary<Block, int>();
        var methods = new HashSet<MethodDef>();
        MethodAbi? common = null;
        bool resultUnused = !Projections(call).Values.Any(IsUsed);
        bool discardedInteger = false;
        bool Visit(Node value)
        {
            if (--budget < 0 || value.Dead || value.Type != VT.I64 || !active.Add(value)) return false;
            try
            {
                if (value.Op == Op.Phi)
                {
                    if (value.Block is not { } owner || !owner.Phis.Contains(value) ||
                        owner.Preds.Count is < 2 or > 4 || value.In.Length != owner.Preds.Count ||
                        owner.Scope != -1 || !_cfg.IsReachable(owner) || edges.ContainsKey(owner)) return false;
                    for (int edge = 0; edge < value.In.Length; edge++)
                    {
                        edges[owner] = edge;
                        bool valid = Visit(value.In[edge]);
                        edges.Remove(owner);
                        if (!valid) return false;
                    }
                    return true;
                }
                MethodDef? method;
                MethodAbi abi;
                if (Peek(value) is SVTable { MethodInfo: false } selected)
                {
                    TypeSig? actual = Peek(selected.Object) switch { SVal v => v.Type, SNewObject n => n.Type, _ => null };
                    TypeSig? contract = selected.Interface ?? VirtualReceiverType(selected.Object, actual, value);
                    if (contract?.Definition is not { IsValueType: false } owner || contract.ContainsGenericParameter ||
                        owner.GenericParameters.Length != 0) return false;
                    if (selected.Interface != null)
                    {
                        var slots = owner.Methods.Where(m => m.HasSlot && m.Slot == selected.Slot && !m.IsStatic).ToArray();
                        method = slots is [var one] ? one : null;
                    }
                    else method = FindVirtual(contract, selected.Slot);
                    if (method == null || method.IsStatic || !method.IsVirtual || method.GenericParameters.Length != 0 ||
                        method.DeclaringType.GenericParameters.Length != 0) return false;
                    abi = _p.Abi.For(method, [], []);
                    if (abi.This is not { Position: 0 } || !ReferenceEquals(Way(IntAt(call, 0)), selected.Object) ||
                        abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray() is not [var descriptor] ||
                        Way(IntAt(call, descriptor.Position)) is not { } hidden ||
                        Peek(hidden) is not SVTable { MethodInfo: true } named ||
                        !ReferenceEquals(named.Object, selected.Object) || named.Slot != selected.Slot ||
                        named.Interface?.Key != selected.Interface?.Key) return false;
                }
                else
                {
                    if (basis == null || !ReferenceEquals(basis.Assembly, _object.Definition?.Assembly) ||
                        invokeField == null || codeField == null || methodField == null ||
                        DelegateFieldObject(value, invokeField) is not { } obj) return false;
                    TypeSig? type = TestedType(obj, value.Block) ?? (Peek(obj) as SVal)?.Type;
                    if (type?.Definition is not { IsDelegate: true } definition || Open(type) || !Nameable(type)) return false;
                    TypeSig[] classes = type is GenericInstSig generic ? generic.Arguments : [];
                    if (classes.Length != definition.GenericParameters.Length) return false;
                    var invokes = definition.Methods.Where(m => m.Name == "Invoke" && !m.IsStatic &&
                        m.IsVirtual && m.GenericParameters.Length == 0).ToArray();
                    if (invokes is not [var invoke]) return false;
                    method = invoke;
                    abi = _p.Abi.For(invoke, classes, []);
                    if (abi.This is not { Position: 0 } || abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray() is not [var descriptor] ||
                        Way(IntAt(call, 0)) is not { } code || Way(IntAt(call, descriptor.Position)) is not { } hidden ||
                        !ReferenceEquals(DelegateFieldObject(code, codeField), obj) ||
                        !ReferenceEquals(DelegateFieldObject(hidden, methodField), obj)) return false;
                }
                bool ordinaryInteger = abi.ReturnType is PrimitiveSig { Element:
                    Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                    Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                    Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U };
                if (!abi.Known || abi.UsesFullGenericSharing || abi.ReturnBuffer != null ||
                    abi.Return is not (ReturnKind.Void or ReturnKind.Integer) ||
                    abi.Return != ReturnKind.Void && (abi.ReturnType.ContainsGenericParameter ||
                        !IsReference(abi.ReturnType) && !(resultUnused && ordinaryInteger)) ||
                    abi.Params.Any(p => p.Pass != PassKind.Integer || p.Count != 1 || p.Size != _ptr || p.Position is < 0 or > 7)) return false;
                discardedInteger |= resultUnused && abi.Return == ReturnKind.Integer && ordinaryInteger;
                foreach (AbiParam argument in abi.Params.Where(p => p.Role == ParamRole.Argument))
                {
                    if (argument.Type is not { } type || !IsReference(type) || type.ContainsGenericParameter ||
                        Way(IntAt(call, argument.Position)) is not { } node) return false;
                    if (node.IsConstValue(0)) continue;
                    TypeSig? actual = Peek(node) switch { SVal v => v.Type, SNewObject n => n.Type, _ => null };
                    if (!ExactDispatchReference(actual, type) && !ExactDispatchReference(TestedType(node, value.Block), type)) return false;
                }
                if (common != null && (!resultUnused && abi.Return != common.Return || abi.Params.Count != common.Params.Count ||
                    abi.Params.Zip(common.Params).Any(p => p.First.Role != p.Second.Role ||
                        p.First.ArgumentIndex != p.Second.ArgumentIndex || p.First.Position != p.Second.Position ||
                        p.First.Pass != p.Second.Pass || p.First.Count != p.Second.Count ||
                        p.First.Size != p.Second.Size || p.First.IsDouble != p.Second.IsDouble))) return false;
                common ??= abi;
                methods.Add(method);
                return methods.Count <= 8;
            }
            finally { active.Remove(value); }
        }
        Node? Way(Node? value)
        {
            var seen = new HashSet<Node>();
            while (value is { Op: Op.Phi, Block: { } owner } && edges.TryGetValue(owner, out int edge))
            {
                if (!seen.Add(value) || value.In.Length != owner.Preds.Count || edge >= value.In.Length) return null;
                value = value.In[edge];
            }
            return value;
        }
        // A discarded scalar return does not distinguish an interface's fast/slow protocols.
        // Even one declaration still needs every original same-object code/MI/argument proof.
        if (!Visit(target) || common == null || methods.Count < 2 && !discardedInteger || Projections(call).Values.Any(p => IsUsed(p) &&
            (common.Return == ReturnKind.Void || p.Imm != CallResult.IntReturn))) return false;
        int extra = (block.Preds.Count - 1) * block.Nodes.Count(n => !n.Dead);
        if (_virtualCallSplitNodes + extra > 256 || !MergedCallPrefixes.Add(call)) return false;
        _virtualCallSplitNodes += extra;
        return true;
    }
}
