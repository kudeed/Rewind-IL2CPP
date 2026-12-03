using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record UncheckedDelegateView(Node Object, MethodInst Reinterpretation,
        TypeSig DelegateType, MethodDef Invoke, TypeSig[] ClassArguments);
    private readonly Dictionary<Node, UncheckedDelegateView> _uncheckedDelegateViews = [];
    private readonly HashSet<Node> _uncheckedDelegateParts = [];

    private void PlanUncheckedDelegateViews()
    {
        // CheckedArithmetic records overflow predicates (AddOvf*, etc.), not the ordinary Add node.
        // A method containing any such check stays on the native read path; do not move its NRE.
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Format != ImageFormat.Elf ||
            _l.Normalization.ReferenceReinterpretations.Count == 0 ||
            _l.Normalization.CheckedArithmetic.Count != 0 ||
            _m.FindType("System.Delegate") is not { } basis ||
            !ReferenceEquals(basis.Assembly, _object.Definition?.Assembly)) return;
        FieldDef? Field(string name)
        {
            FieldDef[] fields = basis.Fields.Where(f => !f.IsStatic && f.Name == name &&
                f.Offset >= _header && _p.Layouts.SizeOf(f.Type) is { Known: true, Size: 8 }).ToArray();
            return fields is [var field] ? field : null;
        }
        if (Field("invoke_impl") is not { } invokeField || Field("method_code") is not { } codeField ||
            Field("method") is not { } methodField) return;
        foreach (Block block in _fn.Blocks)
        foreach (Node call in block.Nodes)
        {
            if (call.Dead || block.Scope != -1 || call.Op is not (Op.Call or Op.TailCall) ||
                call.Aux is not CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } info ||
                info.Slots.Count != call.In.Length || info.Slots.Count == 0 ||
                info.Slots[0].Kind != ArgSlotKind.Target ||
                info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 ||
                info.Slots.Distinct().Count() != info.Slots.Count ||
                DelegateFieldObject(call.In[0], invokeField) is not { } obj ||
                Peek(obj) is not SVal { Type: { } objectType } || objectType.Key != _object.Key) continue;
            UncheckedDelegateView? found = null;
            Node[]? foundParts = null;
            bool ambiguous = false;
            foreach (MethodInst inst in _l.Normalization.ReferenceReinterpretations)
            {
                TypeSig type = inst.MethodArguments[1];
                if (Open(type) || !Nameable(type) || type.Definition is not { IsDelegate: true } declaration) continue;
                TypeSig[] classes = type is GenericInstSig generic ? generic.Arguments : [];
                if (classes.Length != declaration.GenericParameters.Length) continue;
                MethodDef[] invokes = declaration.Methods.Where(m => m.Name == "Invoke" && !m.IsStatic &&
                    m.IsVirtual && m.GenericParameters.Length == 0).ToArray();
                if (invokes is not [var invoke]) continue;
                MethodAbi abi = _p.Abi.For(invoke, classes, []);
                if (!abi.Known || abi.UsesFullySharedRuntime ||
                    abi.This is not { Pass: PassKind.Integer, Count: 1, Size: 8 } self ||
                    abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray() is not [var descriptor] ||
                    descriptor.Pass != PassKind.Integer || descriptor.Count != 1 || descriptor.Size != 8 ||
                    abi.Params.Any(p => p.Role == ParamRole.ReturnBuffer) ||
                    IntAt(call, self.Position) is not { } code ||
                    IntAt(call, descriptor.Position) is not { } method ||
                    !ReferenceEquals(DelegateFieldObject(code, codeField), obj) ||
                    !ReferenceEquals(DelegateFieldObject(method, methodField), obj) ||
                    !UncheckedDelegateInputs(call, abi)) continue;
                Node[] reads = [call.In[0], code, method];
                if (reads.Distinct().Count() != 3 ||
                    !PrivateDelegateReadGroup(call, reads, out Node[] parts)) continue;
                if (found != null && (found.DelegateType.Key != type.Key ||
                    !ReferenceEquals(found.Reinterpretation.Method, inst.Method)))
                { ambiguous = true; break; }
                found = new(obj, inst, type, invoke, classes);
                foundParts = parts;
            }
            if (ambiguous || found == null || foundParts == null ||
                foundParts.Any(n => _uncheckedDelegateParts.Contains(n))) continue;
            _uncheckedDelegateViews.Add(call, found);
            _uncheckedDelegateParts.UnionWith(foundParts);
            // Preserve the original object read. The As operation below uses this captured reference,
            // never a later re-read of the field that happened to supply it.
            if (obj.Op == Op.Load) _materialize.Add(obj);
        }
    }

    private bool UncheckedDelegateInputs(Node call, MethodAbi abi)
    {
        foreach (AbiParam argument in abi.Params)
        {
            if (argument.Role != ParamRole.Argument) continue;
            // Exact managed inputs decide the nominated delegate's contract. Do not infer a reference
            // type from raw native bits, widen an aggregate, or choose between same-width signatures.
            if (argument.Pass != PassKind.Integer || argument.Count != 1 ||
                argument.Type is not { ContainsGenericParameter: false } type ||
                type is ByRefSig or PointerSig || type.IsValueType && type is not PrimitiveSig ||
                IntAt(call, argument.Position) is not { } value ||
                Peek(value) is not SVal { Type: { } actual } || actual.Key != type.Key) return false;
        }
        return true;
    }

    private bool PrivateDelegateReadGroup(Node call, Node[] reads, out Node[] parts)
    {
        parts = [];
        if (call.Block is not { } block) return false;
        int last = block.Nodes.IndexOf(call), first = last;
        var nodes = new HashSet<Node>(reads);
        foreach (Node read in reads)
        {
            if (!ReferenceEquals(read.Block, block) || read.In.Length != 1 ||
                !OrdinaryMetadataPointerLoad(read) || (_m.Image.U32(read.Addr) & 0xFFC00000u) != 0xF9400000u ||
                !_uses.TryGetValue(read, out List<Node>? consumers) ||
                consumers.Any(n => !n.Dead && !ReferenceEquals(n, call))) return false;
            int position = block.Nodes.IndexOf(read);
            if (position < 0 || position >= last) return false;
            first = Math.Min(first, position);
            Node address = read.In[0];
            if (address.Op != Op.Add || address.In.Length != 2 ||
                !_uses.TryGetValue(address, out List<Node>? users) ||
                users.Any(n => !n.Dead && !reads.Contains(n))) return false;
            nodes.Add(address);
        }
        // The native field reads may throw on null. Replacing this private group by Invoke may move
        // that check only over nonthrowing arithmetic, never another load, call, allocation or store.
        for (int index = first; index < last; index++)
        {
            Node node = block.Nodes[index];
            if (node.Dead) continue;
            if (nodes.Contains(node)) continue;
            if (node.IsEffect || node.Op is not (Op.Const or Op.Param or Op.Add or Op.Sub or Op.Mul or
                Op.And or Op.Or or Op.Xor or Op.Shl or Op.ShrS or Op.ShrU or Op.Trunc or Op.SExt or Op.ZExt or
                Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLtU or Op.CmpLeS or Op.CmpLeU)) return false;
        }
        parts = nodes.ToArray();
        return true;
    }

    private bool EmitUncheckedDelegateView(Node call, bool tail)
    {
        if (!_uncheckedDelegateViews.TryGetValue(call, out UncheckedDelegateView? plan)) return false;
        HExpr original = Value(plan.Object);
        if (original.Type?.Key != _object.Key)
        {
            Problem("unchecked delegate view lost its captured object type");
            return false;
        }
        // The exact SDK As<TFrom,TTo>(ref TFrom) intrinsic is ldarg.0; ret. Keeping that declaration
        // preserves the unchecked reference reinterpretation: CastClass would introduce a new throw.
        HVar captured = Temp(_object, VT.I64);
        captured.AddressTaken = true;
        HExpr location = new HLocal(captured) { Type = _object };
        Emit(new HAssign(location, original), call.Addr);
        TypeSig result = _m.Sigs.ByRef(plan.DelegateType);
        HExpr converted = new HCall
        {
            Method = plan.Reinterpretation.Method,
            MethodArguments = plan.Reinterpretation.MethodArguments,
            Arguments = [new HAddressOf(location) { Type = _m.Sigs.ByRef(_object) }],
            Type = result,
        };
        HExpr receiver = new HDeref(converted) { Type = plan.DelegateType };
        BuildDelegateInvoke(call, receiver, plan.Invoke, plan.ClassArguments, tail);
        return true;
    }
}
