using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed class SOriginalInvoker(SMethod method) : Sem
    {
        public SMethod Method = method;
    }

    // InvokerMethod(code, MethodInfo*, receiver, void** args, result) has a
    // different signature from the method it invokes. Never feed it to BuildCall.
    private bool OriginalInvokerInputs(Node call, Sem target, out SMethod method, out Node[] stores, out HExpr? receiver)
    {
        method = null!;
        stores = [];
        receiver = null;
        if (target is not SOriginalInvoker invoker ||
            IntAt(call, 0) is not { } codeNode || Eval(codeNode) is not SMethodCode code ||
            !SameMetadata(new SMethod(code.Method, code.Inst), invoker.Method) ||
            IntAt(call, 1) is not { } record || Eval(record) is not SMethod descriptor ||
            !SameMetadata(descriptor, invoker.Method) ||
            IntAt(call, 2) is not { } instance ||
            IntAt(call, 3) is not { } array || !IsFrameAddress(array, out int start) ||
            invoker.Method.Method.Parameters.Length is > 16) return false;
        if (invoker.Method.Method.IsStatic)
        {
            if (!instance.IsConstValue(0)) return false;
        }
        else
        {
            // The original invoker's third argument is its object receiver.
            // A value-type receiver has a different boxed/unboxed contract;
            // require the exact instantiated reference owner here.
            TypeSig[] ownerArguments = invoker.Method.Inst?.ClassArguments ?? [];
            TypeSig owner = ownerArguments.Length == 0 ? invoker.Method.Method.DeclaringType.Sig :
                _m.Sigs.GenericInst(invoker.Method.Method.DeclaringType, ownerArguments);
            if (!IsReference(owner) || Eval(instance) is not SVal { Expr: { } value } ||
                value.Type?.Key != owner.Key) return false;
            receiver = value;
        }
        method = invoker.Method;
        stores = new Node[method.Method.Parameters.Length];
        for (int index = 0; index < stores.Length; index++)
        {
            long offset = (long)start + index * _ptr;
            Node? found = null;
            List<Node> nodes = call.Block!.Nodes;
            for (int i = nodes.IndexOf(call) - 1; i >= 0; i--)
            {
                Node node = nodes[i];
                if (node.Dead) continue;
                if (node.Op is Op.Call or Op.TailCall) break;
                if (node.Op != Op.Store) continue;
                // An unknown store may alias the argument table. A partial or
                // overlapping write cannot establish one complete pointer.
                if (!IsFrameAddress(node.In[0], out int at)) break;
                int width = node.In[1].Type.Bytes();
                if (at >= offset + _ptr || offset >= (long)at + width) continue;
                if (at == offset && width == _ptr) found = node;
                break;
            }
            if (found == null) return false;
            stores[index] = found;
        }
        return true;
    }

    private void PlanOriginalInvokers()
    {
        foreach (Block block in _fn.Blocks)
            foreach (Node call in block.Nodes)
            {
                if (call.Dead || call.Op != Op.Call || call.Aux is not CallInfo { Indirect: true } ||
                    MetadataInput(call.In[0], new HashSet<Node>()) is not SOriginalInvoker invoker ||
                    !OriginalInvokerInputs(call, invoker, out SMethod method, out Node[] stores, out _)) continue;
                TypeSig[] classes = method.Inst?.ClassArguments ?? [], arguments = method.Inst?.MethodArguments ?? [];
                for (int i = 0; i < stores.Length; i++)
                {
                    TypeSig type = _m.Sigs.Substitute(method.Method.Parameters[i].Type, classes, arguments);
                    // Reference entries contain the object itself, value entries
                    // contain an address. Keep the original reference snapshot.
                    if (!IsReference(type) || !IsFrameAddress(stores[i].In[0], out int at)) continue;
                    if (!_frameTypes.TryGetValue(at, out TypeSig? existing) || existing.Key == type.Key)
                        _frameTypes[at] = type;
                }
            }
    }

    private bool TryEmitOriginalInvoker(Node call, Sem target, bool tail)
    {
        if (tail || !OriginalInvokerInputs(call, target, out SMethod method, out Node[] stores, out HExpr? receiver)) return false;
        TypeSig[] classes = method.Inst?.ClassArguments ?? [], arguments = method.Inst?.MethodArguments ?? [];
        TypeSig result = _m.Sigs.Substitute(method.Method.ReturnType, classes, arguments);
        if (result is ByRefSig || method.Method.Parameters.Any(p => p.Type is ByRefSig)) return false;
        var values = new HExpr[stores.Length];
        for (int i = 0; i < stores.Length; i++)
        {
            TypeSig type = _m.Sigs.Substitute(method.Method.Parameters[i].Type, classes, arguments);
            HExpr? value = IsReference(type) ? LocationOf(stores[i].In[0], type) : LocationOf(stores[i].In[1], type);
            if (value?.Type?.Key != type.Key) return false;
            values[i] = value;
        }
        HExpr? destination = null;
        if (!result.IsVoid)
        {
            if (IntAt(call, 4) is not { } output || (destination = LocationOf(output, result))?.Type?.Key != result.Key) return false;
        }
        var invocation = new HCall
        {
            Method = method.Method,
            This = receiver,
            DeclaringType = classes.Length == 0 ? null : _m.Sigs.GenericInst(method.Method.DeclaringType, classes),
            MethodArguments = arguments,
            Arguments = values,
            Type = result,
        };
        if (destination == null) Emit(new HEval(invocation), call.Addr);
        else Emit(new HAssign(destination, invocation), call.Addr);
        RecordOriginalInvokerInputProof(call, stores, values.Select(v => v.Type!).ToArray(), result);
        _h.Notes.Add($"Original MethodInfo invoker and argument-table contract retained at 0x{call.Addr:X}");
        return true;
    }
}
