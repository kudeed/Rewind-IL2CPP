using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private ManagedStoreBarrierProof.Witness? RecordManagedSingleRegisterAggregateStore(Node store, HAssign assignment)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || !_building || _peeking != 0 ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            store.In.Length != 2 || store.In[1] is not { Op: Op.Proj, Type: VT.I64, In.Length: 1 } projection ||
            projection.Imm != CallResult.IntReturn || assignment.Value is not HCall invocation ||
            assignment.Target is not HField { Object: HArg { Index: -1, Type.IsValueType: true }, Type.IsValueType: true } ||
            !ChosenCalls.TryGetValue(projection.In[0], out var chosen) ||
            chosen.Abi.Return != ReturnKind.StructInRegister || chosen.Abi.ReturnSize != 8 ||
            !ExactWholeAggregateMethod(projection.In[0], invocation.Method, chosen.Abi) ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[0], out Node? receiver) ||
            store.Block is not { } block || !_hblock.TryGetValue(block, out HBlock? emitted) ||
            !ReferenceEquals(emitted, _cur)) return null;
        Node producer = projection.In[0];
        MethodAbi sourceAbi = chosen.Abi;
        bool Bound() =>
            _sem.TryGetValue(projection, out Sem? semantic) && semantic is SVal value &&
            ReferenceEquals(value.Expr, invocation) &&
            ExactWholeAggregateMethod(producer, invocation.Method, sourceAbi) &&
            WholeAggregateCallArgumentProof.SameAbi(_abi, new Aapcs64Abi(_m, _p.Layouts).For(_method, [], []));
        var proof = ManagedSingleRegisterAggregateStoreBarrierProof.Record(store, assignment,
            receiver, _method, _abi, sourceAbi, _fn, _cur, _hblock.Values.ToArray(),
            _p.Layouts, _m.Sigs, Bound);
        return proof == null ? null : new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
            { SingleRegisterAggregateStore = proof };
    }
}
