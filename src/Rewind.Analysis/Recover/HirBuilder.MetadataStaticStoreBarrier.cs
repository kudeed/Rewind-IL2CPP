using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private MetadataStaticStoreBarrierProof.Witness? _metadataStaticStoreBarrier;

    private MetadataStaticStoreBarrierProof.Witness? RecordMetadataStaticStoreBarrier(Node store, HAssign assignment)
    {
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
            _cur.Statements.Count == 0 || !ReferenceEquals(_cur.Statements[^1], assignment) ||
            assignment.Target is not HField { Object: null } || store.In.Length != 2 ||
            CaptureMetadataStaticPath(store.In[0]) is not { } path ||
            !MetadataStaticSource(store, assignment, out HExpr? value, out MethodAbi? abi,
                out ManagedAllocatedReferenceSourceProof.Witness? allocated)) return null;
        return MetadataStaticStoreBarrierProof.Record(store, assignment, value!, path, abi,
            _p.Layouts, _m.Sigs, _fn, _cfg, allocated);
    }

    private bool CanElideMetadataStaticStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        if (_metadataStaticStoreBarrier is not { } proof || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android ||
            !MetadataStaticSource(proof.Store, proof.Assignment, out HExpr? value, out MethodAbi? abi,
                out ManagedAllocatedReferenceSourceProof.Witness? allocated) ||
            (proof.AllocatedSource == null ? allocated != null :
                allocated == null || !ReferenceEquals(proof.AllocatedSource.Symbol, allocated.Symbol)) ||
            !ManagedRetainedReferenceStoreBarrierProof.SameExpression(proof.ValueBinding, value!) ||
            !ReferenceEquals(proof.SourceCallAbi, abi)) return false;
        return MetadataStaticStoreBarrierProof.CanElide(proof, call, address, _cur, managedVoid, IsUsed,
            CaptureMetadataStaticPath);
    }

    private bool MetadataStaticSource(Node store, HAssign assignment, out HExpr? value, out MethodAbi? abi,
        out ManagedAllocatedReferenceSourceProof.Witness? allocated)
    {
        abi = null;
        if (!RetainedReferenceStoreSource(store, assignment, out value, out allocated)) return false;
        if (assignment.Value is HConst { Value: null } && store.In[1] is { Op: Op.Const, In.Length: 0, UImm: 0 })
            value = assignment.Value;
        if (assignment.Value is not HCall invocation) return true;
        if (store.In[1] is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } projection ||
            !ChosenCalls.TryGetValue(projection.In[0], out var chosen) ||
            !ReferenceEquals(chosen.Method, invocation.Method)) return false;
        abi = chosen.Abi;
        return true;
    }

    private MetadataStaticStoreBarrierProof.Path? CaptureMetadataStaticPath(Node address)
    {
        if (!ManagedRetainedReferenceStoreBarrierProof.TryAddress(address, out Node data, out long fieldOffset) ||
            fieldOffset is < 0 or > 65536) return null;
        var steps = new List<MetadataStaticStoreBarrierProof.Step>();
        var visited = new HashSet<Node>();
        Node? root = null;
        string? rootIdentity = null;
        Sem? Walk(Node node, int depth)
        {
            if (depth > 12 || node.Dead || node.Type != VT.I64 || !visited.Add(node)) return null;
            Sem? result;
            if (node is { Op: Op.Param, Aux: null, In.Length: 0 } && TryOwnMethodInfoRoot(node, out SMethod? method))
            {
                root = node; rootIdentity = MetadataMethodIdentity(method!);
                return method;
            }
            if (node is { Op: Op.SlotValue, Aux: null, In.Length: 0 } && node.UImm != 0 && node.UImm % 8 == 0 &&
                SlotSem(node) is SKlass slot && ExactMetadataOwner(slot.Type))
            {
                if (_sem.TryGetValue(node, out Sem? prior) && !SameMetadataValue(prior, slot)) return null;
                root = node; rootIdentity = "TypeInfo:" + slot.Type.Key;
                return slot;
            }
            if (node is not { Op: Op.Load, Aux: null, In.Length: 1, Block: not null } || node.Addr == 0 ||
                !ManagedRetainedReferenceStoreBarrierProof.TryAddress(node.In[0], out Node parent, out long offset) ||
                offset is < 0 or > int.MaxValue || Walk(parent, depth + 1) is not { } basis) return null;
            string role, identity;
            switch (basis)
            {
                case SMethod owner when offset == (_m.Version >= MetaVersion.V29_0 ? 4 : 3) * _ptr:
                {
                    TypeSig[] arguments = owner.Inst?.ClassArguments ?? [];
                    TypeSig type = arguments.Length == 0 ? owner.Method.DeclaringType.Sig :
                        _m.Sigs.GenericInst(owner.Method.DeclaringType, arguments);
                    if (!ExactMetadataOwner(type)) return null;
                    result = new SKlass(type); role = "MethodInfo.klass"; identity = type.Key;
                    break;
                }
                case SKlass { Type: GenericInstSig instance } when offset == _p.Klass.RgctxData:
                {
                    if (_p.Klass.RgctxData <= 0 || !ExactMetadataOwner(instance)) return null;
                    var items = _m.RgctxOf(instance.Definition.Assembly.ImageName, instance.Definition.Token);
                    if (items.Count == 0) return null;
                    result = new SRgctx(items, instance.Arguments, []);
                    role = "Il2CppClass.rgctx_data"; identity = instance.Key;
                    break;
                }
                case SRgctx context when offset % _ptr == 0:
                {
                    long index = offset / _ptr;
                    if (index >= context.Items.Count || context.Items[(int)index].Kind != RgctxKind.Class ||
                        RgctxValue(context, (int)index) is not SKlass klass || !ExactMetadataOwner(klass.Type)) return null;
                    result = klass; role = "RGCTXData.class"; identity = klass.Type.Key;
                    break;
                }
                case SKlass klass when offset == _p.Klass.StaticFields:
                    if (_p.Klass.StaticFields <= 0 || !ExactMetadataOwner(klass.Type)) return null;
                    result = new SStatics(klass.Type); role = "Il2CppClass.static_fields"; identity = klass.Type.Key;
                    break;
                default: return null;
            }
            // Never turn an ordinary pointer/unknown load into metadata merely
            // because it has the same end type. Every intermediate role agrees
            // with any semantic binding already established by the builder.
            if (_sem.TryGetValue(node, out Sem? known) && !SameMetadataValue(known, result)) return null;
            steps.Add(new(node, MetadataStaticStoreBarrierProof.Capture(node), (int)offset, role, identity));
            return result;
        }
        if (Walk(data, 0) is not SStatics storage || root == null || rootIdentity == null || steps.Count == 0)
            return null;
        return new(root, MetadataStaticStoreBarrierProof.Capture(root), rootIdentity, steps.ToArray(), storage.Type, (int)fieldOffset);
    }

    private bool TryOwnMethodInfoRoot(Node node, out SMethod? method)
    {
        method = null;
        // Keep the original parameterless factory rule. The separate incoming
        // reference rule proves every physical argument before locating MethodInfo;
        // it does not make a bare T or the global ABI classifier known.
        bool incomingReferences = _method.Parameters.Length != 0 && IncomingReferenceMethodInfo(node);
        if (!_method.IsStatic || !incomingReferences && (_method.Parameters.Length != 0 || _abi.UsesFullySharedRuntime ||
            _abi.UsesFullySharedReturnBuffer || _abi.ReturnBuffer != null || _abi.Params.Count != 1 ||
            _abi.Params[0] is not { Role: ParamRole.MethodInfo, Pass: PassKind.Integer, Position: 0, Size: 8, Count: 1 } ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[0], out Node? parameter) || !ReferenceEquals(parameter, node)) ||
            !_sem.TryGetValue(node, out Sem? semantic) || semantic is not SMethod own ||
            !ReferenceEquals(own.Method, _method) ||
            !ArgumentsMatch(_l.ClassArguments, _method.DeclaringType.GenericParameters.Length) ||
            !ArgumentsMatch(_l.MethodArguments, _method.GenericParameters.Length) ||
            own.Inst != null && !ReferenceEquals(own.Inst.Method, _method) ||
            !SameMetadataArguments(own.Inst?.ClassArguments ?? [], _l.ClassArguments) ||
            !SameMetadataArguments(own.Inst?.MethodArguments ?? [], _l.MethodArguments)) return false;
        if (!incomingReferences && !_abi.Known && !(_abi is { Return: ReturnKind.Integer, ReturnSize: 8, ReturnCount: 1 } &&
            ReferenceConstrainedStaticLayout.Reference(_abi.ReturnType) &&
            _abi.ReturnType.Key == _m.Sigs.Substitute(_method.ReturnType, _l.ClassArguments, _l.MethodArguments).Key)) return false;
        method = own;
        return true;
    }

    private static bool ArgumentsMatch(TypeSig[] arguments, int count) =>
        arguments.Length == count && arguments.All(a => ParametricReferenceFieldLayout.Signature(a));

    private static bool ExactMetadataOwner(TypeSig type) => ParametricReferenceFieldLayout.OwnerSignature(type) &&
        type.Definition is { IsValueType: false, IsInterface: false } definition &&
        (definition.GenericParameters.Length == 0 || type is GenericInstSig);

    private static bool SameMetadataArguments(TypeSig[] first, TypeSig[] second) => first.Length == second.Length &&
        first.Select(t => t.Key).SequenceEqual(second.Select(t => t.Key));

    private static string MetadataMethodIdentity(SMethod method) =>
        "MethodInfo:" + method.Method.DeclaringType.Assembly.ImageName + ":" + method.Method.Token.ToString("X8") +
        ":C[" + string.Join(",", (method.Inst?.ClassArguments ?? []).Select(t => t.Key)) +
        "]:M[" + string.Join(",", (method.Inst?.MethodArguments ?? []).Select(t => t.Key)) + "]";

    private static bool SameMetadataValue(Sem first, Sem second) => (first, second) switch
    {
        (SKlass a, SKlass b) => a.Type.Key == b.Type.Key,
        (SStatics a, SStatics b) => a.Type.Key == b.Type.Key,
        (SRgctx a, SRgctx b) => ReferenceEquals(a.Items, b.Items) &&
            SameMetadataArguments(a.ClassArguments, b.ClassArguments) && SameMetadataArguments(a.MethodArguments, b.MethodArguments),
        _ => false,
    };
}
