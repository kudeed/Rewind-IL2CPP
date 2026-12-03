using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// One complete managed-reference word of an already retained direct aggregate
// result. This neither creates a field view nor reconstructs an aggregate from bits.
internal static class ManagedAggregateReferenceLaneProof
{
    private sealed record Native(Node Node, Op Operation, VT Type, long Immediate,
        object? Auxiliary, Node[] Inputs, Block? Block, ulong Address);

    internal sealed class Witness
    {
        internal required Node Store, Projection, Producer;
        internal required SParts Parts;
        internal required HField Value;
        internal required HLocal Receiver, SourceTarget;
        internal required HAssign SourceAssignment;
        internal required HCall Invocation;
        internal required HBlock Hir;
        internal required Function Function;
        internal required MethodAbi Abi;
        internal required LayoutCalculator Layouts;
        internal required SigFactory Sigs;
        internal required TypeSig Type, ReferenceType;
        internal required Func<bool> Bound, MetadataUnchanged;
        internal required int SourceIndex;
        private Native[] _native = [];
        private List<Part>? _parts;
        private Part[] _leaves = [];
        private HExpr? _this;
        private HExpr[] _arguments = [];
        private TypeSig? _declaring;
        private MethodDef? _method;
        private HVar? _variable;
        private FieldDef? _field;
        private ulong _target;
        private ArgSlot[] _slots = [];
        private Func<bool>? _methodUnchanged;

        internal void Freeze()
        {
            _native = new[] { Store, Projection, Producer }.Select(n => new Native(n,
                n.Op, n.Type, n.Imm, n.Aux, n.In.ToArray(), n.Block, n.Addr)).ToArray();
            _parts = Parts.Parts; _leaves = Parts.Parts.ToArray();
            _this = Invocation.This; _arguments = Invocation.Arguments.ToArray();
            _declaring = Invocation.DeclaringType; _method = Invocation.Method;
            _variable = Receiver.Variable; _field = Value.Field;
            var info = (CallInfo)Producer.Aux!; _target = info.Target; _slots = info.Slots.ToArray();
            _methodUnchanged = ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(Invocation.Method);
        }

        internal bool Unchanged() => _methodUnchanged != null && _methodUnchanged() &&
            ReferenceEquals(Parts.Parts, _parts) && Parts.Parts.SequenceEqual(_leaves) &&
            _native.All(n => !n.Node.Dead && n.Node.Op == n.Operation && n.Node.Type == n.Type &&
                n.Node.Imm == n.Immediate && ReferenceEquals(n.Node.Aux, n.Auxiliary) &&
                ReferenceEquals(n.Node.Block, n.Block) && n.Node.Addr == n.Address &&
                n.Node.In.SequenceEqual(n.Inputs)) &&
            ReferenceEquals(Invocation.Method, _method) && ReferenceEquals(Invocation.This, _this) &&
            ReferenceEquals(Invocation.DeclaringType, _declaring) && Invocation.Arguments.SequenceEqual(_arguments) &&
            ReferenceEquals(Receiver.Variable, _variable) && ReferenceEquals(Value.Field, _field) &&
            Producer.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info &&
            info.Target == _target && info.Slots.SequenceEqual(_slots);
    }

    internal static Witness? Record(Node store, SParts parts, HAssign sourceAssignment,
        HBlock hir, Function function, MethodAbi abi, LayoutCalculator layouts, SigFactory sigs,
        Func<bool> bound, HAssign? destination = null)
    {
        if (store.In.Length != 2 || store.In[1] is not { In.Length: 1 } projection ||
            parts is not { Size: 8, Parts: [{ Offset: 0, Size: 8, Value: HField
                { Object: HLocal receiver, Type: { } referenceType } value }] } ||
            receiver.Type is not { } type || sourceAssignment.Target is not HLocal target ||
            sourceAssignment.Value is not HCall invocation) return null;
        Func<bool>? metadata = ManagedSingleRegisterAggregateStoreBarrierProof.CaptureMetadata(
            layouts, invocation.Method, invocation.Method, type, type);
        if (metadata == null) return null;
        var proof = new Witness { Store = store, Projection = projection, Producer = projection.In[0],
            Parts = parts, Value = value, Receiver = receiver, SourceTarget = target,
            SourceAssignment = sourceAssignment, Invocation = invocation, Hir = hir, Function = function,
            Abi = abi, Layouts = layouts, Sigs = sigs, Type = type, ReferenceType = referenceType,
            Bound = bound, MetadataUnchanged = metadata, SourceIndex = hir.Statements.IndexOf(sourceAssignment) };
        if (!Validate(proof, destination)) return null;
        proof.Freeze();
        return Valid(proof, destination) ? proof : null;
    }

    internal static bool Valid(Witness proof, HAssign? destination = null) =>
        proof.Unchanged() && Validate(proof, destination);

    private static bool Validate(Witness p, HAssign? destination)
    {
        if (!p.Bound() || !p.MetadataUnchanged() ||
            !ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) ||
            p.Projection is not { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null,
                Imm: CallResult.IntReturn, In.Length: 1, Block: { } block } ||
            !ReferenceEquals(p.Projection.In[0], p.Producer) ||
            p.Producer is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0 } ||
            p.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, Addr: > 0, In.Length: 2 } ||
            !ReferenceEquals(p.Store.In[1], p.Projection) ||
            !ReferenceEquals(p.Producer.Block, block) || !ReferenceEquals(p.Store.Block, block) ||
            !p.Function.Blocks.Contains(block) || !block.Nodes.Contains(p.Projection) ||
            p.Hir.Scope != block.Scope ||
            !WholeAggregateCallArgumentProof.DirectMethod(p.Producer, p.Invocation.Method) ||
            !WholeAggregateCallArgumentProof.ReturnContract(p.Type, p.Invocation.Method, p.Abi) ||
            p.Invocation.Virtual || p.Invocation.Constrained != null || p.Invocation.Alternatives.Count != 0 ||
            p.Invocation.ReceiverIndependentTarget != null || p.Invocation.MethodArguments.Length != 0 ||
            p.Invocation.Arguments.Length != p.Invocation.Method.Parameters.Length ||
            (p.Invocation.Method.IsStatic ? p.Invocation.This != null : p.Invocation.This == null) ||
            p.Invocation.DeclaringType != null && p.Invocation.DeclaringType != p.Invocation.Method.DeclaringType.Sig ||
            p.Invocation.Type != p.Type || !ReferenceEquals(p.SourceAssignment.Value, p.Invocation) ||
            !ReferenceEquals(p.SourceAssignment.Target, p.SourceTarget) ||
            p.SourceAssignment.Address != p.Producer.Addr || p.SourceTarget.Type != p.Type ||
            !ReferenceEquals(p.SourceTarget.Variable, p.Receiver.Variable) ||
            p.Receiver.Type != p.Type || p.Receiver.Variable.Type != p.Type || !p.Receiver.Variable.AddressTaken ||
            !ReferenceEquals(p.Value.Object, p.Receiver) || p.Value.DeclaringType != p.Type ||
            p.Value.Type != p.ReferenceType || !ManagedReference(p.ReferenceType) ||
            p.Parts is not { Size: 8, Parts: [{ Offset: 0, Size: 8 } part] } ||
            !ReferenceEquals(part.Value, p.Value) || !Layout(p)) return false;
        int called = block.Nodes.IndexOf(p.Producer), projected = block.Nodes.IndexOf(p.Projection),
            stored = block.Nodes.IndexOf(p.Store);
        if (called < 0 || projected <= called || stored <= projected) return false;
        for (int i = called + 1; i < stored; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        if (p.SourceIndex < 0 || p.SourceIndex >= p.Hir.Statements.Count ||
            !ReferenceEquals(p.Hir.Statements[p.SourceIndex], p.SourceAssignment)) return false;
        if (destination == null) return p.Hir.Statements.Count == p.SourceIndex + 1;
        return p.SourceIndex + 1 < p.Hir.Statements.Count &&
            ReferenceEquals(p.Hir.Statements[p.SourceIndex + 1], destination) &&
            destination.Address == p.Store.Addr && ReferenceEquals(destination.Value, p.Value);
    }

    private static bool ManagedReference(TypeSig type) => !type.ContainsGenericParameter &&
        type is not ByRefSig and not PointerSig && ParametricReferenceFieldLayout.Reference(type);

    private static bool Layout(Witness p)
    {
        // The current evidence family is an ordinary 16-byte return with one full
        // reference word followed by scalar fields. Nested/generic carriers remain separate.
        if (p.Type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false,
                IsGenericDefinition: false, IsByRefLike: false } definition } ||
            p.Type.ContainsGenericParameter || !ReferenceEquals(definition.Sig, p.Type) ||
            definition.Sizes.InstanceSize is not (0 or 32) ||
            p.Layouts.SizeOf(p.Type) is not { Known: true, Size: 16 } ||
            !ParametricReferenceFieldLayout.CompleteLayout(p.Type, p.Layouts, p.Sigs)) return false;
        TypeLayout layout = p.Layouts.Of(p.Type);
        FieldSlot[] references = layout.Fields.Where(f => ManagedReference(f.Type)).ToArray();
        if (!layout.Known || layout.Size != 16 || references.Length != 1 ||
            references[0] is not { Offset: 0, Size: 8 } reference ||
            !ReferenceEquals(reference.Field, p.Value.Field) || reference.Type != p.ReferenceType ||
            !ReferenceEquals(p.Value.Field.DeclaringType, definition)) return false;
        return layout.Fields.All(f => ReferenceEquals(f.Field, reference.Field) ||
            f.Offset >= 8 && f.Offset + f.Size <= 16 && ScalarTailOccupancy(f, p.Sigs));
    }

    // This is only non-GC occupancy in the already retained return value. The
    // global integer-sibling store rule deliberately does not permit narrow writes.
    // The ordinary carrier's raw field and cached slot must both be canonical I2.
    private static bool ScalarTailOccupancy(FieldSlot field, SigFactory sigs) =>
        ParametricReferenceFieldLayout.Scalar(field.Type) || field.Size == 2 &&
        ReferenceEquals(field.Type, sigs.Primitive(Il2CppTypeEnum.I2)) &&
        ReferenceEquals(field.Field.Type, field.Type);
}
