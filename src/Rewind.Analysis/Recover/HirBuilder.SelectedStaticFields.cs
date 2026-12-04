using System.Runtime.CompilerServices;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

[assembly: InternalsVisibleTo("SelectedStaticFieldSmoke")]

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Keep a conditional address inside one proven static block attached to
    /// its two real fields. A later whole-field load becomes HSelect of field
    /// values, so only the selected field is read at the native read site.
    /// </summary>
    private Sem? SelectedStaticFieldAddress(Node choice)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_SELECTED_STATIC_FIELDS") != null ||
            _m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            choice is not { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null, In.Length: 3,
                Block: { Scope: -1 } block } || choice.Addr == 0 ||
            choice.In[0].Type != VT.I1 || choice.In[1].Type != VT.I64 || choice.In[2].Type != VT.I64 ||
            _materialize.Contains(choice) || !_uses.TryGetValue(choice, out List<Node>? uses) ||
            uses.Count != 1 || uses[0] is not { Op: Op.Load, Dead: false, Aux: null, In.Length: 1 } read ||
            !ReferenceEquals(read.In[0], choice) || !ReferenceEquals(read.Block, block) || read.Addr == 0 ||
            read.Type is not (VT.I32 or VT.I64) ||
            CaptureMetadataStaticPath(choice.In[1]) is not { Steps.Length: 1 } first ||
            CaptureMetadataStaticPath(choice.In[2]) is not { Steps.Length: 1 } second ||
            !ReferenceEquals(first.Root, second.Root) || first.RootIdentity != second.RootIdentity ||
            first.Root.Op != Op.SlotValue || first.Owner.Key != second.Owner.Key ||
            first.Owner is not TypeDefSig { Definition: { IsValueType: false, IsInterface: false,
                GenericParameters.Length: 0 } owner } ||
            !ReferenceEquals(owner, _method.DeclaringType) || _method.IsGenericDefinition ||
            first.Root.UImm == 0 || _m.ResolveUsageSlot(first.Root.UImm) is not
                { Kind: UsageKind.TypeInfo, Type: { } slotOwner } || slotOwner.Key != first.Owner.Key ||
            first.Steps[0].Role != "Il2CppClass.static_fields" ||
            !ReferenceEquals(first.Steps[0].Load, second.Steps[0].Load) ||
            first.FieldOffset == second.FieldOffset)
            return null;

        Node storage = first.Steps[0].Load;
        if (!ReferenceEquals(storage.Block, block)) return null;
        int origin = block.Nodes.IndexOf(storage), select = block.Nodes.IndexOf(choice), load = block.Nodes.IndexOf(read);
        if (origin < 0 || select <= origin || load <= select) return null;
        // The original initialized static-block snapshot and the chosen field
        // read may not cross an observable operation, exception edge or call.
        for (int i = origin + 1; i < load; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return null;

        int size = read.Type.Bytes();
        List<FieldSlot> layout = _p.Layouts.Statics(first.Owner);
        HField? Field(int offset)
        {
            FieldSlot[] touching = layout.Where(f => (long)f.Offset < (long)offset + size &&
                (long)offset < (long)f.Offset + f.Size).ToArray();
            if (offset < 0 || touching.Length != 1) return null;
            FieldSlot field = touching[0];
            if (field.Offset != offset || field.Size != size || field.Field.Offset != offset ||
                !field.Field.IsStatic || field.Field.IsLiteral || field.Field.IsThreadStatic ||
                !ReferenceEquals(field.Field.DeclaringType, owner) ||
                owner.Fields.Count(f => ReferenceEquals(f, field.Field)) != 1 ||
                field.Type.Key != field.Field.Type.Key ||
                field.Type is not PrimitiveSig scalar ||
                scalar.Element is not (Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8) ||
                scalar.SizeOf(_ptr) != size)
                return null;
            return new HField { Object = null, Field = field.Field, DeclaringType = first.Owner, Type = field.Type };
        }

        HField? left = Field(first.FieldOffset), right = Field(second.FieldOffset);
        if (left == null || right == null || left.Type!.Key != right.Type!.Key) return null;
        TypeSig reference = _m.Sigs.ByRef(left.Type);
        var pointer = new HSelect(Condition(choice.In[0]),
            new HAddressOf(left) { Type = reference }, new HAddressOf(right) { Type = reference })
            { Type = reference };
        // Keep addresses until LoadSem handles the native load. This does not
        // speculate two reads or treat a static-fields pointer as scalar data.
        return new SVal(pointer);
    }
}
