using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Register splitting can retain a selected constant displacement as two
    // I32 lanes. Reassemble only the original bit pattern under the identical
    // condition, never an independently selected high/low address or live index.
    private static (Node Condition, long WhenTrue, long WhenFalse)? PackedTwoWayDisplacement(Node value)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_PACKED_FIELD_CHOICE") != null ||
            value.Op != Op.Concat || value.Type != VT.I64 || value.In.Length != 2 ||
            value.In[0].Type != VT.I32 || value.In[1].Type != VT.I32) return null;
        Node low = value.In[1];
        if (low.Op != Op.Select || low.In.Length != 3 ||
            low.In[0].Type != VT.I1 ||
            low.In[1] is not { IsConst: true, Type: VT.I32 } ||
            low.In[2] is not { IsConst: true, Type: VT.I32 }) return null;
        Node condition = low.In[0];
        Node high = value.In[0];
        uint highTrue, highFalse;
        if (high.IsConst)
        {
            highTrue = highFalse = unchecked((uint)high.UImm);
        }
        else
        {
            if (high.Op != Op.Trunc || high.In.Length != 1 ||
                high.In[0] is not { Op: Op.ShrU, Type: VT.I64, In.Length: 2 } shift ||
                !shift.In[1].IsConstValue(32) ||
                shift.In[0] is not { Op: Op.Select, Type: VT.I64, In.Length: 3 } selected ||
                !ReferenceEquals(selected.In[0], condition) ||
                selected.In[1] is not { IsConst: true, Type: VT.I64 } ||
                selected.In[2] is not { IsConst: true, Type: VT.I64 }) return null;
            highTrue = unchecked((uint)(selected.In[1].UImm >> 32));
            highFalse = unchecked((uint)(selected.In[2].UImm >> 32));
        }
        ulong whenTrue = ((ulong)highTrue << 32) | unchecked((uint)low.In[1].UImm);
        ulong whenFalse = ((ulong)highFalse << 32) | unchecked((uint)low.In[2].UImm);
        return (condition, unchecked((long)whenTrue), unchecked((long)whenFalse));
    }
}
