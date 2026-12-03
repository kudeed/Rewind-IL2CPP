using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A metadata-only slow call can cause a reload of a managed data field.
    // A store to another range of the identical SSA address base does not
    // change that field. No relationship between different pointer values is
    // assumed, and the surrounding matcher still proves the original service,
    // exact hot/cold values, scopes and every intervening effect.
    private static bool ClassInitSameBaseStoreDisjoint(Node read, Node write, Func<Node, Node> resolve)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_CLASS_INIT_SAME_BASE_STORE") != null ||
            read.Op != Op.Load || read.In.Length != 1 ||
            write.Op != Op.Store || write.In.Length != 2) return false;
        int readSize = read.Type.Bytes(), writeSize = write.In[1].Type.Bytes();
        if (readSize is <= 0 or > 16 || writeSize is <= 0 or > 16 ||
            !Address(read.In[0], out Node readBase, out long readAt) ||
            !Address(write.In[0], out Node writeBase, out long writeAt) ||
            !ReferenceEquals(readBase, writeBase)) return false;
        try
        {
            long readEnd = checked(readAt + readSize), writeEnd = checked(writeAt + writeSize);
            // The represented offsets and both ranges must fit within one
            // signed half of the address space, excluding modular aliases.
            long low = Math.Min(readAt, writeAt), high = Math.Max(readEnd, writeEnd);
            _ = checked(high - low);
            return readEnd <= writeAt || writeEnd <= readAt;
        }
        catch (OverflowException) { return false; }

        bool Address(Node node, out Node basis, out long offset)
        {
            basis = resolve(node); offset = 0;
            for (int depth = 0; depth < 32; depth++)
            {
                if (basis.Type != VT.I64) return false;
                Node next; long delta;
                if (basis.Op == Op.Add && basis.In.Length == 2 && resolve(basis.In[1]).IsConst)
                { next = basis.In[0]; delta = IrBuilder.SImm(resolve(basis.In[1])); }
                else if (basis.Op == Op.Add && basis.In.Length == 2 && resolve(basis.In[0]).IsConst)
                { next = basis.In[1]; delta = IrBuilder.SImm(resolve(basis.In[0])); }
                else if (basis.Op == Op.Sub && basis.In.Length == 2 && resolve(basis.In[1]).IsConst)
                {
                    long amount = IrBuilder.SImm(resolve(basis.In[1]));
                    if (amount == long.MinValue) return false;
                    next = basis.In[0]; delta = -amount;
                }
                else return !basis.IsConst && basis.Op != Op.Undef;
                try { offset = checked(offset + delta); }
                catch (OverflowException) { return false; }
                basis = resolve(next);
            }
            return false;
        }
    }
}
