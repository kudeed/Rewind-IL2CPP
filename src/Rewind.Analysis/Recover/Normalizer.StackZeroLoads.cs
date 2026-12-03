namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool FoldStoredStackZeros()
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_STACK_ZERO_LOAD_FORWARDING") != null) return false;
        var zeros = StackZeroLoadForwarding.Find(_fn, program.Model.Image);
        foreach (var (load, store) in zeros)
        {
            // Only the read is replaced. The exact original writer and all other effects remain.
            _replace[load] = _b.Const(Rewind.Analysis.Ir.VT.I64, 0);
            load.Dead = true;
        }
        if (zeros.Count == 0) return false;
        ApplyReplacements();
        return true;
    }
}
