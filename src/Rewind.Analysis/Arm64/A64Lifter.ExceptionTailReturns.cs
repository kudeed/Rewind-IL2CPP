using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // A void handler can finish by tail-branching to the same runtime end-catch
    // import handled by LiftUnwindCall. This is the BL end-catch; RET boundary:
    // the managed catch supplies its lifetime, and no return register is a value.
    private bool LiftVoidEndCatchTail(in A64Instruction instruction)
    {
        if (instruction.Op != A64Op.B || _endCatch == 0 || instruction.Target != _endCatch ||
            _block.Scope < 0 || (_block.Scope & 1) == 0 ||
            _ctx.ReturnOf(_fn.Address) != CallReturn.Void)
            return false;
        Clobber();
        _b.Raw(Op.Return, VT.None, ReturnValues());
        return true;
    }
}
