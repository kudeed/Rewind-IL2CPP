using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    private bool ResolveEarlyReferenceParks(Function fn, MethodAbi abi)
    {
        Func<Node, int, bool> exceptionEdge;
        if (fn.ExceptionInputs is { } inputs)
            exceptionEdge = (call, region) => inputs.MayReachHandler(fn, call, region);
        else if (fn.Problems.Count == 0 && fn.TryRegions.Count == 0 && _program.Model.Image is ElfImage image &&
                 image.TryGetLsdaFreeUnwindRange(fn.Address, out FunctionRange range) && !range.Chained &&
                 range.Start == fn.Address && range.End == fn.End)
            exceptionEdge = static (_, _) => false; // Positive no-local-handler proof, not a NoThrow claim.
        else return false;

        // Until complete callee capture proofs are integrated, every call that can touch a
        // parking cell rejects the early substitution. A bounded extent alone cannot end a
        // pointer's lifetime. Interface dispatch receives no stronger contract here.
        return ParkedAddresses.Run(fn, EscapeExtent, exceptionEdge,
            entryReferences: EntryReferences(fn, abi));
    }

    private static HashSet<Node> EntryReferences(Function fn, MethodAbi abi)
    {
        var references = new HashSet<Node>();
        if (!abi.Known || fn.Regs.SharedPositions) return references;
        foreach (AbiParam parameter in abi.Params)
        {
            if (parameter.Count != 1 || parameter.Pass is not (PassKind.Integer or PassKind.Indirect) ||
                fn.Regs.IsStackPosition(parameter.Position) || abi.Params.Count(p => p.Position == parameter.Position) != 1) continue;
            // These are exactly the single-word identities BindParameters supplies as SRef/SMethod.
            // In particular, an unconstrained full-sharing value or an ordinary pointer is not enough.
            bool reference = parameter.Role switch
            {
                ParamRole.This => parameter.Type?.Definition is { IsValueType: true },
                ParamRole.Argument => parameter.Type != null && (parameter.Pass == PassKind.Indirect || parameter.Type is ByRefSig),
                ParamRole.ReturnBuffer => parameter.Type != null,
                ParamRole.MethodInfo => true,
                _ => false
            };
            if (!reference) continue;
            int register = fn.Regs.IntRegisterOf(parameter.Position);
            if (register >= 0 && register < fn.Regs.IntArgs.Length &&
                fn.Params.TryGetValue(fn.Regs.IntArgs[register], out Node? node) && node is { Op: Op.Param, Type: VT.I64, Dead: false })
                references.Add(node);
        }
        return references;
    }
}
