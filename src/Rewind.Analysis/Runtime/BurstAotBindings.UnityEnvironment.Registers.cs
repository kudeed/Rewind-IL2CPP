using Rewind.Analysis.Arm64;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // GP effects are separate from similarly numbered SIMD registers. Compare/exclusive
    // instructions also have different result fields from ordinary Rd-producing operations.
    private static bool UnityCoreWrites(A64Instruction op, byte register) => op.Op switch
    {
        A64Op.Cas => op.Ra == register,
        A64Op.Casp => op.Ra == register || op.Ra + 1 == register,
        A64Op.Ldxp or A64Op.Ldaxp => op.Rd == register || op.Imm2 == register,
        A64Op.Invalid or A64Op.Unknown or A64Op.Sys or A64Op.Svc or A64Op.Vector => false,
        _ => A64Cfg.Writes(op, register),
    };

    private static bool UnityAtomicReads(A64Instruction op, byte register)
    {
        if (op.Rn == register) return true;
        return op.Op switch
        {
            A64Op.Stlr or A64Op.Stxr or A64Op.Stlxr => op.Rd == register,
            A64Op.Stxp or A64Op.Stlxp => op.Rd == register || op.Imm2 == register,
            A64Op.Cas => op.Ra == register || op.Rd == register,
            A64Op.Casp => op.Ra == register || op.Ra + 1 == register ||
                op.Rd == register || op.Rd + 1 == register,
            A64Op.Swp or A64Op.LdAdd or A64Op.LdClr or A64Op.LdEor or A64Op.LdSet or
                A64Op.LdSmax or A64Op.LdSmin or A64Op.LdUmax or A64Op.LdUmin => op.Ra == register,
            _ => false,
        };
    }

    private static bool UnityAtomicStores(A64Instruction op) => op.Op is not
        (A64Op.Ldxr or A64Op.Ldaxr or A64Op.Ldar or A64Op.Ldxp or A64Op.Ldaxp);

    private static int UnityAtomicBytes(A64Instruction op) => op.Op switch
    {
        // CASP's encoded size field is one or two, denoting a pair of four/eight-byte words.
        A64Op.Casp => op.Size * 8,
        A64Op.Ldxp or A64Op.Ldaxp or A64Op.Stxp or A64Op.Stlxp => op.Size * 2,
        _ => op.Size,
    };
}
