namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // Only actual GP operands of decoded scalar instructions may carry the
    // borrowed address. Unused A64Instruction fields remain their default 0;
    // they are not implicit reads of x0. E.g. CMP is SubReg with Rn/Rm only,
    // and a 32-bit AddImm reads only Rn even when memcpy's x0 result is live.
    // This does not permit arithmetic or comparisons on a real borrowed
    // input: every actual source remains checked. BFM also reads old Rd.
    private static bool LandingScalarReadsAddress(A64Instruction instruction, Func<byte, bool> hasAddress) =>
        instruction.Op switch
        {
            A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm or
                A64Op.Sbfm or A64Op.Ubfm or A64Op.Rbit or A64Op.Rev16 or A64Op.Rev32 or
                A64Op.Rev or A64Op.Clz or A64Op.Cls or A64Op.CcmpImm or A64Op.CcmnImm =>
                hasAddress(instruction.Rn),
            A64Op.Bfm => hasAddress(instruction.Rn) || hasAddress(instruction.Rd),
            A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt or
                A64Op.And or A64Op.Bic or A64Op.Orr or A64Op.Orn or A64Op.Eor or A64Op.Eon or
                A64Op.Adc or A64Op.Sbc or A64Op.CcmpReg or A64Op.CcmnReg or
                A64Op.Csel or A64Op.Csinc or A64Op.Csinv or A64Op.Csneg or
                A64Op.Udiv or A64Op.Sdiv or A64Op.Lslv or A64Op.Lsrv or A64Op.Asrv or A64Op.Rorv or
                A64Op.Extr or A64Op.Smulh or A64Op.Umulh =>
                hasAddress(instruction.Rn) || hasAddress(instruction.Rm),
            A64Op.Madd or A64Op.Msub or A64Op.Smaddl or A64Op.Smsubl or A64Op.Umaddl or A64Op.Umsubl =>
                hasAddress(instruction.Rn) || hasAddress(instruction.Rm) || hasAddress(instruction.Ra),
            // Existing conservative behavior for every unlisted kind. Memory,
            // calls, returns, GP/FP crossings and unknown encodings retain
            // their earlier dedicated checks in the borrower proof.
            _ => hasAddress(instruction.Rn) || hasAddress(instruction.Rm) || hasAddress(instruction.Ra)
        };
}
