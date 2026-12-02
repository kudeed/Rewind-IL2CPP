namespace Rewind.Analysis.Arm64;

/// <summary>
/// Physical registers written by a complete, independently recognized ARM64 callee. A bit names
/// one x or v register; a vector bit conservatively clobbers all four lanes. This is not a calling
/// convention guess. Null at the call shape means the ordinary ABI must still be used.
/// </summary>
public readonly record struct A64CallClobbers(uint IntegerRegisters, uint VectorRegisters, bool Flags);
