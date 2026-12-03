namespace Rewind.Analysis.Ir;

/// <summary>
/// Provenance of the lifter's symbolic TLS stack guard, attached only to a real architectural guard read.
/// The thread-pointer node binds the proof to this lifted function; a coincident numeric constant is not
/// evidence of compiler stack protection.
/// </summary>
internal sealed record NativeStackGuard(Node ThreadPointer, int Offset);
