# Interior integral field reads

These groups exercise a common ARM64 lowering: a byte, halfword or word load begins inside a larger integer field of a managed class.

The production rule reuses the existing complete, closed and nonoverlapping field-layout proof. It covers ordinary little-endian ELF ARM64 unsigned-immediate LDR/B/H/W only. It performs one field read, a logical shift and a narrowing conversion. Enum backing fields and inherited fields use the same proof. Struct chunks keep their existing copy provenance. Cross-field, overlapping, floating, pointer, signed/acquire, synthesized and barrier-based accesses do not enter this rule.

- field-slices-clr: real ARM64 recovery, BodyEmitter and CLR invocation; signed and unsigned integral storage, 1/2/4-byte slices, inherited fields, enums, null fault and a load retained across a later field overwrite. Expected values come from independent little-endian byte arrays.
- field-slices-boundaries: direct recovery-entry proof checks for the rejected cases, including preserved struct chunks.

Run against an explicitly frozen CLI binary with -p:RewindBinaryDir=..., then run only a requested new or failed group using --group NAME --report FILE. Reports contain the exact analysis/core/output binary hashes. No game metadata or native game bytes are included.
