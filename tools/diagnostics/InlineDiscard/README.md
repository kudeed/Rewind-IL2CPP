# Passive discarded-result observations

This dedicated scalar journal uses schema rewind.inline-discarded-result-observation.v1 and family inline. It runs inside the same primary Recover Begin/End; it never loads a Model, decodes a template or calls Recover/Lift.

The original two-family collector and its quotas stay unchanged. N5's 1BF8 joined-store index already used 434,396 bytes: dividing its reservation into three equal families would lose previously retained sites. The independent inline journal has a 4 MiB global bound, 128 KiB per selected original, and 256 retained sites per original. Overflow remains counted and explicitly reported.

Select exact frozen original IDs. Keys retain target assembly/token/index, candidate declaring-type key (not independent evidence of closure), post-ordinary projection/consumption phase, gate, and actual nullable original operation PC, which need not be a call instruction. A missing PC is explicitly unknown; zero/out-of-range PCs are malformed. These scalar observations do not reconstruct proof snapshots or award semantic credit.

The source observer/selector fields must be the exact reviewed ThreadStatic signatures. Hook ownership, restoration, producer failure counter deltas, Begin/End pairing, malformed input, unknown anchors, no-events and overflow all remain visible. The session retains only detached scalar facts in the journal, not Model or HIR references.

read_inline_discard.py independently revalidates the JSON bytes, source/context bindings, stable keys, budgets, callback sequence/accounting, lifecycle and hook receipts. The synthetic C# suite tests scalar retention and lifecycle; it explicitly does not claim actual original producer callbacks. The original batch supplies that evidence without a replay.

The installation thread is immutable. Begin/End on another thread record lifecycle errors; Finish/Dispose require the owning thread, so a later owner-thread Finish cannot falsely report successful observation of a worker that had no ThreadStatic hooks. A failed foreign-thread finalization does not mark the session finished or cache a failed restoration.

Only the producer's projection and consumption phases are supported. The independent reader proves that site observation counts can occupy a single global sequence with their fixed first/latest endpoints; an event-driven earliest-deadline check handles large counts without per-callback iteration. Refreshed outer hashes cannot hide impossible overlaps or a missing uncapped first callback.
