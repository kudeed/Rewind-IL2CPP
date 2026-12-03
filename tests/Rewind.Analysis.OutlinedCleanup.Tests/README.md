# Outlined cleanup incremental fixtures

This executable references the newly built Rewind binaries through `RewindBinaryDir`. It does not build
Rewind, load the game model, run native recovery, or run Unity. Root is the sole integration/build/run owner.

Build the fixture project after the single production candidate build, using the same `RewindBinaryDir`
property as the other R25 fixture projects. Run its DLL with:

```
--group shape,identity,frame,eh,order --report <new-report.json> --journal <new-groups.jsonl>
```

`--group` selects only new or invalidated groups. The append-only journal skips prior successful selected
groups for the same analysis, core, and fixture binary SHA-256 hashes. A changed fixture or production
binary does not silently inherit a previous pass; the integration owner still selects only affected groups.

| Group | New contract checked |
| --- | --- |
| shape | Complete bounded A64 body, widths/offsets/branch ordering, immutable GOT, helper EH rejection |
| identity | Exact native MethodDef registration, Address-zero MethodRef context, safe generic sharing, closed arguments, no-return Rethrow |
| frame | Direct sret and complete copied sret, paired lifetime initialization, unknown writes/calls, bit-repacked pointers, disjoint receiver/frame, live result rejection |
| eh | Exact full BL coverage, pad-zero propagation, matching recovered catch scope, rejected catch-all/cleanup/gap, missing raw exception-edge diagnostic |
| order | Real expanded IR, receiver/descriptor identity, Dispose before pending load, null continuation, exact rethrow identity, alias changes, Dispose throwing |
| boolean-projection-delta | Live Boolean return used by a loop branch; exact return slot/width and disjoint call proof; rejected pointer/byref/native-int/unknown returns and overlapping receiver extent |

For the follow-up to the first R25 after probe, select **only** the new group:

```
--group boolean-projection-delta --report <new-delta-report.json> --journal <new-delta-groups.jsonl>
```

The original five cleanup groups and three receiver groups already passed their first run (136 assertions
combined). This delta does not rerun them. Its production change only accepts an ordinary A64 x0 projection
when the source call independently passes the existing frame-disjointness proof and its bound ABI is
specifically Boolean. Other scalar return types and address-shaped returns remain outside this exception.

The fixture supplies explicit in-memory ELF/model tables to the actual recognizer and pass. It is not an
ELF parsing or relocation-loader test. Those input facts come from the frozen R24 real-image evidence.
The small IR interpreter checks only the accepted expansion's order and branching contract, not game
runtime equivalence. A zero diagnostics count would not be runtime acceptance.

The production change intentionally keeps an unproved caller as an opaque native call. In this batch the
real AddToTaskList normal cleanup has the direct-sret proof. BinaryDeserialization's complete copied-sret
initialization is supported, but its unresolved indirect calls still block the lifetime-effects proof.

## Managed exception boundary delta

For this change, select only `--group managed-eh-boundary-delta`. It uses the real ARM64 CFG/lifter on small
in-memory ELF functions and then invokes the production omitted-cleanup scanner. It does not recover game
methods or rerun the prior cleanup groups. The fixture covers two selectors/helper families, the retained
normal cleanup, unchanged execution IR, and loss of the original diagnostic only while the native proof is
current. Ordinary/catch-all managed entries, mixed `__cxa_end_catch` plus ordinary calls, missing/ambiguous
LSDA, unknown indirect jumps, external/intermediate canonical-pad hops, changed native bytes/LSDA/imports,
cloned functions and changed function
extents are rejection cases. The existing catch-all expansion guard is also called on a represented normal
entry. The proof describes native normal plus modeled managed-EH flow; it makes no claim that the original
foreign C++ exception/destructor paths are unreachable in native execution.


## Landing-pad equivalence increment

Run only the new groups against the centrally built production binaries:

```sh
dotnet run --no-build --project tests/Rewind.Analysis.OutlinedCleanup.Tests -- --group landing-pad-equivalence,landing-pad-rejections --report landing-pads.json
```

The positive group uses a synthetic ELF and original LSDA through the actual ARM64 lifter. Two full catch prefixes have displaced calls, inverse TBZ/TBNZ edges, and duplicate cleanup-only pads. An independent bounded instruction executor runs both original pads (with different scratch-register contents) and follows their original exceptional cleanup edges. A separate SSA executor runs the actual merged function through its prologue and catch gate. It compares ordered program calls, memory reads/writes, observable join state, and exception identity for matching/nonmatching catch tests and throws from either called helper. Runtime begin/end/allocate bookkeeping is checked between the two native paths; the SSA side uses the lifter's existing catch idioms. This is interpreter-level execution, not a claim of CLR EH emission or hardware ARM execution.

The rejection group covers register dependencies, different memory effects/PC-relative identities/call targets, incomplete or unknown ABI slots, undefined caller-saved/FP/NZCV inputs, SP changes, unknown effects, normal entries, selectors, cycles, whole-prefix budget, and LSDA cleanup differences. Different typed/catch-all paths or cleanup code with an extra ordinary call are rejected. Original EH diagnostics remain on rejection. Historical groups are not part of this increment.
