# R9 direct class-constructor alias and guard fixtures

Status: source only, not compiled or executed by the author. Original-method and runtime recovery credit remains zero.

## Integration

The fixture is a new file in the existing `tests/ClassConstructorSmoke` project. Install the adjacent Program entry patch after the production alias/guard patch and its exact instruction-range hardening followup. The existing Program source hash is pinned in the JSON receipt. The full default entry retains every prior class-constructor check and then runs the new group; the focused argument is `--direct-class-init-guard-only`. Success requires `CLASS_CONSTRUCTOR_ALIAS_GUARD_PASS` and process exit zero. The prior 45 gates stay intact; this is an additional explicit semantic gate.

## What is exercised

The existing `native-bodies.json` already contains the original complete exported API at `0x1F02DC0`, the 4-byte direct alias at `0x1F2D8CC`, and the complete shared implementation at `0x1F631E0`, including their original SHA-256 hashes and function extents. The new tests run the real native classification; a role is not injected to make the positive caller path pass. A separate legacy-role case verifies that only the compatible removable ClassInit descriptor is superseded, while conflicting descriptors remain unchanged.

Direct callers and guarded callers go through real `Normalizer.Run`, dead-code cleanup, the same Normalizer's `Cleanup`, and `HirBuilder`. Guard callers contain matching ARM64 `LDR W8,[X0,#224]`, `CBZ` or `CBNZ`, the original alias `BL`, and an explicit `B` to the join at the exact MIR PCs. This is a synthetic MIR plus native-slice contract test, not a claim that a new A64 Lift was executed. The public helper's original complete bytes supply the semantic anchor. The original initialization Call object, PC, order and exception scope must survive; no NoThrow certificate is supplied.

Both branch directions run seven existing CLR modes. The separate direct-call path runs all eight existing modes, including duplicate explicit requests. The existing production emitter and ClassInitEmitted oracle check before/after effect order, one-time successful initialization, cached throwing initialization, BeforeFieldInit metadata, before/after throwing effects, a type without a constructor, and a stripped framework declaration. The new fixture requires zero HIR problems, zero unidentified calls and no opaque expression for every positive case.

The 20 guarded negatives preserve the real flag, branch and initialization call when class identity, flag shape, current native bytes or mapping, effects, private-entry closure, scope, join, loop, input ABI, live results or live flag consumers are not proven. A plain Store is explicitly not granted private exception-capture status. The external-entry graph moves the same original SlotValue definition into the shared entry so it dominates both arms. The live-result graph has a genuine join Phi for the fast-path class/x0 and the cold-path call projection. The overlapping writable-byte case leaves the first executable section and original code untouched.

## Expected counts, not results

- Native aliases: 3 positive and 15 negative cases.
- Direct caller HIR: 8 positive and 23 negative cases.
- Exact guard: 14 positive and 20 negative cases.
- New CLR invocations: 44 across the existing independent runtime modes.
- New outer assertions: 265, in addition to reused image/emitter/CLR assertions counted by the existing Program helper.

Two prior native tests asserted that the entire classifier added zero helpers when one wrapper's flag offset or interior entry was invalid. The new direct aliases are independent of that wrapper. The integration patch keeps the old exact Wrapper rejection and separately checks the complete API/Tail aliases, rather than allowing an unrelated total count to reject a proven alias. No caller or exception assertion is removed.
