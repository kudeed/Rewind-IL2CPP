# mj0 v11 nullable low-byte recovery — source checkpoint

Status: source and new verification cases prepared; **no build, smoke execution, model load or export** was performed. Repair credit remains zero. Base: `775848db44ae81f39b6557317b3143e0bc8947f9`; cumulative arithmetic branch also contains multiply-high fix `1d73e6c`.

## Native cause and intended behavior

`BusJam.Vehicle.get_Layer` at `0x228134C..0x22813E8` constructs an eight-byte nullable, loads it into x8 at `0x22813BC`, then executes `tst w8,#0xff` at `0x22813C0`. Its high payload is read separately with `lsr x0,x8,#32`. The original machine code selects exactly the flag byte; it never asks to convert the entire nullable into a number. B20 reports only `System.Nullable<BusJam.VehicleContainerType> used as a number` and `struct_bits`.

The previous HIR rule required a 64-bit And and `Nullable<float>`. The actual W-register operation includes a 64-to-32 Trunc, which the old builder evaluates before the flag-specific rule and marks as struct numeric use. The new rule finds the original typed carrier before evaluating that otherwise-unneeded pure conversion.

The same exact low-byte native mask is present in 13 distinct Assembly-CSharp originals (14 sites). `tests/NullableFlagMaskSmoke/original-methods.json` records each original identity, exact native extent and SHA, prior problems, and nearby native instructions. All original range hashes match B20. Nine methods have no other B20 problem family; four also have independent unresolved gaps and cannot be credited as complete from this change.

Core originals include `Guide_CarRule_GateQueue.IsGateQueueVehicle` (`0x06000407`), `Vehicle.get_Layer` (`0x06000822`), and `StatePlay.CheckNoVehicleCanDriveOut` (`0x060017A2`). Other candidates are FeverPass UI, DailyMission, GameCacheRequirements, asset prewarm and TravelTreasure. This is a source candidate set, not a claim that every closed getter witness is available or that emitted IL is accepted.

## Proof boundaries

* Accept only a 32- or 64-bit And with a complete `0xff` mask. Operand order is irrelevant. Pure Trunc/ZExt/SExt nodes may be crossed only when both widths retain all eight low bits and their declared width relation is valid. Cycles, malformed metadata, one-bit narrowing and masks selecting other bits are rejected.
* Scheduled conversion temporaries are snapshot boundaries. Carrier tracing stops at them and uses their saved semantic value; it never walks back to a field/call that may precede later effects. A saved scalar or unresolved struct_bits value still fails the declared aggregate gate.
* The semantic producer must retain its declared closed value type, checked from the actual argument signature, local storage, field or call return. An annotation cannot turn a scalar or byref into a nullable carrier.
* Accept only the known eight-byte closed `mscorlib:System.Nullable<T>` layout: Boolean hasValue at byte 0, four-byte value at byte 4, exact field membership/substitution and no overlap. The payload is Int32, UInt32, Single or a 32-bit enum. Payload/padding bits are not synthesized or inspected.
* Emit a public instance HasValue getter only when metadata identifies that exact property and **every compiled matching closed instance** is exactly `ldrb w0,[x0]; ret`. No effectful, throwing, virtual or foreign getter is admitted.
* Convert the returned flag with U4 or U8 according to the machine mask width. The original value-producing node is reused; loads/calls and their ordering are unchanged. Other consumers of a narrowing conversion remain subject to the existing numeric guards.
* No recovery notes are added or removed. Ordinary unsupported struct arithmetic remains unsupported. The three packed Nullable<Boolean> cases are excluded; their additional whole-word comparisons require separate proofs.

## Prepared verification (not run)

`tests/NullableFlagMaskSmoke` exercises the real BinarySem path with 32/64-bit masks in both operand orders, actual closed generic layout calculation and a native getter image. It requires no struct-to-number intermediate, correct public getter and numeric width, and zero invented problems. Negative cases cover layout overlap, missing/changed generic instances, fake annotations, access restrictions, wrong native offset/exit, unknown producers, conversion metadata and cyclic carriers.

Independent CLR IL cases execute the public HasValue call plus U4/U8 conversion against all 256 flag bytes, arbitrary padding, signed/unsigned extremes and float payload patterns for Int32/UInt32/Single/enum. This deliberately does not assume Boolean values have canonical 0/1 bytes.

The parent must include these sources with the accumulated frozen method batch, then check the actual original-method HIR/export path and exact emitted identities. Existing B20 completed suites are reused. No small-batch test was started here.
