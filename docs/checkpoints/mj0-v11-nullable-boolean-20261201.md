# mj0 v11 two-byte nullable Boolean comparison — source checkpoint

Status: source/verification cases prepared, not compiled or executed. Repair credit zero. This extends the nullable flag mask source and its scheduled-snapshot safeguard; it requires both prior commits `157314e` and `0464a64`.

## Three original gameplay dependencies

B20 has exactly three Assembly-CSharp originals with only `System.Nullable<bool> used as a number` and `struct_bits`: `LifeModel.HasVipPass` (0x060010E5), `LifeModel.IsNotCountingDown` (0x060010F9), and `RankingModel.<>c.<AfterRegister>b__48_0` (0x06000ECD). `tests/NullableFlagMaskSmoke/boolean-original-methods.json` pins exact identities, native ranges/SHA and comparison instructions. All three native range hashes agree with existing B20 evidence.

The originals load a two-byte nullable with LDRH. The two VIP/ranking paths compare that unsigned word with 255 and use the `hi` predicate; the countdown path compares it with 256 and uses `lo`. Each separately tests the low flag byte with `tst wN,#0xff`.

## Exact lowering

For the proven closed `Nullable<bool>` two-byte layout, the original word is `flagByte + 256 * payloadByte`. Therefore word < 256 or word <= 255 is exactly payloadByte == 0; word > 255 or word >= 256 is exactly payloadByte != 0. The result remains independent of the flag and does not assume payload bytes are canonical zero/one.

The new rule requires the actual unsigned comparison with those exact constants and a bounded MIR path from a 16-bit value through only valid zero-extension/narrowing operations. A wide integer merely annotated as nullable, a sign extension or a different threshold is rejected. No whole-struct numeric cast is enabled.

The builder reads the original comparison operand, preserving any scheduled snapshot. It does not replace that saved value with an earlier field/call. The typed producer must pass the same declared-type validation as the flag projection. Metadata and layout must identify exactly two Boolean bytes at offsets 0 and 1, with size/data-size 2 and alignment 1.

The flag is read through a public `HasValue` whose matching closed native bodies all prove `ldrb w0,[x0]; ret`. The payload is read through the parameterless public `GetValueOrDefault` whose matching closed native bodies all prove `ldrb w0,[x0,#1]; ret`. The throwing `Value` property and the overload accepting a default value are never selected. Numeric conversion plus an explicit zero comparison preserves the canonical comparison result even for noncanonical stored Boolean bytes.

## Prepared verification

The accumulated `NullableFlagMaskSmoke` source now adds real CompareSem hook cases for all four threshold directions in both register widths. The original lower carrier deliberately contains an invalid expression while the actual comparison operand contains a saved typed local, proving that the hook consumes the saved value. Negative cases cover missing/wrong payload getter, overloads, changed threshold, sign extension and unknown high bits.

Independent CLR IL cases exercise all 65,536 ushort patterns in both predicate directions, using the exact public getter and numeric comparison. These cases are prepared only, not executed. The parent still needs centralized build, smoke/IL checks and original method output evidence after the combined distinct-original-method batch reaches its gate. No prior B20 test was rerun.

### Full scheduling integration source

`SnapshotBoundaryCases.cs` builds a complete native-IR function through ordinary `HirBuilder.Build`, without pre-seeding semantic dictionaries: load the nullable field, zero-extend it into a two-use saved value, call an effectful `Mutate(carrier)`, then test flag and payload from the saved value. Both 32- and 64-bit cases require the conversion (not the earlier load) to be selected for materialization, one field read before the one mutation, and both public getter receivers to be that same saved local after the effect. The source graph and call operands must remain intact. This source is prepared and has not been executed.
