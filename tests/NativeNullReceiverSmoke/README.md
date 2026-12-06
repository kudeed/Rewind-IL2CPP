# Exact unused receiver source gates

Run the focused v17 address gate:

    /opt/dotnet10/dotnet run --project tests/NativeNullReceiverSmoke/NativeNullReceiverSmoke.csproj -c Release -- --v17-address-receiver-only

Expected marker: UNUSED_ADDRESS_RECEIVER_PASS. The default no-argument entry remains the existing NATIVE_NULL_RECEIVER_PASS suite (including exact null, existing this, transitive calls, and changed target identity). On mj0 both entries require the shared nonblocking heavy validation lock; these are synthetic source tests, never original game model/Recover runs.

## Scope and ordering

The caller keeps its original address expression as HCall.This. An exact native no-this-read proof permits emission of receiver evaluation, pop, ldnull, arguments, then the direct call. Existing byref/pointer locals and arguments, existing byref-returning calls, and local/argument addresses are admitted. Reading a SFrame as data is avoided before Value(SFrame) only after the same exact target proof; LocationOf(node, null) selects an existing local without inferring the callee owner's layout.

Direct &object.Field and &array[index] are refused. Native pointer addition alone has no managed null or bounds check; CIL ldflda/ldelema can introduce one. A later extension needs original preceding-access, native PC, CFG, object-value lifetime, and exception/effect evidence. These tests do not treat a null-field CIL exception as an oracle for a bare native ADD.

The new certificate is separate from the older ReceiverIndependentTarget permission. Before emission it rechecks the final target, original method/parameter/type/assembly metadata, nested declaring owners, unique model identity/native address, direct transfer word, and full root/transitive native range hashes. It re-runs the image-only native proof; context-only detached load islands are deliberately excluded because their external bytes are outside the hashed closure. Constructors and HIR copies carry the certificate; target-changing field-getter folding refuses it. A missing or stale certificate cannot emit an address as a managed class receiver.

## Checks

The focused entry builds complete synthetic MIR-to-HIR callers for byref, pointer and frame forms, emits the complete callees/caller through production BodyEmitter, and executes the generated assembly. A separate complete nested HIR call uses a real byref-returning producer to check receiver-to-argument-to-callee order and exception propagation. It never depends on deleting a receiver expression via HEval/IsPure.

Negative cases cover field-address null-check insertion, unproved or changed native targets, receiver-reading native entries, native changes even when x0 remains unused, transitive changes/range changes, metadata mutation, shared/ambiguous native addresses, stale final targets, virtual/alternative dispatch, missing certificates and enclosing owner changes. Both expression copy paths retain the permission.

Actual original-site association comes from the frozen 501 saved evidence: 0600044F at 0x21CD638 and 06000E98 at 0x22F3640/0x22F3714 have address locals; these are candidates for a later centrally authorized original run, not credited recoveries. 06000E98 at 0x22F3728/0x22F37E4 uses direct field addresses and remains refused by this patch. 06001D0B is not assumed to share this cause. No original-method success credit is claimed by this suite.

The marker reports actual CLR invocations as runtime and pre-execution emitter refusals separately as rejected_emission. These counts must not be combined into original-model, Recover, or successful original-method totals.
