# Metadata initializer input ABI proof (R41)

This change narrows only the captured inputs of an otherwise unclassified ARM64 call. It does not remove the call, change its target, interpret its result registers, change exception control flow, or register a runtime helper.

## Evidence and proof

A trusted `MetadataInit` helper must declare one integer input, zero floating inputs, no hidden result buffer, a void result, and normal return. Its complete executable 20-byte wrapper must be exactly:

- `STR X30, [SP, #-16]!`
- `BL core`
- `DMB ISH`
- `LDR X30, [SP], #16`
- `RET`

The wrapper leaves the input registers unchanged before the call. Its declared signature therefore proves the core's sole true input is X0. A call to that exact executable core, or an executable single unconditional B to it, has the same input ABI. Conflicting known core signatures reject the inference. No return-value fact follows from the void wrapper.

At each candidate call the input/slot arrays must agree, contain exactly one 64-bit r0 value resolving to a known metadata slot, and contain only recognized remaining integer, floating, or outgoing stack captures. Indirect, intrinsic, no-return, already classified, duplicate-r0, receiver-evidence, target-evidence, and malformed calls remain unchanged.

Only the false captures are removed. Existing liveness analysis handles newly dead values. A flag byte or other read with an independent observable consumer remains live. This proof does not establish an initialization guard, so an unproved guard remains conditional.

## Existing PAP V10 native observations

The existing read-only R40 evidence binds the trusted wrapper at 0x38AA524 to core 0x39036E8 and the bare branch at 0x38AA538 to that same core. Core then sets W1 and branches to 0x38ECED4; this change does not traverse that additional internal step or infer its return ABI. The native addresses are observations and are not production matching rules.

The a05 saved final IR proves the direct false dependency in two methods:

| Method index | Method | Residual read | Retaining call |
|---|---|---|---|
| 86373 | JobCreateTiles.Execute | %83 = Load 0x88961DD; %84 = ZExt %83 | 0x38AA538 @ 0x435413C captures r8=%84 |
| 86502 | JobWriteNodeData.Execute | %77 = Load 0x8896235; %78 = ZExt %77 | 0x38AA538 @ 0x435DEE8 captures r8=%78 |

Their raw IR includes complete metadata-initialization slow paths. The initialization guard has already folded in their saved final IR; the retained unknown-call inputs keep these byte reads live. The HIR builder's separate existing metadata fallback ignores the extra captures, leaving isolated absolute-byte-read diagnostics.

Nine other current residual methods have both an isolated unused byte-read HIR expression and saved notes identifying 0x38AA538 as the metadata call. They are same-mechanism candidates, not accepted fixes: 84539, 84823, 85114, 85867, 86375, 86987, 137303, 137318, 137324. Index 86987 uses the existing generic shared body at 0x5FE68F4. The three candidates with only the flag diagnostic are 86373, 86502, and 137318.

## Incremental fixture groups

Project: `tests/Rewind.MetadataInitializerInputs.Tests/Rewind.MetadataInitializerInputs.Tests.csproj`.

- `metadata-input-shape`: direct core and one-B aliases, both initialized/uninitialized flag states, opaque varying return registers, ordered foreign effects, complete and incomplete guards, independent observable reads, argument reordering, and idempotence.
- `metadata-input-boundaries`: wrapper instruction and signature mutations, potential true non-r0 inputs, conflicting classifications, transfer/section/mapping/architecture boundaries, ambiguous or malformed captures, and nonmetadata/dynamic/truncated arguments.

Both groups accept `--group`, `--journal`, and `--report`. Reports contain a `groups` array, exact binary identities, assertion count, and pass/fail status. No historical groups, native game recovery, or project builds are performed by the fixture itself.
