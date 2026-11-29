# PAP V10 R38: shared scalar bit-operation recovery

Date: 2026-11-29. Frozen production source: e25cb085c14908d3ce53fac64b33cbc0cc12a643. Rewind.Analysis.dll SHA-256: 672cdea5efa0d63e5a97ff09ef2a52ef51201c7520453fe3becca622f10fde7b. The accepted test source additionally includes fixture-only corrections through c0be902266a5cb476ede99600b7b36621e1e7fb8; the production binary was not rebuilt for them.

## Shared defects and correction

The original CRC32.ReverseBits method and an inlined instruction in CRC32.GenerateLookupTable use ARM64 RBIT. The decoder already identified the instruction, but the lifter reported it as unsupported. The previous recovered body consequently retained the incoming register value and explicitly carried the diagnostic. Guid.SwapEndianness used REV; its lift produced a Bswap operation that the managed translation did not implement.

IrBuilder now provides width-preserving ReverseBits and ReverseBytes operations. They lower to existing integer SSA operations using logical right shifts, masks, left shifts and OR. Bit reversal exchanges adjacent groups of 1, 2, 4, 8 and 16 bits, plus 32 bits for a 64-bit input. Byte reversal starts at groups of 8 bits. Only I32 and I64 values are accepted. ARM64 RBIT and REV, together with x64 BSWAP, use this shared lowering.

The lowering keeps every stage's source as the same SSA value. Its actual multiple uses are therefore visible to materialization before HIR is built. This matters when the original operand comes from memory: expression expansion must not turn one native load into several managed reads. The new code introduces no runtime helper or new managed-library dependency.

RBIT's fixed instruction bits are checked before the new path accepts it. W-register results retain architectural zero extension; reads from the zero register and discarded writes to it retain their original semantics. The instruction does not change condition flags. Unsupported scalar widths are rejected before any reversal operations are emitted. Undefined narrow x64 BSWAP remains on the previous explicit diagnostic path.

A separate agent reviewed the production change, including the mask formula, maximum shift of 32, truncation to I32, logical shifts, shared source value and instruction guards.

## Incremental tests and execution

Production CLI was built once on mj8 in 40.805 seconds. Lab reused its project references and built in 6.164 seconds. Both completed with zero warnings or errors.

| New test group | Accepted assertions | Actual validation |
| --- | ---: | --- |
| scalar-clr | 852 | ARM64 RBIT/REV and x64 BSWAP bytes through MethodPipeline, BodyEmitter and CLR execution; signed and unsigned 32/64-bit values |
| instruction-state | 47 | Real decoder/lifter, dynamic SSA source, aliased and distinct registers, W-register zero extension, zero register, preserved flags/SP/unrelated registers |
| rejections | 18 | Reserved instruction bits and unsupported integer/float widths remain rejected |
| Total | 917 | Three independently recorded new groups |

The CLR group tests every one-hot input bit, extrema, alternating patterns and deterministic mixed values against independent oracles. Bit reversal is checked one bit at a time; byte reversal uses endian readers. By-reference fixtures verify one emitted load and unchanged source storage. The emitted methods contain no added call to a runtime helper.

The first fixture compilation failed because its runtime-model namespace import was missing. That import was fixed in test code. The Iced decoder reference was also made explicit for the x64 fixtures, and execution used the complete frozen CLI dependency configuration. The production binary was reused. A separate exact-HEAD preflight rejected one mistyped coordinator argument before it ran a build or test; that record remains alongside the compilation failure. After correction, each of the three groups executed once and passed. None of the earlier 1,924 accepted assertions was rerun. The recorded cumulative accepted count is now 2,841, retaining each checkpoint's version.

The original-method batch ran on mj5 against the preserved ELF and metadata. It made one MakeProgram and three explicit Recover calls, completed in 38.133 seconds and reported no recovery errors. Raw IR, final IR and HIR were captured within those same recoveries. There was no extra Lift for review, no repeated copy-map export/hash, no whole-assembly export and no Unity build.

## Original-method results and semantic review

All three selected methods were still failed in R37 and were outside the 62 reviewed SDK scope exclusions.

| Method | Token | Original address | Baseline diagnostics | R38 diagnostics |
| --- | --- | --- | ---: | ---: |
| Pathfinding.Util.Guid.SwapEndianness(ulong) | 06000D6F | 0x42B5868 | 1 | 0 |
| Pathfinding.Ionic.Crc.CRC32.ReverseBits(uint) | 060001F4 | 0x6E752B0 | 1 | 0 |
| Pathfinding.Ionic.Crc.CRC32.GenerateLookupTable() | 060001F6 | 0x6E74FBC | 1 | 0 |

The first two original bodies each contain the corresponding scalar permutation instruction followed by RET. Their recovered arithmetic implements that exact width and permutation, backed by the independent CLR execution tests.

For GenerateLookupTable, root reviewed the complete recovered body and the same-recovery raw graph. The new reversal is anchored at the original RBIT address 0x6E7509C. Its result reaches the original array store at 0x6E750C4 through the expected predecessor-specific phi. The reverseBits=true path retains the reversed byte index and now stores the reversed CRC value. The false path retains the original index and original CRC value. Both use the same common table store.

Allocation of 256 entries, polynomial XOR, eight calculation rounds per entry, loop increment and termination, and other memory/call behavior remain unchanged apart from temporary renumbering and the intentionally restored RBIT result. These structural checks, together with the independent bit-operation tests and zero new diagnostics, support accepting all three methods as clean HIR. This acceptance does not claim that the complete ZIP library or Unity game was executed.

## Queue and evidence

The historical 821-method queue now contains 62 default-game scope exclusions, 165 in-scope methods with accepted clean evidence and 594 retained methods with diagnostics. Exactly three clean methods were added in R38. Earlier accepted records keep their original versions; the full 165 were not rerun against this binary.

The four methods with landing-pad setup diagnostics and the 26 methods associated with the unproved Int3 native alias are separate prepared batches. R38 neither removes their diagnostics nor registers that alias.

Full inputs, frozen outputs, failed attempts, native captures, diagnostic changes and immutable queue snapshots remain under mj8:/home/admin/unity/validation/pap-v10-rewind-20261129/batch-r38-evidence. ROOT_NATIVE_STRUCTURAL_REVIEW.json is 9,635 bytes, SHA-256 b926eab28f6b44998fa730934acfbce1b0a24bae1d3e505839eb4376768add4e. TEST_ACCEPTANCE_RECEIPT.json links each of the three test reports and the retained failure/preflight records. The formal R38 receipt links the native run, mirror hashes and the updated queue.

See the prior [R37 checkpoint](pap-v10-r37.md), [reviewed SDK scope](pap-v10-scope.md) and [server/cache record](pap-v10-server-state.md). This repository contains tool code, test fixtures and validation descriptions; original binaries, game assets and recovered SDK source remain outside it.
