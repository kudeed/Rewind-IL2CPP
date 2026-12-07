# Preserve an observable alternate landing-pad frame store

## Saved original evidence

This source increment addresses the first saved EH refusal of
`Assembly-CSharp:0x06001BE0` (`MoveFromQueuesAsync`'s state-machine `MoveNext`).
It is a different relation from the catch-exit prefix proved for `0x0600014D`.
There is no acceptance or original-method recovery credit in this increment.

The immutable authority is the completed N14 batch, source
`bf73a037d1d1dbf0e6d042035e083d7292ce54d4`:

| Evidence | Value |
| --- | --- |
| Request | `/data/projects/bus-fever/continuation-v11/checkpoint-v18/central-recovery-batch-r14/execution-request.json` |
| Request SHA-256 | `de7e0f3d1122487e7afa8d3e5d9c4569206b71576b84d37b35befe2df5e0168c` |
| Original native range | `0x21B45F0..0x21B4E94` |
| Native SHA-256 | `f8d939210c7a2430e5cff3d4ea5c4a87d5f373852f6c0a4d925bd8d891395f20` |
| Original context SHA-256 | `92de58f754096867cde3f9637a5afb3caf9e10665477cac6b1f6cf94d05d8296` |
| Saved native JSON SHA-256 | `ee2215596f8257b6c12da044dd8523ed8a98ff29ed4760788a62d35ff30eef48` |
| Saved HIR SHA-256 | `d0152cf6660822f4b4a3168c9d94f7962bc5a2300b6343e1b5df5aebc75e4790` |

Per-original files are under
`/data/projects/bus-fever/continuation-v11/checkpoint-v18/central-recovery-batch-r14/audits/central801-continuation-r14/Assembly-CSharp-06001BE0/`.

The primary pad starts at `0x21B4D1C`. The alternate entry is
`0x21B4C78`, optionally reached through the original B-only stub at
`0x21B4C74`. Its two instructions are:

```text
0x21B4C78  B9006FFF  STR WZR,[SP,#108]
0x21B4C7C            B   0x21B4D1C
```

The alternate LSDA ranges include the calls at `0x21B4C28` and
`0x21B4C44`. The earlier store at `0x21B4C14` updates the state-machine
object, not the frame word. The old frame value is still needed when these
calls return normally. If one throws, the alternate landing store changes
the frame state to zero. The common continuation reads it at `0x21B4A28`,
and the outer cleanup reads it at `0x21B4D44` before deciding whether to
dispose. Deleting that write, or making it unconditional before the call,
would change observable behavior.

The saved 553-instruction body has exactly two decoded SP writes:
`SUB SP,SP,#208` at `0x21B45F0`, and `ADD SP,SP,#208` at `0x21B4B38`
immediately followed by `RET`. The new proof checks the complete current
decoded graph; this saved observation is not substituted for that check.

## Production relation

The lifter retains the original alternate prefix and selects it using one
private per-throw scalar. The value is one for original calls whose precise
LSDA entry selects the alternate pad, and zero for original calls selecting
the primary pad. The synthetic landing branches to the two original block
identities. The native zero store remains at its original PC, in its original
handler scope. The normal path only writes the private selection cell.

`ExceptionScalarState` already records ordered constant captures, exact call
identity, scope ownership, one landing read, native-byte freshness, and
explicit transformation contracts. This increment reuses that mechanism
with the reserved internal key `LandingPrefixChoice = -1`; the key is never
indexed as a native register or interpreted as a physical stack slot. It
does not change the existing core, Current, or call-projection contracts.

The new relation requires all of the following:

- Exactly two canonical pads in the region, with no primary-private prefix.
- One to four alternate-private blocks, a single entry, and a direct rejoin
  of the primary pad. Existing B-only LSDA entry stubs may precede it.
- Exactly one unsigned-offset 32-bit `STR WZR,[SP,#imm]`, inside the fixed
  frame and aligned to four bytes. Other instructions can only be NOPs and
  exact unconditional branches. No arbitrary memory/call effect is admitted.
- A fixed aligned entry stack allocation and no other SP write except the
  exact matching deallocation immediately before RET. SP is decoded as 32;
  the GPR-only `A64Cfg.Writes` helper intentionally cannot prove this property.
- The existing complete selector analysis must have selected the exact
  primary successor. The raw/native/current graph and read-only code bytes
  must agree before the relation is recorded.
- Each covered original call must have one exact LSDA owner and the region's
  actual scope owner. Runtime unwind calls cannot acquire a program-call
  capture. Both route choices must occur, with at most 512 original calls.
- All later `ExceptionScalarState.Current` checks remain mandatory. Removed
  calls without an explicit transfer contract, changed call inputs/targets,
  changed capture values/order, native bytes, or LSDA/scope changes reject.

The original handler-entry, nesting, protected-call, live-code, and subsequent
HIR/emission gates remain in force. Alternate blocks are explicitly retained
by the live walk, dead-predecessor analysis, and handler scope assignment.
No effect is moved from the exception path to the normal physical frame.

The passive event `landing-frame-prefix-retained` reports region, primary
and alternate PCs, retained store PC, frame offset, width, and each exact
capture PC/choice through the existing exception-plan observer. It makes no
claim that the whole original method has passed later stages.

## Fixture source and validation boundary

The existing `tests/Arm64ExceptionScalarStateSmoke` default entry now includes
`FrameLandingPrefixCases`. Its focused source entry is
`--v18-frame-landing-prefix-only`. No new source-gate stage is introduced.
Expected marker when the group is eventually run:

```text
FRAME_LANDING_PREFIX_RETAINED_PASS positive=2 negative=16 runtime=96
```

Two fixture layouts use different frame offsets and direct versus B-stub
landing entries. They execute the existing complete fixture pipeline and
emitter. The independent native control-flow oracle covers normal return,
the one zero-store exception route, all other original throwing calls, and
the explicit cold null throw. It checks return value, object state, and the
ordered effects of the original calls. The emitter helper accepts an optional
oracle; existing callers retain their original oracle unchanged.

Ten native-boundary cases reject width/source/base changes, extra effects,
ordinary entry to the prefix, SP changes/writeback, invalid deallocation,
duplicate LSDA ownership, and a runtime unwind call in the capture range.
Six post-lift mutations exercise the existing Current contract on native
bytes, original LSDA route, captured choice, capture order, changed target,
and a removed call lacking a transfer contract.

These are prepared source fixtures, not reported test results. No fixture,
build, Model, Recover, original replay, or export was run for this increment.
The existing saved 1BE0 WriteBarrier refusals and any later EH/typed-body
refusal retain their own obligations. C's separate frame-mirror source change
does not turn an N14 saved failure into current-source success.

## Reusable saved-evidence census

`tools/recovery_workbench/exception_prefixes.py` preserves the bounded
saved-only shape reader used once during this investigation. Its 48-row
result is already durable at:

`/data/projects/bus-fever/continuation-v11/checkpoint-v18/rewind-workbench-r3/exception-prefix-census-r1.json`

44,212 bytes, SHA-256
`029b7ac5e69e5219c43e574284d220e112c964485b3a6f1a560c4873bbcc763b`.
It was copied from the already completed result; saving did not rerun the
census. The newly packaged CLI has not been executed.

The existing index has 113 EH-family methods, of which 48 have this first
prefix-effect refusal. Exact lexical catch-exit candidates are `0x0600014D`,
`0x0600098C`, and `0x0600176E`; only the first has completed the separate
static relation investigation. Only `0x06001BE0` has the one zero-frame-prefix
shape targeted here. These are shape filters, not impact/acceptance counts.
The remaining two catch-exit candidates still require their actual inner
catch activity, all-predecessor normal-end proof, selector result, and native
clobber/read checks before claiming the relation applies.

For a future new saved result, the tool accepts an exact index, its expected
native input SHA, explicit unwind helper targets, and a new output path:

```sh
python3 -B tools/recovery_workbench/exception_prefixes.py \
  --index /ABSOLUTE/NEW-INDEX.json \
  --native-input-sha256 c14148fa2bca4e8d09d0f5422db1b288fdcdaab8bf98f12a59988bf1e8da00f6 \
  --begin-catch 0x49CF860 --end-catch 0x49CF870 \
  --allocate-exception 0x49CF880 --output /ABSOLUTE/NEW-CENSUS.json
```

It validates exact original IDs, saved input pins, native/context bindings,
contiguous instruction bytes and native SHA before lexical matching. It
does not rebuild CFGs, run production proofs, or award recovery credit.
