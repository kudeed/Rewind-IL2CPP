# v18: exact scalar FABD and CSET in the unused receiver proof

Source prepared only: no builds, tests, Model, Recover, matcher or export.
Concrete original: `Assembly-CSharp:0x06001376`, method index 16529,
`BusJam.VehicleImpl.StateCollide.TryUpdateCollisionByEdge`, saved N14 producer
`bf73a037d1d1dbf0e6d042035e083d7292ce54d4`.

## Saved/native chain

The original caller is `[0x20F7A88,0x20F7CBC)`. Its entry saves x1 in x20,
x2 in x22, x3 in x21 and x4 in x19; it neither reads nor saves incoming x0.
The physical x0 left by the class-constructor/metadata paths reaches the
first `Collision` call. Boolean results then occupy the next two x0 receiver
slots. Saved HIR still contains `x5.Collision`, `x15.Collision`, `x18.GetMin`.

| Call PC | Callee | Exact missing native proof case |
| --- | --- | --- |
| 0x20F7BDC | 0x20F7CBC Collision | Fast path reaches scalar FABD before a GP x0 overwrite |
| 0x20F7C04 | 0x20F7CBC Collision | Same complete callee proof |
| 0x20F7C28 | 0x20F7EA8 GetMin | CSET w8/w9 before AND w0,w9,w8 |

`Collision` reaches `0x20F7D5C: 7EA9D400` (FABD s0,s0,s9) on the path that
skips the metadata-initializer call. `A64Decoder` already returns
`VecOp/FAbd`, scalar/Q flags `Imm2=3`, element size 4. `IsUnusedCore` currently
rejects VecOp. The only effects of this exact instruction are in the FP bank;
it is neither a read nor an overwrite of GP x0. Its successors either reach a
real GP overwrite or continue through the existing complete proof.

`GetMin` reaches `0x20F7F20: 1A9FC7E8` and `0x20F7F28: 1A9F47E9`.
These are CSINC W8/W9,WZR,WZR aliases, currently also outside the proof's
allowlist. NZCV chooses 0 or 1 without reading a GP value. At `0x20F7F2C`,
`0A080120` (AND w0,w9,w8) actually overwrites incoming x0.

## Narrow change

Only exact scalar S/D FABD encodings with matching existing decoder kind,
scalar flags and width are admitted as having no GP access. The broader
VecOp/Vector families remain refused. The exact CSET alias requires both
zero-register operands, a W/X destination, a legal conditional alias, and
matching raw instruction/decoded fields. Other conditional selects and
non-ZR sources remain refused. W writes clear the high word; X writes cover
all 64 bits. CSET into another register does not prove x0 overwritten.

No caller-specific acceptance rule, managed ABI, source/receiver assumption,
exception handling, branch bound, call policy or class-constructor semantics
was changed. All instructions, including FP effects, stay in the original
function: this proof checks only incoming GP dependence.

## Evidence and prepared obligation

Native image:
`/data/projects/bus-fever/inputs/native/libil2cpp.so`, pinned SHA256
`c14148fa2bca4e8d09d0f5422db1b288fdcdaab8bf98f12a59988bf1e8da00f6`.
Exact independently read bytes retained in the fixture:

| Range | Bytes | SHA256 |
| --- | ---: | --- |
| 0x20F7CBC..0x20F7EA8 | 492 | 56df59364aa9c1a41cc389ea2fca0ea6730a247823e0a2e724ecbe55f78a4487 |
| 0x20F7EA8..0x20F7F38 (through RET) | 144 | c0f82051320195f2116eff642bbb13299d0d42ff48dfe0b21a1ea4fdc6fdcb0b |

Caller `native-instructions.json` SHA256:
`db68b053d3fbcce71bad964e0545eff2001bd3671c8027a20243652bdcea52bd`.
Saved HIR SHA256:
`289ff996de61c6825160c0ba33ea738f76a7185eef428a30a872c3b3995d1663`.
Files are under the N14 audit directory `Assembly-CSharp-06001376`.

`tests/Arm64ReceiverProofSmoke/ScalarBankReceiverCases.cs` uses the existing
CodeImage fixture, both original byte slices, exact decoder assertions and
negative GP-read/mixed-bank/vector/non-ZR/conditional cases. It is called by
the existing project entry; no new independent runner is introduced.
Expected future output prefix: `SCALAR_BANK_RECEIVER_NATIVE_PROOF`.

This is one native proof gap, not a whole-method result. A surviving physical
helper projection still fails RuntimeClassConstructor's live-return gate.
Recovering an HIR receiver alone does not remove that MIR edge. A separate
source transaction must prove any replacement while retaining ABI slot 0,
other consumers, producer effects and exception state. No such replacement
is part of this commit. Verified original/semantic/batch-300 credit: **0**.
