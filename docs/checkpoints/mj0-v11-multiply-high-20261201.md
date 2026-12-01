# mj0 v11: residual 64-bit high multiplication

Base: `775848db44ae81f39b6557317b3143e0bc8947f9` (B20).
Status: **source implemented, not built or tested; repair credit 0**.

The existing HIR translates a 32-bit high product but leaves every residual
64-bit signed/unsigned high product as `mulhi` / `mulhi_un` Opaque. The new
`MultiplyHigh64` MIR pass decomposes exactly those two operations into 32-bit
limbs, after source-level constant-division recognition and before HIR use
planning. It leaves the original result node, native PC, input producer nodes,
control flow and EH scopes in place. All generated operations are ordinary
unchecked integer operations. No CLR/Unity Int128 support or injected runtime
helper is required.

For R=2^32, a=a1*R+a0 and b=b1*R+b0:

- t=a1*b0+floor(a0*b0/R), which is less than 2^64.
- u=(t mod R)+a0*b1, which is less than 2^64.
- unsigned high=a1*b1+floor(t/R)+floor(u/R).
- signed high=unsigned high-(a negative ? b : 0)-(b negative ? a : 0), modulo 2^64.

The existing current evidence contains **11 distinct original methods**, of
which **5 are Assembly-CSharp game methods**. Their source ELF byte hashes
were read and matched; 17 SMULH/UMULH instructions are recorded in
`tests/MultiplyHigh64Smoke/original-methods.json`. This is an affected-input
inventory, not a successful repair or reachability claim. Four game methods
have only high-product diagnostics: MoreLivesPopup.GetCountDown,
ResourceLife.RefreshLife, ResourceLife.GetCountDownString, and
ResourceLife.GetBuffCountdownString. RankingModel.SubmitGlobalScoreIfNeededAsync
has independent interface, frame, barrier and exception gaps as well.

Prepared, unexecuted verification: the MultiplyHigh64Smoke project compares
20,392 full-width edge/random products with an independent BigInteger
full-product oracle; checks input producer identity/order, EH scope, result
identity, idempotence and unsupported/malformed-input rejection. The next
centralized batch must additionally exercise the actual HIR/output path and
extract these original method bodies once, reusing B20 unchanged evidence.
Do not rerun B20 export or previously passed suites to validate this source-only
increment. The user's at-least-300 distinct-original-method threshold for a new
concentrated batch remains in force.
