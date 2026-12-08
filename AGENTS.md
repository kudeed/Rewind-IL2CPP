# Bus Fever v18 recovery workflow

This branch continues the mj0 Bus Fever recovery. Follow the user's current instructions and the existing project workflow before starting new work.

## Resume from actual evidence

Read `/data/projects/bus-fever/CURRENT-v19.json` (or the newest CURRENT-vN.json if advanced) and `/data/projects/bus-fever/continuation-v11/WORKFLOW.md` first. The workflow entry resolves to `/data/workspace/recovery-workflow/WORKFLOW.md`. Do not substitute an unrelated project's AGENTS.md. Inspect current source, completed stages, saved originals and the latest ledger before changing anything.

## Batch and incremental validation

- The existing user threshold is at least **300 new, real, distinct affected original methods** before a centralized Rewind build/test/matcher/export batch. Candidate family sizes, old fixes, historical regression obligations, fixtures and repeated addresses do not supply new affected-method credit.
- A frozen batch may continue by stage. **Reuse passed evidence when its inputs and rules are unchanged. Execute only affected, failed or previously unrun stages.** A small source or fixture correction does not justify another whole regression run.
- Keep the required proof obligations satisfied through valid retained evidence and necessary new observations. The number of obligations is not an instruction to execute every test again.
- If post-processing fails after Model/Recover or independent readback completes, preserve those completed outputs and resume only the failed post-processing stage. Never rerun completed originals to repair a reader assertion or receipt.
- Read existing failures and identify a concrete cause before another execution. Preserve the failed logs and receipts; append a separate correction or continuation. Do not rewrite frozen requests or results to make a retry pass.
- Derive cohort counts from the pinned request and verified ledger contract. Do not copy old literal cohort sizes into new readers.

## Parallel work and reporting

Use separate author trees for parallel shared-root repairs. The root agent reviews and integrates changes and owns centralized execution; repair agents should not independently start builds, tests or recovery. Keep recovery development moving while the root handles saved-evidence closeout.

Report exact newly unblocked originals, the remaining blocker count, the current concrete cause and evidence limits. Test counts, diagnostic events and tool development are not recovered-method credit. Static PE/ABI/access candidates are not whole-method semantic or runtime acceptance.


## v19 operational corrections (mandatory)

### Remote cooldown and queue discipline

- mj0/Instabox remote operations have a cooldown after timeout, offline response, or transport failure. **Stop issuing remote commands immediately. Wait at least 120 seconds (or the longer cooldown explicitly reported by the server), then issue exactly one lightweight heartbeat** (`date`, boot ID, disk free, process/queue status). Resume only after that heartbeat confirms the same machine is online. Do not enqueue repeated probes, duplicate a timed-out command, reset the remote worker, or switch to another server as a workaround.
- Before resuming, inspect `remote_list`, pending/running jobs and the latest `CURRENT-vN.json`. A command whose result is unknown must be reconciled by job ID/log before retry; never submit a second copy merely because the first response was delayed.
- Keep remote calls small and bounded. Avoid broad `readelf -rW`, recursive full-disk scans, repeated whole-tree `find/grep`, or large file dumps on a nearly full server. Prefer exact function/address reads and existing indexes. If an operation times out, do not immediately repeat the same expensive operation.

### GitHub authentication and publishing

- On mj0, the active GitHub CLI login is in root's gh config. **Use `sudo -n gh ...`** for GitHub operations. `gh auth status` as `wooz` may report logged out; that is not proof the machine lacks GitHub access. Verify with `sudo -n gh auth status` before concluding authentication is unavailable.
- For this Rewind worktree, use `sudo -n git -c safe.directory='*' -C /opt/mj0-recovery-worktrees/rewind-v15-stack-barrier ...`; the worktree is root-owned and plain git as `wooz` can fail with dubious-ownership protection. Use `sudo -n gh` for PR/release/API operations and `sudo -n git ... push` for the configured Git remote.
- Do not use ChatGPT GitHub contents write APIs, alternate accounts, or interactive auth prompts when the user asked for `gh` CLI. Do not claim a push before verifying the remote branch with `git ls-remote` or `gh api` under the authenticated root context.
- Before commit/push, check branch, HEAD, clean/dirty status, diff, identity and remote. Commit only the intended source/docs/tests; push the named v19 branch. Never force-push or rewrite frozen evidence.

### Source of truth and durable instructions

- Update this `AGENTS.md` whenever the user corrects an operational rule or a repeatable workflow failure is found. Make an append-only, reviewable edit; do not replace existing rules or unrelated project instructions.
- Update `/data/projects/bus-fever/CURRENT-vN.json` after each durable checkpoint with exact branch/HEAD, dirty files, artifact hashes, validation actually performed, remaining counts and next action. Keep candidate coverage, diagnostic events, source changes and accepted original-method recovery credit separate.
- The v18/v19 Rewind evidence and tests are reusable. Never rerun a completed stage unless its input hash or relevant rule changed, or the stage itself failed. Resume only the failed stage and preserve the original receipt/log.

### Rewind batch gate (reaffirmed)

- Until the global unresolved game-method queue is zero, central Rewind build/test/matcher/export requires **at least 300 newly affected, unique original methods** caused by semantic source changes. Family membership, old fixes, historical regressions, diagnostics, fixtures, repeated callsites and tool development do not count.
- A diagnostic-only change (including this ClassInit precedence fix) earns zero recovery credit. Do not compile/test it alone merely to see whether it works. Accumulate the qualifying new affected-original set, then run one centralized batch. Reuse unaffected test results.
- Rewind helper precedence: an exact, complete, single-instruction ARM64 `B` alias proven to resolve to the exported public API is stronger evidence than a conflicting signature-library seed at that alias address. It may override that seed only when the complete body/extent/API contract is proven. A guarded multi-instruction wrapper is not equivalent: retain the existing strict compatible-`ClassInit` seed requirement and preserve/report incompatible conflicts. Never generalize this precedence to arbitrary helpers or incomplete prefixes.

### Native helper evidence classification

- A helper that `HelperDiscovery` recognizes but HIR deliberately retains pending caller-level proof is **not** an unidentified native function. Record it in `HMethod.RetainedEffectfulNativeCalls`; reserve `UnidentifiedNativeCalls` for addresses with no recognized helper contract.
- Both categories remain opaque semantic effects and must block any proof gate that requires no unresolved native calls. Splitting the counters improves triage only; it does not create method-recovery credit or permit removing the call.
- When a known helper is retained, report its HelperKind, target address and pending proof family. Do not use the generic `call to unidentified native function` message for it.
- New materialization/readback harnesses must serialize both `unidentified_native_calls` and `retained_effectful_native_calls`; do not reinterpret frozen v18/R14 receipts in place.

### Direct InterfaceInvokeDataEntry result-pair proof

- A direct `InterfaceInvokeDataEntry` result may be typed as `SInterfaceEntry` only when one exact IntReturn projection feeds exactly two I64 loads at offsets 0 and 8, both loads and one indirect dispatch are in the same block and in original order, the two loads have no other users, and the one dispatch uses the target load as its target, the original receiver as `this`, and the +8 load at the exact hidden MethodInfo ABI position.
- Require a closed interface TypeInfo, a constant in-range interface slot, a unique closed slot contract, known non-shared ABI, and `ClosedInterfaceDispatchContract` signature agreement. Refuse cross-block, extra-use, duplicate-load, extra-call, generic-method, open-generic, or speculative cases.
- Keep the original helper call as an opaque effect, record it in `RetainedEffectfulNativeCalls`, and block whole-method semantic acceptance. This proof only types the pair and enables the existing `SVTable`/`BuildCall` path; it does not erase lookup, variance, RCW, initialization or failure effects.
- Every recognized helper that falls through to the generic untranslated-helper path must be recorded as retained-effectful, not silently omitted from both native-call ledgers.

- Mark-only stack-frame barrier refusals must distinguish address/ABI failures from `frame-owner-not-typed` and cross-object slots. These are diagnostic-only; never elide a barrier merely because its address is stack-relative. The slot must remain wholly inside one exact typed frame object or be covered by another complete existing proof.
