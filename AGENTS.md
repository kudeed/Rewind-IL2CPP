# Bus Fever v18 recovery workflow

This branch continues the mj0 Bus Fever recovery. Follow the user's current instructions and the existing project workflow before starting new work.

## Resume from actual evidence

Read `/data/projects/bus-fever/CURRENT-v18.json` and `/data/projects/bus-fever/continuation-v11/WORKFLOW.md` first. The workflow entry resolves to `/data/workspace/recovery-workflow/WORKFLOW.md`. Do not substitute an unrelated project's AGENTS.md. Inspect current source, completed stages, saved originals and the latest ledger before changing anything.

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
