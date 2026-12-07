# Rewind recovery workbench

One offline command replaces repeated searches through completed recovery batches. It compares every original identity, finds repeated failure shapes, extracts small pinned evidence cases, maps them to existing production rules and fixtures, and prepares a draft central-batch plan.

It reads saved evidence. It does not run Model, Recover, DiagnosticLift, .NET builds, game code, Unity or export. Its fixture and report counts are never recovered-original or acceptance credit.

## mj0 usage

Run from /opt/mj0-recovery-worktrees/rewind-v15-stack-barrier:

    sudo -n python3 -B tools/recovery_workbench/workbench.py analyze \
      --before /data/projects/bus-fever/continuation-v11/checkpoint-v17/central-recovery-batch-r10 \
      --after /data/projects/bus-fever/continuation-v11/checkpoint-v17/central-recovery-batch-r11 \
      --output-dir /data/projects/bus-fever/continuation-v11/checkpoint-v18/rewind-workbench-r1 \
      --max-cases 64

The report directory must be outside both frozen input batches. No dependency installation or new checkout is needed. mj0 uses sudo to run as the repository owner. A maximum of 64 produced 44 cases covering all 60 observed families; default 12 explicitly reports uncovered families.

The five outputs are:

| File | Purpose |
| --- | --- |
| index.json | Exact-identity delta, separate recovery/observation and readback changes, unique-method failure groups and helper callsites |
| cases.json | Representative original evidence, hashes, ARM64 byte reconstruction, bounded branch-call windows and missing coverage |
| plan.json | Existing fixture/source mapping, unique work owners, unfinished/historical split and blocked next-run recipe |
| summary.md | Human-readable findings and their limits |
| run.json | Timings, tool hashes, output hashes and zero-execution/zero-credit receipt |

Subsequent lookups use the report, avoiding another scan of the saved batches:

    sudo -n python3 -B tools/recovery_workbench/workbench.py status \
      --report-dir /data/projects/bus-fever/continuation-v11/checkpoint-v18/rewind-workbench-r1

    sudo -n python3 -B tools/recovery_workbench/workbench.py show \
      --report-dir /data/projects/bus-fever/continuation-v11/checkpoint-v18/rewind-workbench-r1 \
      --original-id Assembly-CSharp:0x0600012F

The status/show commands check generated artifacts against run.json. They do not claim to reverify changed source evidence. Run analyze again when the frozen inputs or workbench code changes. Equal artifacts are not rewritten, and the receipt is published last so a partial report is rejected.

## How to use the results to fix a shared rule

1. Select a family from index.json, inspect its representative in cases.json and its existing fixture in plan.json. Co-occurring diagnostics are leads, not proof of one cause.
2. Use exact original identity, input pins, native bytes and generic context. A native address alone is not method identity. Case instruction windows are excerpts; the complete original and EH/metadata remain authoritative.
3. Assign one owner to each shared rule. Consult the fixture catalog before creating another test. Retain positive and negative evidence for effects, call order, exception paths and ABI return/receiver lanes.
4. Author the shared rule and any missing native fixture. Do not discharge an error by deleting effects, suppressing a diagnostic or manufacturing a public-boundary note.
5. Root integrates source changes and waits for at least 300 new, real, distinct affected original methods before centralized Rewind build/test/matcher/export. Freeze that source and request. Preserve the required proof obligations by reusing passes with unchanged inputs and rules; execute only affected, failed or previously unrun stages. Family membership, historical cases and fixtures do not establish new affected-method credit. A failed post-processing stage never authorizes replay of completed originals.
6. Compare that completed batch with the previous one using this tool. Preserve failed evidence and record exactly what changed.

The supplied completed N11 request is an input to planning, not a command to rerun it. The generated plan remains a draft; it does not grant execution authorization or claim that the next request has been frozen.

## Fixture types and proof limits

- Existing C# native/MIR/HIR fixture projects remain the production-rule tests. The catalog lists exact existing paths; it does not mark them passed or replace required tests.
- cases.json is a saved-evidence fixture pack. It reconstructs complete ARM64 instruction bytes and checks hashes, identities and direct-branch targets. It does not deserialize saved HIR and present that as current-source recovery.
- tests/recovery_workbench contains tool-contract fixtures: deliberate duplicate identities, missing inputs, wrong pins, altered branch targets, historical padding and incomplete report sets. They validate the tooling, not game semantics.
- The reader verifies saved HIR bytes, request/observation/readback links and original metadata/native receipt pins. It does not reread the entire native input merely to reuse completed observations. The case pack verifies the selected methods' native byte slices independently.
- An unchanged HIR and recovery result can accompany changed readback contracts. Report both facts rather than attributing every changed error to the latest code commit.

## Central offline verification

From the repository root:

    sudo -n python3 -B -m unittest discover -s tests/recovery_workbench -p 'test_*.py' -v

This command tests only Python evidence tools. It does not relax or consume the original-method centralized Rewind build/test gate.

The workbench uses Python's standard library. Its modules can also be called individually; use --help on evidence_index.py, casepack.py and plan.py. The unified command is the default workflow so all outputs share one checked input context.

## Continuation

Read docs/recovery-workbench-experience.md and the latest docs/checkpoints/v18-workbench-r1.json before repeating an investigation. The live reports include exact input and tool fingerprints. A historical CURRENT pointer or older source checkout does not supersede them.
