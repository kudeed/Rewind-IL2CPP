# Root-only N8 installation

These are proposed files/patches, not modifications of N8. Merge the source component and producer first, then copy `InlineEligibilityDiagnostics.cs` into the new N8 directory and apply `program-csproj.patch` to the exact recorded base. Merge `request-contract.json` into the request before freeze. The requested owner is selected from the already loaded model by the original UniTask MethodDef token/index; this does not claim a template, instance or body result.

The patch adds the new adapter after the one existing model load, binds the exact resolved original MethodDef immediately before its normal recovery, and pairs End in the existing finally chain. Finish/Dispose restore exactly two additional independent hooks. Existing four rule hooks and two discarded-result hooks/budgets are unchanged. A missing Begin is reported as missing lifecycle, never as a clean no-events method.

Files to pin in the source snapshot: both producer files, `tools/diagnostics/InlineEligibility/*.cs`, its `.props`, this adapter and the applied Program/csproj. The merged request is frozen separately. The independent saved-output reader and its unchanged canonical JSON/counter/interval helper live in checkpoint-v17/nonvoid-discard-r8 and receive their own input pins; they do not alter the original recovery source.

Readback after the one original run (root only):

```sh
python3 /data/projects/bus-fever/continuation-v11/checkpoint-v17/nonvoid-discard-r8/read-inline-eligibility-r8.py OUTPUT/inline-eligibility-samples --request FROZEN_REQUEST --output FRESH_READBACK_JSON
```

First/latest are bounded scalar facts for retained stable keys. No full HIR snapshots are recorded, and index overflow remains explicit. A known statement PC does not identify a member's native operation: `anchor_operation_pc` is always null. Candidate/cache absence is unknown. Template or route acceptance is not final original recovery, ABI/access acceptance or runtime semantics.

Author execution: zero build/test/Model/Recover/Lift. Root central source gates must validate the new pure observer cases before the normal N8 batch.
