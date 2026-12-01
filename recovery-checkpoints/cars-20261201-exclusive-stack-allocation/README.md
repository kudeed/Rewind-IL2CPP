# Exact shared stack storage across exclusive native branches

Car Evolve `io.heseri.car` 1.5.14 (11039). Rewind base: `488e39b`.

The previously native/strict-clean 29472 `SphereCastAtTransform` had two original
exclusive 512-byte allocations at the same entry-SP displacement. Normalization
could retain either pointer at their join; two independent emitted locals left
one branch reading its sibling's uninitialized pointer. The generic Analysis
rule groups only exact equal entry-SP displacements and extents, outside protected
regions, after the existing allocation/use proof, pairwise nonreachability and
must-definition coverage. Both original allocations and memset calls remain.
No game method/type/name/address/extent is hardcoded in the production rule.

All 293 checked-in Analysis source files are byte-identical to the SDK actually
built and used in the accepted original 29472 recovery. That original run and
its HIR/Cecil proof are reused; no previous 80-root batch was rerun. The corrected
one-method source export passed with 353 Round and one Negate boundaries, zero
strict diagnostics and exact original IL/identity proofs. It feeds Main wiring.
The source-export tool's default resolver also searches its working directory;
the successful invocation used the original dll_default dependency directory.

## Complete candidate census for this rule

The original metadata names 6,290 Assembly-CSharp, 2,762 firstpass and 1,209
EnvKit declarations. Direct bodies plus native generic instances comprise 10,404
different native bodies. All 10,404 have exact original unwind function extents;
no guessed/fallback range was needed. Every instruction pair in those extents
was scanned for the rule's constant SUB-register,SP,#extent / MOV SP,register
shape. The scan found six sites and exactly two bodies with repeated extents:

* 29472: corrected; reuse its original-input, HIR, emitted-IL, mutual-exclusion
  and all-pointer-reads-defined proof.
* 30083 `TestCompiled`: both 3,072-byte allocations lie on the same actual
  ten-instruction native path. They are separate live regions. The production
  rule's exclusivity guard must refuse sharing; no recovery/source rewrite is
  warranted for this rule.

This is complete coverage of this precise native pattern in the three named
assemblies, including native generic instances. It is not a claim that all
possible Rewind defects or complete game behavior have been validated.
`native-scan.json.gz` retains every scanned identity, exact extent and byte hash.

## Incremental validation

`RequiredExclusiveStackAllocationSmoke` runs six positive shapes, 23 refusal
shapes, and 512 generated DAGs checked against independent exhaustive path
execution (68 accepted, 444 refused). All 7,663 assertions passed. It tests
same storage identity, branch/loop/EH restrictions, missing definitions, phi
edges, scope and deterministic grouping. It does not replay accepted game tests.
The test used the frozen accepted Analysis/Core DLLs, with all source files
verified identical to the checked-in rule source.
