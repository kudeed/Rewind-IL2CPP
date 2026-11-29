# PAP default-game dependency scope audit

These tools read current managed artifacts and recorded native metadata. They do not
run game assemblies, recover native methods, export whole assemblies, or modify the
game project. The output supports a reviewed choice of which optional dependency
components belong in the current game repair queue.

## Two separate questions

1. Does the game have a demonstrated entry into a dependency method or component?
2. Has the user authorized recovery of that dependency implementation?

An assembly reference alone does not answer either question for every method in the
assembly. An absent direct call alone also does not establish unreachability.
Virtual calls, Unity component activation, generic sharing, reflection, and incomplete
native caches must remain explicit uncertainties.

A default-game scope exclusion means that a reviewed optional component family is
outside the current serialized and compiled game entry points. Its source and
original Rewind diagnostics remain intact. This is not a claim that an arbitrary
future scene, runtime configuration, or reflection call cannot activate it.

## Managed inspector

Build this standalone executable against the already built Mono.Cecil binary:

```sh
dotnet build tools/pap_scope/ScopeInspect.csproj -c Release \
  -p:CecilPath=/absolute/path/to/Mono.Cecil.dll \
  -p:NuGetAudit=false -p:UseSharedCompilation=false -m:1 -nodeReuse:false
dotnet tools/pap_scope/bin/Release/net10.0/ScopeInspect.dll \
  /absolute/path/to/Library/ScriptAssemblies \
  /absolute/path/to/reference/assemblies \
  /absolute/path/to/audit-output
```

The seven target dependency names are listed at the top of Program.cs. The inspector:

- Records hashes, assembly identities, references, and IL-body shape counts.
- Distinguishes reference DLL IL RVAs from original native method addresses.
- Records actual managed call and function-pointer edges into those dependencies.
- Records typed base, interface, field, parameter, and return dependencies.
- Records component creation and reflection call sites for review.
- Records all game string operands and game call edges.
- Records unresolved custom attribute arguments instead of treating them as known.
- Never loads a game assembly into the CLR for execution.

A DLL whose available method bodies are all `ldnull; throw` is a metadata/reference
artifact, not a usable runtime implementation. Neither an assembly version of
0.0.0.0 nor a matching basename proves behavioral or serialization compatibility.

## Reviewed scope manifest

`build_scope_manifest.py` consumes a policy JSON located with the validation
evidence, original component binding ledger, current compiled metadata receipt,
inspector output, original native Model method index, and historical clean receipts:

```sh
python3 tools/pap_scope/build_scope_manifest.py \
  --policy /absolute/evidence/DEFAULT_SCOPE_POLICY.json \
  --methods /absolute/evidence/scope-metadata/methods.jsonl \
  --binding-ledger /absolute/evidence/full-original-script-bindings.tsv \
  --compiled-metadata /absolute/evidence/COMPILED_ASSEMBLY_METADATA.json \
  --inspector /absolute/evidence/scope-audit \
  --prior-clean-matrix /absolute/evidence/R26_R31_REUSE_MATRIX.json \
  --out /absolute/evidence/SKIP_DEFAULT_GAME_SCOPE.json
```

The policy records explicit authorization, assembly, component family names and
expected historical counts, report hash, reviewed dynamic source paths/hashes and
their contracts, and conditions that reopen an exclusion. Those policy assertions
require human or agent review; this script does not infer them from low call counts.

The script checks that:

- Candidate families have no original component bindings.
- Current compiled binaries still match the metadata and inspector hashes.
- They have no current compiled TypeRef, method edge, or named game string.
- Game AddComponent calls use concrete known generic arguments outside the families.
- Reviewed dynamic creation source files have not changed.
- Every selected historical report row maps to one original assembly-qualified
  method identity, including generic arity.
- Clean-method intersections are computed as sets before queue counts are updated.

Headerless report rows are parsed as five tab-separated columns. Matching by printed
signature is allowed only to resolve exactly one original Model method; ambiguous
generic overloads fail closed. The manifest identity key is assembly plus MethodDef
token plus method and declaring-type arity. Tokens from different assemblies must
never be merged.

## Queue semantics and validation scope

Keep separate states for demonstrated game requirements, explicitly excluded
default-game components, and unresolved references. Do not convert unresolved
methods into a count of mandatory game fixes.

Union exclusion keys with clean-result keys. A previously repaired method can also
be out of scope, so subtracting both counts independently would be wrong. A scope
change may cancel future queued tests for that family, but must retain existing
receipts and generic Rewind defect evidence.

For the current evidence, active GridGraph/NavGraph drawing methods remain unknown
until a real guard or call-chain proof is available. The lack of a serialized
showGraphs field is not proof that it is false. BehaviorDesigner Runtime has actual
game wrapper bindings and EnableBehavior calls; it must not be confused with the
separate Quantum.BotSDK stack.

Validation data, original binaries, complete user assets, and generated inspection
outputs belong in the external validation directory and are deliberately excluded
from this code commit.
