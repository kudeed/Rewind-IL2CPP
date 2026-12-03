# Bounded closed value-class merges

This delta suite exercises the actual ClassMerges.Run implementation and the real MethodPipeline closed-layout predicate against artificial IR. It references the centralized production output through RewindBinaryDir; it does not load game binaries or invoke Recover.

The old three-argument API and existing four-way rule remain. The new rule is separately bounded to twelve alternatives, with at most 24 added blocks and 512 added nodes **from new-rule splits** per invocation, cumulatively across normalization rounds. This is not a bound on historical ordinary-rule growth.

The new rule accepts only I64 metadata class phis whose alternatives resolve through at most sixteen valid single-input phis to closed, known, nonempty value layouts of at most 256 bytes. Open generic definitions, malformed generic instantiations, unknown layouts, dynamic class inputs, phi cycles, any join/relay in a CFG cycle, incomplete or nonreciprocal edges, different incoming scopes, and over-budget cases remain explicit. Existing Separable checks still constrain every split: no adjacent try gate, no use of split results outside immediate successor phis, and exact predecessor/input mapping. Calls stay in copies of the original block with the original scope and full CallInfo.

Groups:
- `closed-flow`: two-level five-plus-three and nine-plus-one alternatives, normal and protected scope; operational interpretation before/after compares memory bytes, selected class, effects, return values, exceptions, and one call per execution path. Checks independent CallInfo slot lists and complete successor phi mappings.
- `rejections`: wrong widths, missing edges/phi inputs, unknown class/layout, changed scope, escaping uses, try gates, join/latch cycles with a nonmetadata loop-carried phi, remote owner CFG cycles, single-phi data cycles, excessive chain/alternative/node counts, and the unchanged old API.
- `budgets`: seven independent joins in one connected function; only six fit the cumulative extra-block budget.
- `layout-predicate`: actual pipeline predicate on known struct/enum, unknown field offset, reference class, an open generic with a recorded size, and oversized layout.

Build against one prebuilt production directory and run only these new groups:

```sh
dotnet build tests/Rewind.Analysis.ClassMerges.Tests/Rewind.Analysis.ClassMerges.Tests.csproj -c Release -p:RewindBinaryDir=/absolute/central/rewind/bin
dotnet tests/Rewind.Analysis.ClassMerges.Tests/bin/Release/net10.0/Rewind.Analysis.ClassMerges.Tests.dll --group closed-flow,rejections,budgets,layout-predicate --report /absolute/evidence/class-merges.json
```

Native gates are centralized. The initial target deserializer remains a diagnostic method until the latest 24-gap baseline is retested; class specialization alone is not a claim of complete typed-frame or Box recovery. This patch does not add a scalar/SIMD STP store rule.
