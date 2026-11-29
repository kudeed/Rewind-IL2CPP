# Scalar subword chunks: incremental regression

This executable covers only the new numeric view of an existing SChunk snapshot.
It calls the real Model, ProgramAnalysis and HirBuilder constructors, the actual
address resolution and LoadSem path, and Value/ExtendSem/TruncSem. It does not
fabricate an uninitialized builder or recover a whole assembly.

A native byte/halfword/word read can start inside a larger integral field.
FieldPlace already captures those bytes as SChunk for struct-copy recovery; numeric
consumers previously reported "Chunk value used as data", including after ZExt.
The production change preserves that existing semantic object and snapshots,
then extracts the proved field bytes only when Value requests a number. Width
operations are reapplied in their native order. No field/method names are matched.

Supported: fixed-width integral or integral-enum fields, exactly one intersecting
field, a known layout, a byte range wholly within that field and its owner, and an
exact integer load plus bounded ZExt/SExt/Trunc chain. References, pointer-sized
fields, floating fields, ambiguous unions, unknown layouts, padding and reads
crossing field boundaries remain explicit gaps. The source snapshot is reused;
the patch does not broaden the existing snapshot system's concurrency semantics.

## New groups

- integral-slices: signed/unsigned 16/32/64-bit fields, Char and enum backing,
  high and middle byte/halfword/word slices; an independent byte-array oracle.
- width-chains: zero/sign extension, truncation before extension, and one-bit
  sign extension; all ones, sign boundaries and mixed payload bytes.
- snapshot-copy: one original owner evaluation, survival across later source
  mutation, repeated reads, and unchanged SChunk identity for CopyChunk consumers.
- rejections: crossing fields, overlapping fields, reference/native-sized/float
  fields, unknown layout, wrong load origin and malformed conversion width.

The first four groups interpret the resulting scalar HIR. The added emitted-il
group feeds the actual recovered expression and snapshot through AssemblyEmitter
and BodyEmitter, writes the Cecil assembly, loads it into the CLR, and invokes
64-to-1-to-64 conversions for plain UInt64 and enum-backed fields. It also checks
the widening instructions before AND and comparison. This is not a gameplay
equivalence proof. Original native before/after selection is owned by the
integrator and recorded separately.

Build the fixture once against the already built candidate binaries:

    dotnet build tests/Rewind.Analysis.ScalarChunks.Tests/Rewind.Analysis.ScalarChunks.Tests.csproj -c Release -p:RewindBinaryDir=/absolute/candidate/cli/bin -p:UseSharedCompilation=false -m:1

Run its five new groups together:

    dotnet tests/Rewind.Analysis.ScalarChunks.Tests/bin/Release/net10.0/Rewind.Analysis.ScalarChunks.Tests.dll --journal /absolute/evidence/scalar-chunks.jsonl --report /absolute/evidence/scalar-chunks.json

A failed group can be selected alone using --group. The journal records fixture,
Analysis, Core and Output hashes and skips a previously passed group for that identity.
No historical InlineTemplates, numeric, REV64, SinCos, receiver or Unity tests
are part of this executable. The author has not executed these new fixtures;
the integration runner owns the single candidate build and selected test run.

## Historical native selection

The R24 seven-dependency backlog contains eight Chunk consumers in three
assemblies; this is a targeting list, not a claim that the current patch repairs
all eight. R26-R31 targeted runs did not select these methods.

| Assembly | Native method |
| --- | --- |
| AstarPathfindingProject | Pathfinding.BinaryHeap/HeapNode.get_F |
| AstarPathfindingProject | Pathfinding.PathNode.get_flag1 |
| AstarPathfindingProject | Pathfinding.Collections.AABBTree<T>/Node.get_wholeSubtreeTagged |
| AstarPathfindingProject | Pathfinding.Collections.AABBTree<T>/Node.get_isAllocated |
| Drawing | Pathfinding.Drawing.CommandBuilder.Dispose |
| Drawing | Pathfinding.Drawing.DrawingData/BuilderData/BitPackedMeta.get_isBuiltInCommandBuilder |
| Drawing | Pathfinding.Drawing.Text.SDFLookupData..ctor(SDFFont) |
| PackageTools | Pathfinding.Serialization.Migrations.get_IsLegacyFormat |

The SDF constructor also has separate missing-field/slot-lifetime diagnostics.
Successful extraction cannot erase those unrelated problems. Use assembly plus
metadata token/generic arity when recording selected methods.

The emitted-il follow-up changes test coverage only. If the first four groups have
already passed, run only --group emitted-il against the same production binaries.
