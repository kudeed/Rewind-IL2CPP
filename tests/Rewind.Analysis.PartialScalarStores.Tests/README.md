# Partial scalar field stores

This delta suite verifies the shared partial-store recovery rule through the real BodyEmitter, Cecil serialization, and CLR execution. It references a prebuilt RewindBinaryDir and never builds production projects transitively.

Groups:
- `integral-clr`: signed/unsigned/char fields of 2/4/8 bytes, low/interior/high subwords, class and byref struct destinations, plus signed/unsigned enum backing fields. An independent byte-array oracle checks every preserved byte.
- `evaluation-order-clr`: one receiver call and one RHS call; the RHS changes untouched bits and reassigns the source reference; null destinations still execute the RHS, and an RHS exception precedes the destination fault.
- `rejections`: cross-field, overlapping, reference, pointer, native-size, float, boolean RHS in an integer native lane, unknown layout, release/exclusive stores, wrong instruction width, missing/misaligned source, and DMB barriers. Low-byte rejected accesses cannot replace the complete field.

The RHS must already have fixed-width integer or enum semantics; integer IR storage alone is insufficient for a float/reference/aggregate. Explicit integral bit-cast results remain eligible.

Only ordinary unsigned-immediate ARM64 STR in known little-endian ELF input is supported. The complete fixed-width containing field must have a unique known layout. Class receiver values and struct location ingredients are captured before the RHS; field address calculation and reading the old value follow the RHS. Unsupported locations retain diagnostics. Existing read and PChunk copy semantics are preserved.

Build this fixture against the integrator's single production output:

```sh
dotnet build tests/Rewind.Analysis.PartialScalarStores.Tests/Rewind.Analysis.PartialScalarStores.Tests.csproj -c Release -p:RewindBinaryDir=/absolute/central/rewind/bin
```

Run new groups only; the journal identity binds fixture, Analysis, Core, and Output hashes and skips previously passing groups with the same binaries:

```sh
dotnet tests/Rewind.Analysis.PartialScalarStores.Tests/bin/Release/net10.0/Rewind.Analysis.PartialScalarStores.Tests.dll --group integral-clr,evaluation-order-clr,rejections --journal /absolute/evidence/partial-stores.jsonl --report /absolute/evidence/partial-stores.json
```

Native validation belongs to the centralized incremental gate. The two small setters should be complete native successes; the larger deserializer may only lose the partial-store subset of its existing diagnostics. No game, SDK, method name, or token is used in production recovery rules.
