# InterfaceTypeTestSmoke

Regression for the caller proof used by the existing API-anchored, complete ARM64 `ManagedClassIsInst` helper contract. The native instruction matcher is unchanged.

The new interface-target rule admits only null, genuine string/array declarations, an actual type-correct boxing expression, an exact fresh ordinary managed allocation, or a sealed ordinary managed source. Class sources require matching native metadata identity and flags, the full closed base chain ending at canonical corelib Object, and no Import, WindowsRuntime, native import/WinRT bit, or known COM root. Interface-typed, Object-typed, unsealed factory, opaque, and annotation-only sources remain explicit. The old class-target proof remains unchanged.

The test uses the normal Il2CppModel constructor with an empty in-memory image, then supplies explicit model/metadata fixtures; it does not load a game model or emulate the native COM helper. It covers both the proof gates and real emitted CIL execution: matching/null interface results, return/null comparison/unused results, producer and fresh-allocation effects, evaluation count and ordering, and propagation of the identical producer exception. It deliberately does not repeat native registration/mutation tests.

Run after adding `InternalsVisibleTo("InterfaceTypeTestSmoke")` to Rewind.Analysis (owned by the integration agent):

```
dotnet run --project tests/InterfaceTypeTestSmoke/InterfaceTypeTestSmoke.csproj -c Release
```

No command-line arguments. The generator defines 36 emitted cases and 81 runtime paths; these are planned counts, not an execution receipt.

Real caller boundary: Assembly-CSharp 0600083B BusJam.Vehicle.PlayHitAnim gets its source from Fsm.get_Current(), declared BusJam.Common.IFsmState. That dynamic interface source is not proved non-COM and still falls back explicitly. This patch claims zero verified game caller recoveries until the integration candidate run. Existing Arm64ManagedIsInstSmoke Object-to-interface refusal remains valid; its class positives are unchanged.
