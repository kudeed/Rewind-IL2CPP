# Merged virtual calls with used results

This incremental suite covers native code that merges different virtual code pointers, receivers and hidden MethodInfo values before a call whose integer or reference result is consumed. It exercises the production HirBuilder with real CFG and AAPCS64 ABI objects. Recovered virtual entry semantics are seeded at the existing lifter/HIR boundary; no production resolution algorithm is duplicated.

The emitted HIR is executed by a deliberately small control-flow interpreter. Each selected arm returns a distinct observable value, records its exact receiver and argument, and can throw. Tests verify correct result storage, exactly one invocation, receiver/target correlation, exception propagation before the result join, and unchanged exception scopes. Unsafe edge pairings, foreign merges, hidden descriptor mismatches, extra pointer uses, duplicate ABI slots, incompatible signatures and multiple-register/byref results must refuse recovery.

The clr_emit group also sends the recovered HIR through the production BodyEmitter, writes a real Cecil DLL, loads it into the CLR and invokes both choices with normal and throwing implementations. A real emitted finally counter must run exactly once on both return and unwind. The fixture supplies the Cecil type/member map directly, so this additionally verifies HIR-to-IL execution rather than the unrelated metadata-to-assembly reconstruction.

Groups: correlated, result_flow, exceptions, reject_unsafe, clr_emit. Run only these new groups against the candidate production CLI:

```sh
dotnet build tests/Rewind.Analysis.MergedDispatch.Tests/Rewind.Analysis.MergedDispatch.Tests.csproj -c Release -p:RewindBinaryDir=/absolute/candidate/bin
dotnet tests/Rewind.Analysis.MergedDispatch.Tests/bin/Release/net10.0/Rewind.Analysis.MergedDispatch.Tests.dll --report /absolute/report.json --journal /absolute/groups.jsonl
```

Use --group to select only a failed or changed group on a subsequent run. The report records the analysis binary SHA256. This bounded HIR proof does not establish whole-method native or gameplay equivalence; the selected PAP AddToTaskList native method must be separately compared with its preserved baseline. Old suites, full assembly exports and Unity runs are not part of this command.
