# Managed IsInst registration: empty locale integration regression

## Concrete production failure

B3 source 557422c48215b9dc4bf3f231ed588572e11568d3 passed the separate native-shape and consumer suites, but the real export still reported 0x1F2D8D0 as unidentified. The isolated registration probe, compiled against frozen B3 DLLs only, showed all 15 complete native bodies/FDEs, decoding, layout and defaults pointer gates passing. `FromExports` failed when its image reader returned null for locale address 0xD3DB6E.

The original native byte at that address is **00**, an empty locale string. The old NativeShapeSmoke delegate incorrectly returned `"C"`; the shared helper-name reader intentionally rejects empty names, so the mocked positive missed this real registration boundary. That old mock is corrected to the frozen empty string in this change, with its previous version preserved in B3 git/probe evidence. The 120 consumer executions are unchanged and are not rerun by this project.

Only Arm64ManagedIsInstShape's dedicated anchor reader additionally accepts an actual NUL byte in readable, nonwritable, nonexecutable, non-zero-fill data with no conflicting mutable/executable/zero-fill alias. System and Object still require their exact names. The shared Arm64ExportHelperShapes.ReadOnlyText contract is unchanged.

## New test scope

This executable runs only the newly affected registration boundary. It does not call NativeShapeSmoke.Run or ManagedIsInstConsumerSmoke.Run.

The default fixture packages the existing SHA-checked complete native bodies and actual anchor bytes in a small synthetic **ELF container**. The actual ElfImage implementation reads the dynamic exports, RELA, RELRO and full FDEs; actual CompleteBodies, FromExports and Add run with no delegate mocks for strings or code. The ELF container is synthetic; the native body and anchor byte evidence is frozen. A separate synthetic `C\0` locale verifies the ordinary short-string case.

Negative cases preserve rejection of permission/alias ambiguity, missing NUL, non-ASCII bytes, unmapped/overflowing addresses, empty System/Object names, unresolved defaults pointers, truncated/chained/duplicate FDEs, known interior entries, managed entries and missing exports. Existing conflicting helper kinds remain unchanged; a conflict at the implementation alone does not conceal a separate proved branch alias.

`Add` is exercised using empty metadata containers solely to provide version/context APIs. No registration scan or global-metadata.dat load occurs, and no game method/type is recovered. The entries from the external image are only native FunctionTable plus Exports, so this does **not** claim to reproduce the full game's ModelCodeContext, all existing runtime helper kinds, or consumer acceptance.

## Coordinator command after one frozen B4 build

```sh
/opt/dotnet10/dotnet /dev/shm/rewind-bus-batch03-artifacts/bin/Arm64ManagedIsInstRegistrationSmoke/release/Arm64ManagedIsInstRegistrationSmoke.dll --native-image /data/projects/bus-fever/inputs/native/libil2cpp.so
```

The external option adds only the same new registration gate on the SHA-bound original ELF. It does not run old suites or load a game model. Without the option, only the compact ELF fixture and its rejection cases run.

Final production confirmation must come from the single B4 export: the complete-contract registration log and changes to 0x1F2D8D0 unknown-call observations. Passing this narrow executable alone is not that confirmation and does not count methods as fixed.

Source was prepared without build, test, or native-model execution by the implementing agent.
