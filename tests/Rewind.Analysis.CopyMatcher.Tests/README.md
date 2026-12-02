# Copy matcher incremental regression

Run `dotnet run --project tests/Rewind.Analysis.CopyMatcher.Tests -c Release -p:TreatWarningsAsErrors=true`.
Both groups run by default. Optional arguments: `--group hash-isolation,arm64-pages --report <new-report.json>`.
The fixture references the source projects and runs in the recovery CI workflow.

`hash-isolation` invokes the actual `CopyMatcher.Find` for ARM64 and x64 images containing valid listed
twins, an invalid listed body after a valid instruction prefix, two identical unlisted copies separated by
another invalid body, and a changed return constant. At least two refinement rounds exercise both new body
descriptors and cached body keys. Invalid bodies must not match, and their accumulated hash prefixes must
not poison either neighboring copies or later rounds.

`arm64-pages` invokes the actual matcher on closed ADRP/load and ADRP/add overwrites, a page carried across
a basic block, and a page returned directly. Same-global relocated code remains matchable. Different global
pages and offsets remain distinct. A small interpreter of only these fixture instructions checks the actual
memory addresses and return values that a false match would change.

These new groups do not load the game model, run MakeProgram/Lift/Recover, or rerun historical suites. This
change does not lower NearCopyFinder's metadata-anchor threshold or register a game-address alias.
