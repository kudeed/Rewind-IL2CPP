# ARM64 managed class IsInst — B3 incremental regression

This executable is new to B3. It does not run B1 tests or load a native game model.

Production recognizes an entire 252-byte ARM64 implementation and whole B-only aliases. The public assignability/interface exports identify argument roles and target-class predicates. Public GetCorlib and Init/ClassFromName bind the fallback slot to the actual corlib System.Object using immutable System/Object literals, the exact store and a dominating native defaults-root definition. FDE boundaries remain mandatory.

The implementation still contains genuine imported/COM interface query, cache, lock and release behavior. The new helper kind is deliberately distinct from general IsInst. Its caller gate permits only closed non-interface reference classes with a complete non-import/non-WinRT ancestry to the canonical corlib Object. Under this target proof the interface query arm cannot execute, even if the source has declared System.Object type. Interface, Object, value-type, open generic and unknown-layout targets remain explicit unsupported calls. No claim is made that Android lacks COM behavior.

The result is always a managed reference/null. The actual operand declaration is checked; scalar/aggregate/pointer annotations cannot fake a reference. Recovery materializes the result at the original call instruction. The fixture exercises the production HIR capture, cleanup and BodyEmitter and executes emitted IL for exact identity/null behavior, producer count, intervening effects and propagation of the original exception.

Native fixtures are small complete runtime-function instruction excerpts bound to the original input hash. They are never executed. The native tests mutate every IsInst instruction, all public wrapper instructions and each required defaults-slot operation, and reject truncated bodies, missing anchors, wrong class layouts, mutable/unresolved GOT entries, wrong literals and branches bypassing the root definition.

At patch handoff this source has not been compiled or executed. The coordinator builds the frozen B3 batch once with warnings as errors, runs this new executable once, then inspects actual affected BusJam methods in the shared stage export. Passing this fixture alone does not close the entire 786-method native helper impact set, interface dispatch, or gameplay restoration.
