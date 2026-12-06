# Exception scalar state: synthetic full pipeline

Entry: dotnet run --project tests/Arm64ExceptionScalarStateSmoke/Arm64ExceptionScalarStateSmoke.csproj -c Release

Success marker: EXCEPTION_SCALAR_STATE_PASS.

This project supplies a synthetic Itanium table to the real A64Lifter.LiftCore,
then runs the production MethodPipeline.Lift pass order, HirBuilder, and
BodyEmitter. The test adapter supplies only the table; it does not construct
the recovered IR or replace normalizer passes.

The complete positive functions have seven protected call sites: six effectful
managed calls and one original explicit null-throw helper. Four secondary pads
set the saved low word to 0, 1, 2, or 3; the primary pad retains the value from
the actual throwing call. A normal callee return mutates the original object
field. This distinguishes the original register value from a later repeated
field read, and distinguishes each throwing point from the body's last value.
The emitted method is checked across negative, zero, positive, and boundary
integer states, all six call failures, the original null guard, and normal
return. Register choice, addresses, and branch-only LSDA stubs vary.

Negative cases preserve refusal for high-word use, unknown/reference sources,
uncovered/ambiguous exception ownership, effectful secondary prefixes, changed
native bytes/limits/LSDA/scope, changed capture values and call targets, private
address escape, removed original calls, and moved original loads. Mutations are
applied only after the real lifter has produced and sealed an accepted proof.
These are source fixtures; their expected counts are not executed results.

The new private address is not a physical frame slot and carries no HandlerSave
permission. A removed original call remains unproved unless an exact replacement
contract is available; this first implementation supplies no such exemption.
The load-order certificate allows only same-scope unique-edge linear concatenation.
A native stack load moved across scopes by a separate pass remains conservatively held.

The two saved original methods 060009DB and 0600113C have 137 mapped protected
calls in the static r6 plan. That is evidence coverage, not 137 recovered or
validated methods. This project does not load the game's model or recover its
original methods. The separately refused 0600219C end_catch prefix is outside
this patch's permission.
