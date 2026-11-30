# CarEvolve recovery candidate 290 — unvalidated checkpoint

This commit preserves work in progress at the user’s request. The candidate has not been built, recovered, compiled into the game, or tested in Unity. It does not establish whole-game acceptance.

The latest completed run is 289: 18 known unique methods remain unresolved. Prepared fixes are not subtracted from that count. The outstanding 108-byte pointer-Phi copy and the unaligned seven-byte-prefix/header transport are recorded in status.json and the agent checkpoints.

Canonical candidate code is in src/. The accepted SDK and installed game sources on the server remain at their documented baselines. Complete all remaining known fixes before starting consolidated validation. New helper and original-padding dependencies must be carried into later source integration.
