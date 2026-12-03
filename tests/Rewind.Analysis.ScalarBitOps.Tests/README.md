# Scalar bit operation incremental regression

This fixture references frozen production binaries through `RewindBinaryDir`; it does not rebuild them.
Run one new group with `--group scalar-clr`, `--group instruction-state`, or `--group rejections`, plus `--report <path>`.

- `scalar-clr` feeds actual ARM64 RBIT/REV and x64 BSWAP byte sequences through MethodPipeline, BodyEmitter, and the CLR. Signed/unsigned 32/64-bit values include every one-hot bit, extrema, alternating patterns, and deterministic mixed values. The oracles independently reverse one bit at a time or use byte-order readers. By-ref source fixtures verify a single emitted load and unchanged source storage.
- `instruction-state` executes the actual decoder and lifter with dynamic SSA loads, including the original CRC table word, distinct and aliased registers, W-register zero extension, zero-register reads/writes, and preservation of NZCV/SP/unrelated registers.
- `rejections` retains rejection of reserved ARM64 S-bit encodings and rejects unsupported integer/float widths before emitting any reversal IR.

No game assets or proprietary recovered source are included. These tests cover the new scalar lowering; native method recovery and Unity integration have separate acceptance evidence.
