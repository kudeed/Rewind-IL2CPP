#!/usr/bin/env python3
"""Execute authenticated ARM64 TLSF bodies with an independent memory/payload oracle."""
import json
import random
import struct
import sys
from unicorn import Uc, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE, UC_HOOK_MEM_WRITE
from unicorn import arm64_const as ac

with open(sys.argv[1], encoding="utf-8") as stream:
    fixture = json.load(stream)
bodies = {body["Name"]: body for body in fixture["Bodies"]}
CONTROL, POOL, POOL_SIZE, STACK, STOP = 0x200000, 0x210000, 0x10000, 0x300000, 0x1FFF0
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
u.mem_map(0x40000, 0x30000)
u.mem_map(0x1000, 0x20000)
u.mem_map(CONTROL, 0x20000)
u.mem_map(STACK, 0x10000)
for body in bodies.values():
    u.mem_write(body["Address"], struct.pack("<" + "I" * len(body["Words"]), *body["Words"]))
checks = calls = diagnostic_calls = 0
live = {}


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(why)


def code_hook(machine, address, size, _):
    global diagnostic_calls
    if address == fixture["Printf"]:
        diagnostic_calls += 1
        machine.reg_write(ac.UC_ARM64_REG_X0, 0)
        machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def write_hook(machine, access, address, size, value, _):
    allowed = any(start <= address and address + size <= end for start, end in (
        (CONTROL, CONTROL + 6536), (POOL - 8, POOL + POOL_SIZE), (STACK, STACK + 0x10000)))
    if not allowed:
        raise AssertionError(f"native write escapes allocator domains: {address:#x}+{size}, PC={machine.reg_read(ac.UC_ARM64_REG_PC):#x}")


u.hook_add(UC_HOOK_CODE, code_hook)
u.hook_add(UC_HOOK_MEM_WRITE, write_hook)


def call(name, *args):
    global calls
    calls += 1
    for register in range(31):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{register}"), 0xA5A50000 + register)
    for register, value in enumerate(args):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{register}"), value & ((1 << 64) - 1))
    u.reg_write(ac.UC_ARM64_REG_SP, STACK + 0xFFF0)
    u.reg_write(ac.UC_ARM64_REG_LR, STOP)
    u.emu_start(bodies[name]["Address"], STOP, count=200000)
    check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, f"{name} must return within its instruction budget")
    check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xFFF0, f"{name} must restore SP")
    for register in range(19, 30):
        check(u.reg_read(getattr(ac, f"UC_ARM64_REG_X{register}")) == 0xA5A50000 + register,
              f"{name} must preserve x{register}")
    return u.reg_read(ac.UC_ARM64_REG_X0)


def intact():
    for pointer, payload in live.items():
        check(bytes(u.mem_read(pointer, len(payload))) == payload, f"live payload changed at {pointer:#x}")


def allocate(size, alignment, marker):
    pointer = call("UnityTlsfAlignedAllocate", CONTROL, alignment, size)
    if pointer == 0:
        intact()
        return 0
    check(pointer % alignment == 0, "allocation alignment")
    check(POOL <= pointer and pointer + size <= POOL + POOL_SIZE, "allocation within owned pool")
    check(all(pointer + size <= p or p + len(data) <= pointer for p, data in live.items()), "live allocations do not overlap")
    check(call("UnityTlsfBlockSize", pointer) >= size, "reported block size contains payload")
    intact()
    payload = bytes((marker + i * 17) & 255 for i in range(size))
    u.mem_write(pointer, payload)
    live[pointer] = payload
    return pointer


def release(pointer):
    del live[pointer]
    call("UnityTlsfFree", CONTROL, pointer)
    intact()


check(call("UnityTlsfControlSize") == 6536, "exact control size")
check(call("UnityTlsfControlAlignment") == 8, "exact control alignment")
check(call("UnityTlsfCreate", CONTROL) == CONTROL, "control creation returns the original aligned buffer")
check(call("UnityTlsfAddPool", CONTROL, POOL, POOL_SIZE) == POOL, "pool registration retains its base")
for alignment in (8, 16):
    for size in (1, 7, 8, 15, 16, 23, 24, 25, 31, 32, 63, 64, 127, 128, 1023, 1024, 32769):
        pointer = allocate(size, alignment, size)
        check(pointer != 0, "fresh pool satisfies bounded allocation")
        old = live[pointer]
        smaller = max(1, size // 2)
        result = call("UnityTlsfAlignedReallocate", CONTROL, pointer, alignment, smaller)
        check(result == pointer, "shrinking preserves the original pointer")
        live[pointer] = old[:smaller]
        intact()
        # The neighboring remainder is free, so growth can consume it in place.
        result = call("UnityTlsfAlignedReallocate", CONTROL, pointer, alignment, size + 16)
        check(result == pointer, "growth into adjacent free space preserves the original pointer")
        intact()
        release(pointer)

rng = random.Random(602603)
for index in range(320):
    if live and rng.randrange(3) == 0:
        release(rng.choice(list(live)))
    else:
        allocate(rng.choice((8, 24, 48, 128, 1024, 4096)), rng.choice((8, 16)), index)
intact()
for pointer in list(live):
    release(pointer)
# A blocked next block must not cause implicit allocate/copy/free or change either payload.
first = allocate(64, 16, 1)
second = allocate(64, 16, 2)
check(first != 0 and second != 0, "two adjacent live allocations")
check(call("UnityTlsfAlignedReallocate", CONTROL, first, 16, POOL_SIZE * 2) == 0, "oversized growth reports failure")
intact()
release(first)
release(second)
check(allocate(POOL_SIZE * 2, 16, 3) == 0, "pool exhaustion does not invent another allocation")
# Native AddPool reserves two boundary words. Complete coalescing must recover
# that exact physical block, independently of which search bucket accepts a request.
check(call("UnityTlsfBlockSize", POOL + 8) == POOL_SIZE - 16,
      "coalescing restores the complete original free block")
# FindFree rounds its search upward to one of 32 subdivisions per magnitude.
# A request just below 64 KiB searches the 64-KiB bucket, while the actual free
# block is 16 bytes smaller. This failure is part of the native allocator contract.
check(allocate(POOL_SIZE - 128, 16, 4) == 0,
      "near-capacity request retains native free-bucket rounding refusal")
large = allocate(POOL_SIZE - 2048, 16, 4)
check(large != 0, "coalesced capacity is available within the native search-bucket bound")
release(large)
call("UnityTlsfFree", CONTROL, 0)
check(call("UnityTlsfBlockSize", 0) == 0, "null block size")
call("UnityTlsfRemovePool", CONTROL, POOL)
check(allocate(24, 8, 0) == 0, "removed pool is no longer allocatable")
check(diagnostic_calls == 0, "valid domains do not take printf error paths")
check(call("UnityTlsfCreate", CONTROL + 1) == 0, "misaligned control is explicitly refused")
check(diagnostic_calls == 1, "invalid control retains its original diagnostic call")
print(f"BURST_TLSF_CPU_PASS calls={calls} assertions={checks} randomized_operations=320")
