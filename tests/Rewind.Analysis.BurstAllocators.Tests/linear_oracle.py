#!/usr/bin/env python3
"""Execute authenticated ARM64 linear allocation bodies against owned payloads."""
import json
import random
import struct
import sys
from unicorn import Uc, UcError, UC_ERR_EXCEPTION, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE, UC_HOOK_MEM_WRITE
from unicorn import arm64_const as ac

with open(sys.argv[1], encoding="utf-8") as stream:
    fixture = json.load(stream)
bodies = {body["Name"]: body for body in fixture["Bodies"]}
instructions = {body["Address"] + i * 4: word for body in bodies.values() for i, word in enumerate(body["Words"])}
CONTROL, TABLE, POOL, POOL_SIZE, STACK, STOP = 0x200000, 0x200200, 0x210000, 0x40000, 0x300000, 0x1FFF0
# Unicorn 2.1.4 defaults to Cortex-A72, which has no ARMv8.1 LSE atomics.
# Select the documented model supporting LSE before memory/register initialization.
# https://github.com/unicorn-engine/unicorn/blob/2.1.4/qemu/target/arm/cpu64.c
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_MAX)
u.mem_map(0x40000, 0x30000)
u.mem_map(0x1000, 0x20000)
u.mem_map(0x28000, 0x8000)
u.mem_map(CONTROL, 0x10000)
u.mem_map(POOL, POOL_SIZE)
u.mem_map(STACK, 0x10000)
for body in bodies.values():
    u.mem_write(body["Address"], struct.pack("<" + "I" * len(body["Words"]), *body["Words"]))
checks = calls = copies = 0
live = {}


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(why)


def word(address, value):
    u.mem_write(address, struct.pack("<Q", value))


def code_hook(machine, address, size, _):
    global copies
    if address == fixture["StackFail"]:
        raise AssertionError("valid native free corrupted the stack guard")
    if address == fixture["Memcpy"]:
        copies += 1
        destination, source, count = (machine.reg_read(getattr(ac, f"UC_ARM64_REG_X{i}")) for i in range(3))
        check(source in live and count <= len(live[source]), "native resize copies only the known old payload prefix")
        check(POOL <= destination and destination + count <= POOL + POOL_SIZE, "copy destination stays in the owned region")
        check(destination + count <= source or source + count <= destination, "memcpy ranges do not overlap")
        machine.mem_write(destination, bytes(machine.mem_read(source, count)))
        machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def write_hook(machine, access, address, size, value, _):
    allowed = any(start <= address and address + size <= end for start, end in (
        (CONTROL, CONTROL + 192), (POOL, POOL + POOL_SIZE), (STACK, STACK + 0x10000)))
    if not allowed:
        raise AssertionError(f"native write escapes linear allocator domains: {address:#x}+{size}, PC={machine.reg_read(ac.UC_ARM64_REG_PC):#x}")


u.hook_add(UC_HOOK_CODE, code_hook)
u.hook_add(UC_HOOK_MEM_WRITE, write_hook)
u.reg_write(ac.UC_ARM64_REG_TPIDR_EL0, CONTROL + 0x1000)
for offset, name in ((16, "Allocate"), (24, "Reallocate"), (32, "Free"), (40, "TryFree"), (56, "Size")):
    word(TABLE + offset, bodies["UnityLinear" + name]["Address"])
word(CONTROL, TABLE)
word(CONTROL + 88, POOL)
word(CONTROL + 96, POOL_SIZE)
word(CONTROL + 104, POOL_SIZE)


def call(name, *args):
    global calls
    calls += 1
    for register in range(31):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{register}"), 0xA5A50000 + register)
    for register, value in enumerate(args):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{register}"), value & ((1 << 64) - 1))
    u.reg_write(ac.UC_ARM64_REG_SP, STACK + 0xFFF0)
    u.reg_write(ac.UC_ARM64_REG_LR, STOP)
    try:
        u.emu_start(bodies["UnityLinear" + name]["Address"], STOP, count=200000)
    except UcError as error:
        pc = u.reg_read(ac.UC_ARM64_REG_PC)
        opcode = f"{instructions[pc]:08x}" if pc in instructions else "<outside authenticated bodies>"
        raise RuntimeError(f"UnityLinear{name} args={args} failed at PC={pc:#x}, "
                           f"instruction={opcode}, cpu={u.ctl_get_cpu_model()}") from error
    check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, f"{name} returns within its instruction budget")
    check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xFFF0, f"{name} restores SP")
    for register in range(19, 30):
        check(u.reg_read(getattr(ac, f"UC_ARM64_REG_X{register}")) == 0xA5A50000 + register, f"{name} preserves x{register}")
    return u.reg_read(ac.UC_ARM64_REG_X0)


def intact():
    for pointer, payload in live.items():
        check(bytes(u.mem_read(pointer, len(payload))) == payload, f"live payload changed at {pointer:#x}")


def remember(pointer, size, alignment, marker):
    check(pointer % alignment == 0, "requested payload alignment")
    check(POOL <= pointer and pointer + size <= POOL + POOL_SIZE, "payload within the owned region")
    check(all(pointer + size <= p or p + len(data) <= pointer for p, data in live.items()), "live payloads do not overlap")
    check(call("Size", CONTROL, pointer) == size, "native size header retains exact request")
    payload = bytes((marker + i * 17) & 255 for i in range(size))
    u.mem_write(pointer, payload)
    live[pointer] = payload


def allocate(size, alignment, marker):
    pointer = call("Allocate", CONTROL, size, alignment)
    intact()
    if pointer:
        remember(pointer, size, alignment, marker)
    return pointer


def resize(pointer, size, alignment, marker):
    old = live[pointer]
    result = call("Reallocate", CONTROL, pointer, size, alignment)
    if result:
        del live[pointer]
        check(bytes(u.mem_read(result, min(size, len(old)))) == old[:size], "resize preserves exact old payload prefix")
        intact()
        remember(result, size, alignment, marker)
    else:
        intact()
    return result


def release(pointer):
    call("Free", CONTROL, pointer)
    del live[pointer]
    intact()


for alignment in (1, 8, 16, 32, 256, 65536):
    for size in (1, 7, 16, 31, 64, 1024, 32769, 65536):
        pointer = allocate(size, alignment, size)
        check(pointer != 0, "empty committed region satisfies bounded allocation")
        smaller = resize(pointer, max(1, size // 2), alignment, size + 1)
        check(smaller != 0, "owned shrink succeeds")
        grown = resize(smaller, size + 16 if size < 65536 else size, alignment, size + 2)
        check(grown != 0, "owned tail resize succeeds")
        release(grown)
# A later allocation forces an earlier block's growth to allocate/copy/free.
first, second = allocate(64, 16, 1), allocate(64, 16, 2)
check(first != 0 and second != 0, "two ordered live allocations")
old_copies = copies
moved = resize(first, 4096, 16, 3)
check(moved != 0 and moved != first and copies > old_copies, "blocked growth executes the original memcpy path")
release(second)
release(moved)
rng = random.Random(602604)
for index in range(320):
    action = rng.randrange(3)
    if live and action == 0:
        release(rng.choice(list(live)))
    elif live and action == 1:
        resize(rng.choice(list(live)), rng.choice((8, 24, 128, 1024, 4096)), 16, index)
    else:
        allocate(rng.choice((8, 24, 128, 1024, 4096)), 16, index)
intact()
for pointer in list(live):
    release(pointer)
# Requests beyond the owned reserved extent must return null without touching live data.
first = allocate(64, 16, 7)
check(first != 0, "fresh allocation after out-of-order releases")
check(call("Allocate", CONTROL, POOL_SIZE * 2, 16) == 0, "allocation beyond reserved capacity fails explicitly")
check(resize(first, POOL_SIZE * 2, 16, 8) == 0, "failed resize preserves original payload and ownership")
release(first)
check(call("TryFree", CONTROL, 0) == 1, "null free preserves native success contract")
# Independently execute both atomic implementations and the uncontended scoped lock.
# The fixture relocates each feature-page ADRP to 0x28000; retain its native LDRB offset.
flags = {0x28000 + ((body["Words"][2] >> 10) & 4095)
         for name, body in bodies.items() if name.startswith("UnityLinearAtomic")}
for enabled in (0, 1):
    for flag in flags:
        u.mem_write(flag, bytes([enabled]))
    for name, width in (("AtomicCas64", 8), ("AtomicWaitCas32", 4), ("AtomicSignalCas32", 4)):
        word(CONTROL + 32, 31)
        check(call(name, 31, 73, CONTROL + 32) == 31, "CAS returns the original matching value")
        check(int.from_bytes(u.mem_read(CONTROL + 32, width), "little") == 73, "matching CAS publishes desired value")
        check(call(name, 31, 99, CONTROL + 32) == 73, "failed CAS returns the observed value")
        check(int.from_bytes(u.mem_read(CONTROL + 32, width), "little") == 73, "failed CAS preserves the cell")
    for name, width in (("AtomicAdd64", 8), ("AtomicWait32", 4), ("AtomicSignal32", 4), ("AtomicRelease32", 4)):
        word(CONTROL + 32, 31)
        check(call(name, 7, CONTROL + 32) == 31, "atomic add returns original value")
        check(int.from_bytes(u.mem_read(CONTROL + 32, width), "little") == 38, "atomic add retains exact increment")
    word(CONTROL, 0)
    call("Lock", CONTROL + 176, CONTROL)
    check(int.from_bytes(u.mem_read(CONTROL, 8), "little") == 1, "uncontended lock acquires one holder")
    call("Unlock", CONTROL + 176)
    check(int.from_bytes(u.mem_read(CONTROL, 8), "little") == 0, "scoped unlock releases the same lock cell")
# Verify the original failure independently: A72 must reject the actual LSE CAS,
# while the MAX-model tests above must execute both native implementation paths.
unsupported = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_A72)
unsupported.mem_map(0x1000, 0x20000)
unsupported.mem_map(0x28000, 0x8000)
unsupported.mem_map(CONTROL, 0x1000)
cas = bodies["UnityLinearAtomicCas64"]
unsupported.mem_write(cas["Address"], struct.pack("<" + "I" * len(cas["Words"]), *cas["Words"]))
for flag in flags:
    unsupported.mem_write(flag, b"\x01")
unsupported.reg_write(ac.UC_ARM64_REG_X0, 0)
unsupported.reg_write(ac.UC_ARM64_REG_X1, 1)
unsupported.reg_write(ac.UC_ARM64_REG_X2, CONTROL)
unsupported.reg_write(ac.UC_ARM64_REG_LR, STOP)
try:
    unsupported.emu_start(cas["Address"], STOP, count=100)
except UcError as error:
    check(error.errno == UC_ERR_EXCEPTION and unsupported.reg_read(ac.UC_ARM64_REG_PC) == cas["Address"] + 16,
          "A72 rejects the exact LSE CAS instruction, not another fixture operation")
else:
    raise AssertionError("A72 unexpectedly accepted LSE CAS")
print(f"BURST_LINEAR_CPU_PASS calls={calls} assertions={checks} copies={copies} randomized_operations=320")
