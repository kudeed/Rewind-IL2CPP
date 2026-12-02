#!/usr/bin/env python3
"""Execute complete dynamic heap bodies over a real TLSF pool and native region metadata."""
import json
import random
import struct
import sys
from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE, UC_HOOK_MEM_WRITE
from unicorn import arm64_const as ac

with open(sys.argv[1], encoding="utf-8") as stream:
    fixture = json.load(stream)
bodies = {body["Name"]: body for body in fixture["Bodies"]}
instructions = {body["Address"] + i * 4: word for body in bodies.values() for i, word in enumerate(body["Words"])}
HEAP, CONTROL, ROOT, TCB, RADIX, STACK = 0x200000, 0x210000, 0x220000, 0x230000, 0x232000, 0x300000
POOL, POOL_SIZE, HEADER, STOP, COUNTER = 0x10000000, 131072, 4192, 0x1FFF0, 0x2F000
ROOT_TABLE, HEAP_TABLE = 0x24000, 0x24100
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_MAX)
u.mem_map(0x1000, 0x30000)
u.mem_map(0x40000, 0x30000)
u.mem_map(HEAP, 0x40000)
u.mem_map(STACK, 0x10000)
u.mem_map(POOL, POOL_SIZE)
for body in bodies.values():
    u.mem_write(body["Address"], struct.pack("<"+"I"*len(body["Words"]), *body["Words"]))
for data in fixture["Data"]:
    u.mem_write(data["Address"], bytes.fromhex(data["Bytes"]))
checks = calls = mallocs = thread_reads = copies = commit_failures = 0
reject_commit = False
resizing = None
physical = {}
live = {}


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(why)


def word(address, value):
    u.mem_write(address, struct.pack("<Q", value))


def read_word(address):
    return int.from_bytes(u.mem_read(address, 8), "little")


def code_hook(machine, address, size, _):
    global mallocs, thread_reads, copies, commit_failures
    if address == fixture["Malloc"]:
        check(mallocs == 0 and machine.reg_read(ac.UC_ARM64_REG_X0) == 6536, "constructor obtains exactly one fresh TLSF control allocation")
        mallocs += 1
        machine.reg_write(ac.UC_ARM64_REG_X0, CONTROL)
    elif address == fixture["ThreadSelf"]:
        thread_reads += 1
        machine.reg_write(ac.UC_ARM64_REG_X0, 0x1234)
    elif address == fixture["Memcpy"]:
        destination, source, count = (machine.reg_read(getattr(ac, f"UC_ARM64_REG_X{i}")) for i in range(3))
        check(resizing is not None and source == resizing[0] and count == min(physical[source], resizing[1]),
              "native replacement copies the exact bounded physical prefix")
        check(POOL + HEADER <= destination and destination + count <= POOL + POOL_SIZE - 32,
              "replacement copy stays inside the owned pool")
        check(destination + count <= source or source + count <= destination, "replacement memcpy does not overlap")
        copies += 1
        machine.mem_write(destination, bytes(machine.mem_read(source, count)))
    elif address == bodies["UnityLinearCommit"]["Address"]:
        check(reject_commit, "unexpected pool commit outside the precommitted pool scenario")
        check(machine.reg_read(ac.UC_ARM64_REG_X0) == ROOT and machine.reg_read(ac.UC_ARM64_REG_X1) == POOL + POOL_SIZE and
              machine.reg_read(ac.UC_ARM64_REG_X2) == POOL_SIZE,
              "failed backend commit receives the next free pool and exact pool size")
        commit_failures += 1
        machine.reg_write(ac.UC_ARM64_REG_X0, 0)
    elif address == fixture["StackFail"]:
        raise AssertionError("native heap corrupted the stack guard")
    elif address == 0x1F300:
        raise AssertionError(f"unbound native call reached: LR={machine.reg_read(ac.UC_ARM64_REG_LR):#x}")
    else:
        return
    machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def write_hook(machine, access, address, size, value, _):
    allowed = any(start <= address and address + size <= end for start, end in (
        (HEAP, HEAP + 352), (CONTROL, CONTROL + 6536), (POOL, POOL + POOL_SIZE),
        (COUNTER, COUNTER + 8), (STACK, STACK + 0x10000)))
    if not allowed:
        raise AssertionError(f"native heap write outside owned domains: {address:#x}+{size}, PC={machine.reg_read(ac.UC_ARM64_REG_PC):#x}")


u.hook_add(UC_HOOK_CODE, code_hook)
u.hook_add(UC_HOOK_MEM_WRITE, write_hook)
u.reg_write(ac.UC_ARM64_REG_TPIDR_EL0, TCB)
word(fixture["HeapManager"], HEAP)
word(HEAP, HEAP_TABLE)
word(HEAP + 72, 7)
word(HEAP + 88, HEAP + 88)
word(HEAP + 96, HEAP + 88)
u.mem_write(HEAP + 200, b"\x01")
u.mem_write(HEAP + 204, struct.pack("<I", 2048))
word(HEAP + 224, POOL_SIZE)
word(HEAP + 232, 1 << 28)
word(HEAP + 240, ROOT)
word(ROOT, ROOT_TABLE)
word(ROOT + 96, RADIX)
u.mem_write(RADIX + 4, struct.pack("<I", 7))
for offset, name in ((0, "UnityTrackerReserve"), (16, "UnityLinearCommit"), (32, "UnityTrackerLookup"), (40, "UnityTrackerOwner")):
    word(ROOT_TABLE + offset, bodies[name]["Address"])
for offset, name in ((16, "Allocate"), (24, "Reallocate"), (32, "Free"), (48, "Contains"), (56, "Size")):
    word(HEAP_TABLE + offset, bodies["UnityHeap" + name]["Address"])


def call(name, *args):
    global calls
    calls += 1
    for register in range(31):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{register}"), 0xA5A50000 + register)
    for register, value in enumerate(args):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{register}"), value)
    u.reg_write(ac.UC_ARM64_REG_SP, STACK + 0xFFF0)
    u.reg_write(ac.UC_ARM64_REG_LR, STOP)
    try:
        u.emu_start(bodies[name]["Address"], STOP, count=300000)
    except UcError as error:
        pc = u.reg_read(ac.UC_ARM64_REG_PC)
        opcode = f"{instructions[pc]:08x}" if pc in instructions else "<outside authenticated bodies>"
        raise RuntimeError(f"{name} args={args} PC={pc:#x} opcode={opcode}") from error
    check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, f"{name} returns within its instruction budget")
    check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xFFF0, f"{name} restores SP")
    for register in range(19, 30):
        check(u.reg_read(getattr(ac, f"UC_ARM64_REG_X{register}")) == 0xA5A50000 + register, f"{name} preserves x{register}")
    return u.reg_read(ac.UC_ARM64_REG_X0)


def intact():
    for pointer, payload in live.items():
        check(bytes(u.mem_read(pointer, len(payload))) == payload, f"live payload changed at {pointer:#x}")
    check(read_word(POOL + POOL_SIZE - 16) == len(live), "native pool allocation counter matches live ownership")
    check(read_word(HEAP + 184) == 0 and read_word(HEAP + 120) == 0, "native recursive mutex is released after each operation")


def remember(pointer, size, alignment, marker):
    check(pointer % alignment == 0, "actual fixed buffer alignment retained")
    check(POOL + HEADER <= pointer and pointer + size <= POOL + POOL_SIZE - 32, "payload stays outside region headers and pool tail metadata")
    check(all(pointer + size <= p or p + len(data) <= pointer for p, data in live.items()), "owned payloads do not overlap")
    check(call("UnityHeapContains", HEAP, pointer) == 1, "native tracker retains the exact heap owner")
    physical[pointer] = call("UnityHeapSize", HEAP, pointer)
    check(physical[pointer] >= size, "native reported block size contains the payload")
    payload = bytes((marker + i * 17) & 255 for i in range(size))
    u.mem_write(pointer, payload)
    live[pointer] = payload
    intact()


def allocate(size, alignment, marker):
    pointer = call("UnityHeapAllocate", HEAP, size, alignment)
    check(pointer != 0, "precommitted pool satisfies bounded native allocation")
    remember(pointer, size, alignment, marker)
    return pointer


def resize(pointer, size, alignment, marker):
    global resizing
    resizing = (pointer, size)
    old = live[pointer]
    result = call("UnityHeapReallocate", HEAP, pointer, size, alignment)
    resizing = None
    if result:
        check(bytes(u.mem_read(result, min(size, len(old)))) == old[:size], "native resize preserves the old logical prefix")
        del live[pointer]
        del physical[pointer]
        remember(result, size, alignment, marker)
    else:
        intact()
    return result


def release(pointer):
    call("UnityHeapFree", HEAP, pointer)
    del live[pointer]
    del physical[pointer]
    intact()


call("UnityHeapInitialize", HEAP)
check(read_word(HEAP + 104) == CONTROL and mallocs == 1 and read_word(COUNTER) == 6536,
      "native construction initializes and accounts for the actual control object")
call("UnityHeapInitializeRegion", HEAP, POOL, 0, 1 << 28)
check(call("UnityTlsfAddPool", CONTROL, POOL + HEADER, POOL_SIZE - HEADER - 32) == POOL + HEADER,
      "native TLSF pool excludes the actual region header and tail records")
for alignment in (8, 16):
    for size in (1, 7, 8, 15, 16, 24, 31, 64, 127, 1024, 32769):
        pointer = allocate(size, alignment, size)
        check(resize(pointer, max(1, size // 2), alignment, size + 1) == pointer, "native shrink succeeds")
        check(resize(pointer, size, alignment, size + 2) == pointer, "native tail growth succeeds")
        release(pointer)
first, second = allocate(64, 16, 1), allocate(64, 16, 2)
before_copies = copies
moved = resize(first, 32769, 16, 3)
check(moved != 0 and moved != first and copies == before_copies + 1,
      "blocked in-place growth executes native allocate-copy-free and returns the replacement")
release(moved)
release(second)
# Explicitly inject a failed backend commit after exhausting usable TLSF space.
# The initialized region still has free pool indices, so AcquirePool commits its
# next pool before it would reserve any new region.
# The caller's real AcquirePool and allocate/resize failure paths must preserve the old block.
first, second = allocate(64, 16, 4), allocate(64, 16, 5)
fillers = [allocate(32769, 16, i) for i in range(3)]
region_before = bytes(u.mem_read(POOL, HEADER))
reject_commit = True
check(resize(first, 32769, 16, 6) == 0 and commit_failures == 1,
      "failed native replacement preserves the original live payload and reports null")
reject_commit = False
check(bytes(u.mem_read(POOL, HEADER)) == region_before, "failed pool commit restores the original region free-index metadata")
release(first)
release(second)
for pointer in fillers:
    release(pointer)
rng = random.Random(602606)
for index in range(160):
    action = rng.randrange(3)
    if live and (action == 0 or len(live) >= 12):
        release(rng.choice(list(live)))
    elif live and action == 1:
        resize(rng.choice(list(live)), rng.choice((8, 24, 128, 1024, 4096)), 16, index)
    else:
        allocate(rng.choice((8, 24, 128, 1024, 4096)), 16, index)
for pointer in list(live):
    release(pointer)
check(read_word(HEAP + 304) == 0, "all native allocated-byte accounting is balanced")
check(call("UnityHeapContains", HEAP, POOL + (1 << 28)) == 0, "unregistered region does not belong to this heap")
check(thread_reads > 0, "thread-safe mode executes the actual owner/lock paths")
print(f"BURST_HEAP_CPU_PASS calls={calls} assertions={checks} thread_reads={thread_reads} copies={copies} commit_failures={commit_failures} randomized_operations=160")
