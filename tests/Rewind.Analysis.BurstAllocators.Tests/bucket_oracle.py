#!/usr/bin/env python3
"""Execute actual bucket construction, expansion, atomic queues and payload operations.

Base allocator registration and backend reserve/commit are explicit caller-domain
models; this does not assert complete manager/object construction provenance.
"""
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
BUCKET, ROOT, STACK, POOL, STOP = 0x200000, 0x220000, 0x300000, 0x10000000, 0x1FFF0
TABLE, ROOT_TABLE, RESERVE, COMMIT, FLAG = 0x26100, 0x26300, 0x1F600, 0x1F610, 0x2D100
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_MAX)
for base, size in ((0x1000, 0x30000), (0x40000, 0x30000), (BUCKET, 0x30000), (STACK, 0x10000)):
    u.mem_map(base, size)
for body in bodies.values():
    u.mem_write(body["Address"], struct.pack("<" + "I" * len(body["Words"]), *body["Words"]))
for data in fixture["Data"]:
    u.mem_write(data["Address"], bytes.fromhex(data["Bytes"]))
checks = calls = reserves = commits = copies = thread_reads = 0
committed = []
live = {}
capacity = {}


def args(count):
    return [u.reg_read(getattr(ac, f"UC_ARM64_REG_X{i}")) for i in range(count)]


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(f"{why}; PC={u.reg_read(ac.UC_ARM64_REG_PC):#x}, args={args(4)}")


def word(at, value):
    u.mem_write(at, struct.pack("<Q", value))


def read_word(at):
    return int.from_bytes(u.mem_read(at, 8), "little")


def code_hook(machine, address, size, _):
    global reserves, commits, copies, thread_reads
    if address == 0x1F300:
        check(machine.reg_read(ac.UC_ARM64_REG_LR) == bodies["UnityBucketConstructor"]["Address"] + 44,
              "only the declared base-constructor boundary may use the unresolved entry")
        check(args(1) == [BUCKET], "base constructor receives the exact bucket object")
        machine.mem_write(BUCKET + 72, struct.pack("<H", 7))
    elif address == RESERVE:
        owner, count, tag = args(3)
        check(owner == ROOT and count == 1 << 28 and tag == 7 and reserves == 0,
              "native constructor reserves the rounded private region with its exact owner id")
        reserves += 1
        machine.reg_write(ac.UC_ARM64_REG_X0, POOL)
    elif address == COMMIT:
        owner, base, count = args(3)
        check(owner == ROOT and count == 65536 and base == POOL + commits * 65536 and commits < 2,
              "backend commit receives the next disjoint configured block")
        machine.mem_map(base, count)
        committed.append((base, base + count))
        commits += 1
        machine.reg_write(ac.UC_ARM64_REG_X0, base)
    elif address == fixture["ThreadSelf"]:
        thread_reads += 1
        machine.reg_write(ac.UC_ARM64_REG_X0, 0x1234)
    elif address == fixture["Memcpy"]:
        destination, source, count = args(3)
        check(source in capacity and count == capacity[source], "bucket migration copies the whole old capacity")
        check(any(start <= destination and destination + count <= end for start, end in committed), "copy destination is committed storage")
        check(destination + count <= source or source + count <= destination, "native replacement copy is disjoint")
        machine.mem_write(destination, bytes(machine.mem_read(source, count)))
        copies += 1
    else:
        return
    machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def write_hook(machine, access, address, size, value, _):
    if not any(start <= address and address + size <= end for start, end in (
        (BUCKET, BUCKET + 11000), (STACK, STACK + 0x10000), *committed)):
        raise AssertionError(f"native bucket write outside object/committed pool/stack: {address:#x}+{size}")


u.hook_add(UC_HOOK_CODE, code_hook)
u.hook_add(UC_HOOK_MEM_WRITE, write_hook)
word(ROOT, ROOT_TABLE)
word(ROOT_TABLE, RESERVE)
word(ROOT_TABLE + 16, COMMIT)
for i, operation in enumerate(("Allocate", "Reallocate", "Free", "TryFree", "Contains", "Size")):
    word(TABLE + 16 + i * 8, bodies["UnityBucket" + operation]["Address"])


def call(name, *values):
    global calls
    calls += 1
    for register in range(31):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{register}"), 0xA5A50000 + register)
    for register, value in enumerate(values):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{register}"), value)
    u.reg_write(ac.UC_ARM64_REG_SP, STACK + 0xFFF0)
    u.reg_write(ac.UC_ARM64_REG_LR, STOP)
    try:
        u.emu_start(bodies[name]["Address"], STOP, count=300000)
    except UcError as error:
        pc = u.reg_read(ac.UC_ARM64_REG_PC)
        opcode = f"{instructions[pc]:08x}" if pc in instructions else "<outside authenticated bodies>"
        raise RuntimeError(f"{name} args={values} PC={pc:#x} opcode={opcode}") from error
    check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, "native bucket call terminates within its budget")
    check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xFFF0, "bucket restores SP")
    for register in range(19, 30):
        check(u.reg_read(getattr(ac, f"UC_ARM64_REG_X{register}")) == 0xA5A50000 + register, f"bucket preserves x{register}")
    return u.reg_read(ac.UC_ARM64_REG_X0)


def intact():
    for pointer, payload in live.items():
        check(bytes(u.mem_read(pointer, len(payload))) == payload, "live bucket capacity remains intact")
    check(read_word(BUCKET + 10560) == sum(capacity.values()), "native allocation accounting matches owned capacities")


def remember(pointer, size, alignment, marker):
    check(pointer != 0 and pointer % alignment == 0, "actual bucket payload retains fixed alignment")
    block = call("UnityBucketSize", BUCKET, pointer)
    check(size <= block <= 128, "native bucket capacity contains the requested payload")
    check(call("UnityBucketContains", BUCKET, pointer) == 1, "native range predicate contains the allocation")
    check(any(start <= pointer and pointer + block <= end for start, end in committed), "whole capacity lies in committed storage")
    check(all(pointer + block <= p or p + len(data) <= pointer for p, data in live.items()), "live bucket capacities do not overlap")
    capacity[pointer] = block
    payload = bytes((marker + i * 17) & 255 for i in range(block))
    u.mem_write(pointer, payload)
    live[pointer] = payload
    intact()


def allocate(size, alignment, marker):
    pointer = call("UnityBucketAllocate", BUCKET, size, alignment)
    remember(pointer, size, alignment, marker)
    return pointer


def resize(pointer, size, alignment, marker):
    old = live[pointer]
    result = call("UnityBucketReallocate", BUCKET, pointer, size, alignment)
    check(result != 0, "available configured bucket class satisfies resize")
    check(bytes(u.mem_read(result, min(size, len(old)))) == old[:size], "bucket resize preserves the actual old prefix")
    if size <= len(old):
        check(result == pointer, "sufficient capacity retains the original pointer")
    else:
        check(result != pointer, "growing beyond capacity obtains a disjoint allocation")
    del live[pointer]
    del capacity[pointer]
    remember(result, size, alignment, marker)
    return result


def release(pointer):
    del live[pointer]
    del capacity[pointer]
    call("UnityBucketFree", BUCKET, pointer)
    intact()


call("UnityBucketConstructor", BUCKET, 0, 16, 8, 65536, 2, ROOT)
check(read_word(BUCKET) == TABLE and reserves == commits == 1, "real constructor installs its table and commits the initial backend block")
for feature in (0, 1):
    u.mem_write(FLAG, bytes([feature]))
    for alignment in (8, 16):
        for size in (1, 7, 16, 17, 31, 32, 63, 64, 127, 128):
            pointer = allocate(size, alignment, size)
            pointer = resize(pointer, max(1, size // 2), alignment, size + 1)
            pointer = resize(pointer, 128, alignment, size + 2)
            release(pointer)
for size, alignment in ((129, 16), (64, 32)):
    check(call("UnityBucketAllocate", BUCKET, size, alignment) == 0, "unsupported bucket request remains null")
    intact()
pointer = allocate(16, 16, 17)
before = live[pointer]
check(call("UnityBucketReallocate", BUCKET, pointer, 129, 16) == 0, "failed migration leaves a null result")
check(bytes(u.mem_read(pointer, len(before))) == before, "failed migration preserves the original owned capacity")
intact()
release(pointer)
rng = random.Random(602608)
for index in range(160):
    action = rng.randrange(3)
    if live and (action == 0 or len(live) >= 12):
        release(rng.choice(list(live)))
    elif live and action == 1:
        resize(rng.choice(list(live)), rng.choice((8, 24, 48, 80, 128)), 16, index)
    else:
        allocate(rng.choice((8, 24, 48, 80, 128)), 16, index)
for pointer in list(live):
    release(pointer)
check(copies > 0 and thread_reads > 0 and commits == 2, "native copy, synchronization and second backend commit paths executed")
print(f"BURST_BUCKET_CPU_PASS calls={calls} assertions={checks} commits={commits} copies={copies} thread_reads={thread_reads} randomized_operations=160")
