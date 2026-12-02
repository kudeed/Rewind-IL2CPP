#!/usr/bin/env python3
"""Execute JobTemp construction, arenas and payload operations with explicit backend models.

Manager base registration and region reserve/commit/discard/owner lookup are caller
boundaries. Warning-domain closure and concurrent interleavings are separate proofs.
"""
import json
import random
import struct
import sys
from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE, UC_HOOK_MEM_WRITE
from unicorn import arm64_const as ac

with open(sys.argv[1], encoding="utf-8") as stream:
    fixture = json.load(stream)
bodies = {b["Name"]: b for b in fixture["Bodies"]}
instructions = {b["Address"] + i * 4: word for b in bodies.values() for i, word in enumerate(b["Words"])}
JOB, ROOT, STACK, STOP = 0x200000, 0x220000, 0x300000, 0x1FFF0
TABLE, ROOT_TABLE = 0x26778, 0x26900
RESERVE, COMMIT, DISCARD, OWNER = 0x1F900, 0x1F910, 0x1F920, 0x1F930
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_MAX)
for base, size in ((0x1000, 0x30000), (0x40000, 0x30000), (JOB, 0x30000), (STACK, 0x10000)):
    u.mem_map(base, size)
for body in bodies.values():
    u.mem_write(body["Address"], struct.pack("<" + "I" * len(body["Words"]), *body["Words"]))
for data in fixture["Data"]:
    u.mem_write(data["Address"], bytes.fromhex(data["Bytes"]))
checks = calls = copies = commits = discards = allocation_failures = resize_failures = 0
next_region = 0x10000000
reservations = []
pages = set()
live = {}
events = []
retiring = set()


def reg(index):
    return u.reg_read(getattr(ac, f"UC_ARM64_REG_X{index}"))


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(f"{why}; PC={u.reg_read(ac.UC_ARM64_REG_PC):#x}, args={[reg(i) for i in range(4)]}, events={events[-12:]}")


def word(address, value):
    u.mem_write(address, struct.pack("<Q", value))


def committed(address, size):
    return all(page in pages for page in range(address & ~4095, (address + size + 4095) & ~4095, 4096))


def code(machine, address, size, _):
    global next_region, commits, discards, copies
    if address == bodies["UnityJobFree"]["Address"]:
        check(reg(0) == JOB, "native release uses the original allocator")
        if reg(1) in live:
            retiring.add(reg(1))
        return
    if address == bodies["UnityJobBaseConstructor"]["Address"]:
        check(reg(0) == JOB and reg(1) == 0x27000, "constructor forwards exact object and name to caller-bound base")
        machine.mem_write(JOB + 72, struct.pack("<H", 7))
        events.append("base")
    elif address == fixture["Memset"]:
        start, value, count = [reg(i) for i in range(3)]
        check(JOB <= start and start + count <= JOB + 4096 and value == 0, "constructor clears only its own arena state")
        machine.mem_write(start, bytes(count))
    elif address == fixture["ThreadSelf"]:
        machine.reg_write(ac.UC_ARM64_REG_X0, 0x1234)
    elif address == RESERVE:
        backend, count, tag = [reg(i) for i in range(3)]
        check(backend == ROOT and tag == 7 and 0 < count <= 1 << 28 and count % 4096 == 0,
              "native reservation binds backend, owner and page-aligned byte extent")
        result = next_region
        next_region += 1 << 28
        reservations.append((result, result + count))
        events.append(("reserve", result, count))
        machine.reg_write(ac.UC_ARM64_REG_X0, result)
    elif address == COMMIT:
        backend, start, count = [reg(i) for i in range(3)]
        check(backend == ROOT and count > 0 and start % 4096 == count % 4096 == 0 and
              any(a <= start and start + count <= b for a, b in reservations), "commit stays inside actual reserved backend extent")
        check(count <= 4 << 20, "bounded fixture commit budget")
        for page in range(start, start + count, 4096):
            if page not in pages:
                machine.mem_map(page, 4096)
                pages.add(page)
        commits += 1
        events.append(("commit", start, count))
        machine.reg_write(ac.UC_ARM64_REG_X0, start)
    elif address == DISCARD:
        backend, start, count = [reg(i) for i in range(3)]
        check(backend == ROOT and start % 4096 == count % 4096 == 0 and committed(start, count),
              "discard receives a committed native region")
        check(all(start + count <= pointer or pointer + len(payload) <= start for pointer, payload in live.items() if pointer not in retiring),
              "arena discards only regions without live payloads")
        for page in range(start, start + count, 4096):
            machine.mem_unmap(page, 4096)
            pages.remove(page)
        discards += 1
        events.append(("discard", start, count))
    elif address == OWNER:
        check(reg(0) == ROOT, "ownership query uses exact backend")
        machine.reg_write(ac.UC_ARM64_REG_X0, 7 if committed(reg(1), 1) else 0)
    elif address == fixture["Memcpy"]:
        destination, source, count = [reg(i) for i in range(3)]
        check(source in live and count <= len(live[source]) and committed(destination, count), "resize copies a bounded live prefix")
        check(destination + count <= source or source + count <= destination, "native resize replacement is disjoint")
        machine.mem_write(destination, bytes(machine.mem_read(source, count)))
        copies += 1
        events.append(("copy", source, destination, count))
    elif address in instructions:
        return
    else:
        raise AssertionError(f"Undeclared JobTemp transfer {address:#x}; events={events[-12:]}")
    machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def writes(machine, access, address, size, value, _):
    check(JOB <= address and address + size <= JOB + 4096 or STACK <= address and address + size <= STACK + 0x10000 or
          committed(address, size), "native writes stay in object, stack or committed region")


u.reg_write(ac.UC_ARM64_REG_TPIDR_EL0, 0x210000)
word(0x210028, 0x123456789ABCDEF0)
u.hook_add(UC_HOOK_CODE, code)
u.hook_add(UC_HOOK_MEM_WRITE, writes)
word(ROOT, ROOT_TABLE)
word(ROOT + 8, 4096)
for offset, target in ((0, RESERVE), (16, COMMIT), (24, DISCARD), (40, OWNER)):
    word(ROOT_TABLE + offset, target)
for i, operation in enumerate(("AllocateThunk", "Reallocate", "Free", "TryFree", "Contains", "Size", "HasOwnership")):
    word(TABLE + 16 + i * 8, bodies["UnityJob" + operation]["Address"])


def call(name, *values):
    global calls
    calls += 1
    retiring.clear()
    for i in range(31):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{i}"), 0xA5A50000 + i)
    for i, value in enumerate(values):
        u.reg_write(getattr(ac, f"UC_ARM64_REG_X{i}"), value)
    u.reg_write(ac.UC_ARM64_REG_SP, STACK + 0xFFF0)
    u.reg_write(ac.UC_ARM64_REG_LR, STOP)
    try:
        u.emu_start(bodies[name]["Address"], STOP, count=500000)
    except UcError as error:
        pc = u.reg_read(ac.UC_ARM64_REG_PC)
        raise RuntimeError(f"{name} args={values} PC={pc:#x} word={instructions.get(pc)} events={events[-12:]}") from error
    check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, "native call terminates within budget")
    check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xFFF0, "native call restores SP")
    for i in range(19, 30):
        check(reg(i) == 0xA5A50000 + i, f"native call preserves x{i}")
    return reg(0)


def intact():
    for pointer, payload in live.items():
        check(bytes(u.mem_read(pointer, len(payload))) == payload, "every live requested payload remains intact")


def remember(pointer, size, alignment, marker):
    check(pointer != 0 and pointer % alignment == 0 and committed(pointer, size), "allocation is aligned and fully committed")
    check(call("UnityJobSize", JOB, pointer) == size, "native header retains exact requested size")
    check(call("UnityJobContains", JOB, pointer) == 1, "native ownership uses backend tag")
    check(all(pointer + size <= other or other + len(payload) <= pointer for other, payload in live.items()), "live reservations are disjoint")
    live[pointer] = bytes([marker % 251 + 1]) * size
    u.mem_write(pointer, live[pointer])
    intact()


def release(pointer):
    payload = live.pop(pointer)
    check(bytes(u.mem_read(pointer, len(payload))) == payload, "payload intact immediately before free")
    call("UnityJobFree", JOB, pointer)
    intact()


call("UnityJobConstructor", JOB, 65536, 2, 4, 0, 0x27000, ROOT)
check(int.from_bytes(u.mem_read(JOB, 8), "little") == TABLE, "native constructor installs actual JobTemp table")
for feature in (0, 1):
    for name, body in bodies.items():
        if name.startswith(("UnityJobAtomic", "UnityLinearAtomic", "UnityAllocatorAtomic")):
            page_word, load = body["Words"][1:3]
            immediate = ((page_word >> 29) & 3) | (((page_word >> 5) & 0x7FFFF) << 2)
            if immediate & (1 << 20):
                immediate -= 1 << 21
            flag = ((body["Address"] + 4) & ~4095) + (immediate << 12) + ((load >> 10) & 4095)
            u.mem_write(flag, bytes([feature]))
    for alignment in (8, 16):
        for size in (1, 7, 64, 4096, 65536):
            pointer = call("UnityJobAllocateThunk", JOB, size, alignment)
            remember(pointer, size, alignment, size)
            check(call("UnityJobReallocate", JOB, pointer, size, alignment) == pointer, "sufficient aligned resize retains pointer")
            release(pointer)
    # Multiple live blocks force new region selection and growth while retaining old payloads.
    for i in range(20):
        remember(call("UnityJobAllocateThunk", JOB, 5000, 16), 5000, 16, i)
    for pointer in list(live):
        release(pointer)
randomizer = random.Random(602609)
for step in range(160):
    if not live or len(live) < 12 and randomizer.random() < 0.55:
        size, alignment = randomizer.randrange(1, 8193), randomizer.choice((8, 16))
        pointer = call("UnityJobAllocateThunk", JOB, size, alignment)
        if pointer == 0:
            allocation_failures += 1
            intact()
        else:
            remember(pointer, size, alignment, step)
    elif randomizer.random() < 0.5:
        release(randomizer.choice(list(live)))
    else:
        pointer = randomizer.choice(list(live))
        old = live[pointer]
        size, alignment = randomizer.randrange(1, 8193), randomizer.choice((8, 16))
        result = call("UnityJobReallocate", JOB, pointer, size, alignment)
        if result == 0:
            resize_failures += 1
            intact()
            check(call("UnityJobSize", JOB, pointer) == len(old), "failed resize retains original header and payload")
            continue
        check(bytes(u.mem_read(result, min(len(old), size))) == old[:size], "resize preserves exact common prefix")
        del live[pointer]
        # Native in-place shrinking retains the original header-derived capacity.
        capacity = call("UnityJobSize", JOB, result)
        remember(result, capacity, alignment, step)
for pointer in list(live):
    release(pointer)
check(commits > 2 and copies > 0 and discards > 0, "fixture exercised region growth, replacement copies and empty-region discard")
check(allocation_failures + resize_failures > 0, "fixed arena exhaustion exercised explicit null-return preservation")
print(f"BURST_JOB_TEMP_CPU_PASS calls={calls} checks={checks} commits={commits} discards={discards} copies={copies} allocation-failures={allocation_failures} resize-failures={resize_failures} seeded=160")
