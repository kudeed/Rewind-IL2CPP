#!/usr/bin/env python3
"""Execute native debug allocation, header relocation, radix ownership and scoped locking."""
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
HEAP, TCB, STACK, TABLE, STOP, COUNTER, FLAG = 0x200000, 0x210000, 0x300000, 0x24000, 0x1FFF0, 0x2F100, 0x2D000
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_MAX)
u.mem_map(0x1000, 0x30000)
u.mem_map(0x40000, 0x30000)
u.mem_map(HEAP, 0x20000)
u.mem_map(STACK, 0x10000)
for body in bodies.values():
    u.mem_write(body["Address"], struct.pack("<"+"I"*len(body["Words"]), *body["Words"]))
for data in fixture["Data"]:
    u.mem_write(data["Address"], bytes.fromhex(data["Bytes"]))
checks = calls = allocations = moves = threads = failures = 0
next_raw = 0x10000000
raw = {}
live = {}
fail_malloc = False
fail_realloc = False


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(why)


def word(address, value):
    u.mem_write(address, struct.pack("<Q", value))


def read_word(address):
    return int.from_bytes(u.mem_read(address, 8), "little")


def storage(address, size):
    return any(base <= address and address + size <= base + length for base, length in raw.items())


def malloc(size):
    global next_raw, allocations
    check(0 < size <= 131072, "native raw allocation size remains bounded")
    # Different malloc placements exercise both padding values with the accepted
    # eight-byte base alignment. Every live allocation has its own mapped pages.
    span = (size + 8 + 4095) & ~4095
    u.mem_map(next_raw, span)
    result = next_raw + (8 if allocations % 2 else 0)
    next_raw += span + 4096
    allocations += 1
    raw[result] = size
    u.mem_write(result, b"\xA5" * size)
    return result


def code_hook(machine, address, size, _):
    global moves, threads, failures
    args = lambda n: [machine.reg_read(getattr(ac, f"UC_ARM64_REG_X{i}")) for i in range(n)]
    if address == fixture["Malloc"]:
        if fail_malloc:
            failures += 1
            machine.reg_write(ac.UC_ARM64_REG_X0, 0)
        else:
            machine.reg_write(ac.UC_ARM64_REG_X0, malloc(args(1)[0]))
    elif address == fixture["Realloc"]:
        old, count = args(2)
        check(old in raw, "libc realloc receives an owned raw allocation")
        if fail_realloc:
            failures += 1
            machine.reg_write(ac.UC_ARM64_REG_X0, 0)
        else:
            result = malloc(count)
            machine.mem_write(result, bytes(machine.mem_read(old, min(raw[old], count))))
            del raw[old]
            machine.reg_write(ac.UC_ARM64_REG_X0, result)
    elif address == fixture["Free"]:
        pointer = args(1)[0]
        check(pointer in raw, "libc free receives exactly one owned raw base")
        del raw[pointer]
    elif address == fixture["Memset"]:
        destination, value, count = args(3)
        check(storage(destination, count), "native memset stays inside owned raw storage")
        machine.mem_write(destination, bytes([value & 255]) * count)
    elif address in (fixture["Memcpy"], fixture["Memmove"]):
        destination, source, count = args(3)
        check(storage(destination, count) and storage(source, count), "native copy stays inside owned raw storage")
        if address == fixture["Memcpy"]:
            check(destination + count <= source or source + count <= destination, "radix memcpy does not overlap")
        else:
            moves += 1
        machine.mem_write(destination, bytes(machine.mem_read(source, count)))
    elif address == fixture["ThreadSelf"]:
        threads += 1
        machine.reg_write(ac.UC_ARM64_REG_X0, 0x1234)
    elif address in (fixture["StackFail"], 0x1F300):
        raise AssertionError(f"unexpected native diagnostic at {address:#x}, LR={machine.reg_read(ac.UC_ARM64_REG_LR):#x}")
    else:
        return
    machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def write_hook(machine, access, address, size, value, _):
    if not storage(address, size) and not any(start <= address and address + size <= end for start, end in (
        (HEAP, HEAP + 272), (COUNTER, COUNTER + 8), (STACK, STACK + 0x10000))):
        raise AssertionError(f"write outside owned debug domains: {address:#x}+{size}, PC={machine.reg_read(ac.UC_ARM64_REG_PC):#x}")


u.hook_add(UC_HOOK_CODE, code_hook)
u.hook_add(UC_HOOK_MEM_WRITE, write_hook)
u.reg_write(ac.UC_ARM64_REG_TPIDR_EL0, TCB)
word(HEAP, TABLE)
u.mem_write(HEAP + 76, struct.pack("<I", 4))
word(HEAP + 80, HEAP + 88)
for offset, name in ((16, "Allocate"), (24, "Reallocate"), (32, "Free"), (48, "Contains"), (56, "Size")):
    word(TABLE + offset, bodies["UnityDebug" + name]["Address"])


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
    check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, f"{name} terminates within its instruction budget")
    check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xFFF0, f"{name} restores SP")
    for register in range(19, 30):
        check(u.reg_read(getattr(ac, f"UC_ARM64_REG_X{register}")) == 0xA5A50000 + register, f"{name} preserves x{register}")
    return u.reg_read(ac.UC_ARM64_REG_X0)


def intact():
    for pointer, payload in live.items():
        check(bytes(u.mem_read(pointer, len(payload))) == payload, "live debug payload remains intact")
    check(read_word(HEAP + 216) == 0 and read_word(HEAP + 152) == 0, "scoped owner and lock are released")
    check(read_word(HEAP + 240) == sum(map(len, live.values())), "native live tracking size agrees with logical headers")
    check(read_word(HEAP + 248) == sum(len(payload) + 23 for payload in live.values()), "native tracking overhead agrees with the fixed header charge")


def remember(pointer, size, alignment, marker):
    check(pointer != 0 and pointer % alignment == 0, "debug payload retains fixed alignment")
    check(storage(pointer, size), "payload fits its actual malloc allocation")
    check(all(pointer + size <= p or p + len(data) <= pointer for p, data in live.items()), "live payloads do not overlap")
    check(call("UnityDebugContains", HEAP, pointer) == 1, "radix records exact payload ownership")
    check(call("UnityDebugSize", HEAP, pointer) == size, "native header records exact logical size")
    payload = bytes((marker + i * 17) & 255 for i in range(size))
    u.mem_write(pointer, payload)
    live[pointer] = payload
    intact()


def allocate(size, alignment, marker):
    pointer = call("UnityDebugAllocate", HEAP, size, alignment)
    remember(pointer, size, alignment, marker)
    return pointer


def resize(pointer, size, alignment, marker):
    previous = live[pointer]
    result = call("UnityDebugReallocate", HEAP, pointer, size, alignment)
    check(result != 0, "successful libc resize produces an owned payload")
    check(bytes(u.mem_read(result, min(size, len(previous)))) == previous[:size], "raw resize and padding memmove preserve the exact logical prefix")
    check(call("UnityDebugContains", HEAP, pointer) == 0, "radix drops the previous payload address")
    del live[pointer]
    remember(result, size, alignment, marker)
    return result


def release(pointer):
    call("UnityDebugFree", HEAP, pointer)
    del live[pointer]
    check(call("UnityDebugContains", HEAP, pointer) == 0, "released payload no longer belongs to radix")
    intact()


for feature in (0, 1):
    u.mem_write(FLAG, bytes([feature]))
    for alignment in (8, 16):
        for size in (1, 7, 8, 15, 16, 31, 127, 1024, 32769, 65536):
            pointer = allocate(size, alignment, size)
            pointer = resize(pointer, max(1, size // 2), alignment, size + 1)
            pointer = resize(pointer, size, alignment, size + 2)
            release(pointer)
    # Allocation failure leaves the radix and existing payloads untouched.
    pointer = allocate(64, 16, feature)
    before = bytes(u.mem_read(HEAP, 272))
    fail_malloc = True
    check(call("UnityDebugAllocate", HEAP, 128, 16) == 0, "libc allocation failure remains null")
    fail_malloc = False
    check(bytes(u.mem_read(HEAP, 272)) == before, "failed allocation does not alter tracking or locking")
    intact()
    release(pointer)
rng = random.Random(602607)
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
check(not raw, "all payload and radix allocations are released")
# The real debug resize removes tracking BEFORE libc realloc. On allocation
# failure the raw block survives, but the original native code does not restore
# radix ownership. Preserve and report this behavior instead of asserting a
# stronger failure contract or silently re-registering the old pointer.
pointer = allocate(64, 16, 91)
payload = live[pointer]
fail_realloc = True
check(call("UnityDebugReallocate", HEAP, pointer, 128, 16) == 0, "failed libc resize remains null")
check(bytes(u.mem_read(pointer, len(payload))) == payload and storage(pointer, len(payload)), "failed libc resize retains raw bytes")
check(call("UnityDebugContains", HEAP, pointer) == 0, "native failed resize leaves the old allocation untracked")
check(len(raw) == 1 and read_word(HEAP + 240) == 0 and read_word(HEAP + 248) == 0, "only the original raw block survives failed resize")
check(threads > 0 and moves > 0 and failures == 3, "native locks, padding moves and failure paths executed")
print(f"BURST_DEBUG_CPU_PASS calls={calls} assertions={checks} raw_allocations={allocations} padding_moves={moves} thread_reads={threads} allocation_failures={failures} randomized_operations=160")
