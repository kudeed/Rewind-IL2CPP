#!/usr/bin/env python3
"""Execute native radix registration, lookup and forwarding against a range model."""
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
ROOT, WRAPPER, HEAP, STACK, STOP, COUNTER = 0x200000, 0x210000, 0x220000, 0x300000, 0x1FFF0, 0x2F000
GRANULE, PAGE_BYTES = 1 << 28, 16384
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_MAX)
u.mem_map(0x40000, 0x30000)
u.mem_map(0x1000, 0x30000)
u.mem_map(ROOT, 0x60000)
u.mem_map(STACK, 0x10000)
for body in bodies.values():
    u.mem_write(body["Address"], struct.pack("<"+"I"*len(body["Words"]), *body["Words"]))
for data in fixture["Data"]:
    u.mem_write(data["Address"], bytes.fromhex(data["Bytes"]))
checks = calls = allocations = frees = 0
pages = set()
ranges = {}
race_slot = None
race_page = None


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(why)


def word(address, value):
    u.mem_write(address, struct.pack("<Q", value))


def read_word(address):
    return int.from_bytes(u.mem_read(address, 8), "little")


def new_page():
    global allocations
    pointer = HEAP + allocations * PAGE_BYTES
    check(pointer + PAGE_BYTES <= HEAP + 0x40000, "fixture metadata heap capacity")
    allocations += 1
    pages.add(pointer)
    u.mem_write(pointer, b"\xCD" * PAGE_BYTES)
    return pointer


def code_hook(machine, address, size, _):
    global frees, race_slot, race_page
    if address == fixture["Malloc"]:
        check(machine.reg_read(ac.UC_ARM64_REG_X0) == PAGE_BYTES, "native radix allocation has exact metadata page size")
        machine.reg_write(ac.UC_ARM64_REG_X0, new_page())
    elif address == fixture["Memset"]:
        pointer = machine.reg_read(ac.UC_ARM64_REG_X0)
        check(pointer in pages and machine.reg_read(ac.UC_ARM64_REG_X1) == 0 and
              machine.reg_read(ac.UC_ARM64_REG_X2) == PAGE_BYTES, "new radix page is cleared completely before publication")
        machine.mem_write(pointer, bytes(PAGE_BYTES))
        if race_slot is not None:
            check(read_word(race_slot) == 0, "race starts from an unpublished radix slot")
            race_page = new_page()
            machine.mem_write(race_page, bytes(PAGE_BYTES))
            word(COUNTER, read_word(COUNTER) + PAGE_BYTES)
            word(race_slot, race_page)
            race_slot = None
    elif address == fixture["Free"]:
        pointer = machine.reg_read(ac.UC_ARM64_REG_X0)
        check(pointer in pages and pointer != race_page, "losing publication frees only its own unused page")
        pages.remove(pointer)
        frees += 1
    else:
        return
    machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def write_hook(machine, access, address, size, value, _):
    allowed = any(start <= address and address + size <= end for start, end in (
        (ROOT + 96, ROOT + 0x10000), (COUNTER, COUNTER + 8), (STACK, STACK + 0x10000)))
    allowed |= any(p <= address and address + size <= p + PAGE_BYTES for p in pages)
    if not allowed:
        raise AssertionError(f"native metadata write outside owned domains: {address:#x}+{size}, PC={machine.reg_read(ac.UC_ARM64_REG_PC):#x}")


u.hook_add(UC_HOOK_CODE, code_hook)
u.hook_add(UC_HOOK_MEM_WRITE, write_hook)
word(ROOT, 0x20C00)
word(0x20C00 + 32, bodies["UnityTrackerLookup"]["Address"])
word(0x20C00 + 40, bodies["UnityTrackerOwner"]["Address"])
word(WRAPPER + 16, ROOT)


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
        u.emu_start(bodies["UnityTracker" + name]["Address"], STOP, count=200000)
    except UcError as error:
        pc = u.reg_read(ac.UC_ARM64_REG_PC)
        opcode = f"{instructions[pc]:08x}" if pc in instructions else "<outside authenticated bodies>"
        raise RuntimeError(f"UnityTracker{name} args={args} PC={pc:#x} opcode={opcode}") from error
    check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, f"{name} returns within its instruction budget")
    check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xFFF0, f"{name} restores SP")
    for register in range(19, 30):
        check(u.reg_read(getattr(ac, f"UC_ARM64_REG_X{register}")) == 0xA5A50000 + register, f"{name} preserves x{register}")
    return u.reg_read(ac.UC_ARM64_REG_X0)


def probe(index, within=0):
    address = index * GRANULE + within
    matches = [(base, count, owner) for base, (count, owner) in ranges.items() if base <= index < base + count]
    check(len(matches) <= 1, "independent model ranges do not overlap")
    expected = matches[0][0] * GRANULE if matches else 0
    check(call("Lookup", ROOT, address) == expected, "lookup returns exact registered range base")
    check(call("WrappedLookup", WRAPPER, address) == expected, "forwarding lookup retains address and root")
    raw_owner = call("Owner", ROOT, address)
    if matches:
        base, _, owner = matches[0]
        check(raw_owner & 0xFFFFFF == owner, "owner identity survives native back-distance encoding")
        check(raw_owner >> 24 == min(index - base, 255), "long range back-distance saturates at the native marker")
    else:
        check(raw_owner & 0x7FF == 0, "unregistered range has no owning allocator")
    check(call("WrappedOwner", WRAPPER, address) == (raw_owner & ~0x7FF) | ((raw_owner >> 11) & 0x7FF),
          "forwarding owner exposes the registered child identity")


for index in (0, 1, 4095, 4096, 8192):
    probe(index, 13)
# Cross radix pages and the 255-granule backward traversal marker.
for base, count, owner in ((32, 1, 7), (4000, 600, 17 | (23 << 11)), (8192, 2, 3)):
    call("SetRange", ROOT, base * GRANULE, count * GRANULE, owner)
    ranges[base] = (count, owner)
    for index in sorted({base - 1, base, base + count // 2, base + count - 1, base + count}):
        probe(index, GRANULE - 1)
    for index in (base + 254, base + 255, base + 256):
        if index < base + count:
            probe(index, 19)
check(read_word(COUNTER) == len(pages) * PAGE_BYTES, "successful publication accounts for exact metadata capacity")
# Force a second publisher to win between memset and the original native CAS.
base, count, owner = 12288, 4, 29
race_slot = ROOT + 96 + (base >> 12) * 8
before_counter, before_frees = read_word(COUNTER), frees
call("SetRange", ROOT, base * GRANULE, count * GRANULE, owner)
ranges[base] = (count, owner)
check(race_slot is None and race_page is not None, "publication race reached the actual native CAS path")
check(frees == before_frees + 1 and read_word(COUNTER) == before_counter + PAGE_BYTES and read_word(COUNTER) == len(pages) * PAGE_BYTES,
      "losing allocation is freed and its accounting increment is reversed")
for index in range(base, base + count):
    probe(index, 31)
rng = random.Random(602605)
for _ in range(120):
    base = rng.choice(list(ranges))
    count, _ = ranges[base]
    probe(base + rng.randrange(count), rng.randrange(GRANULE))
for base, (count, _) in list(ranges.items()):
    call("SetRange", ROOT, base * GRANULE, count * GRANULE, 0)
    del ranges[base]
    for index in (base, base + count // 2, base + count - 1):
        probe(index, 7)
check(frees == 1, "unregistering changes ownership entries without freeing unrelated metadata pages")
print(f"BURST_REGION_CPU_PASS calls={calls} assertions={checks} radix_pages={len(pages)} losing_publications={frees} randomized_probes=120")
