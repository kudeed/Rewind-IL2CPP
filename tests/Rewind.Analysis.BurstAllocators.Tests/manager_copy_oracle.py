#!/usr/bin/env python3
"""Execute native manager copy/release bodies with explicit caller-owned boundary models.

Allocator/TLS selection and virtual object methods remain separate proof obligations.
This oracle checks the manager's native sequencing, forwarding, ownership search and
failure branches; it does not claim a complete runtime manager construction domain.
"""
import json
import struct
import sys
from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE, UC_HOOK_MEM_WRITE
from unicorn import arm64_const as ac

with open(sys.argv[1], encoding="utf-8") as stream:
    fixture = json.load(stream)
bodies = {body["Name"]: body for body in fixture["Bodies"]}
instructions = {body["Address"] + i * 4: word for body in bodies.values() for i, word in enumerate(body["Words"])}
MANAGER, SELECTED, OWNER, BOOTSTRAP, CUSTOM, TLS, RADIX = 0x200000, 0x220000, 0x221000, 0x222000, 0x223000, 0x224000, 0x240000
STACK, OLD, NEW, STOP, TABLE = 0x300000, 0x800000, 0x900000, 0x1FFF0, 0x25000
ALLOCATE, SELECT, TLS_CONTAINS, LABEL, TLS_FREE = (0x1F400 + i * 16 for i in range(5))
CONTAINS, SIZE, FREE, CAPABILITY = (0x1F500 + i * 16 for i in range(4))
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_MAX)
for base, size in ((0x1000, 0x30000), (0x40000, 0x30000), (MANAGER, 0x50000), (STACK, 0x10000), (OLD, 0x20000), (NEW, 0x20000)):
    u.mem_map(base, size)
for body in bodies.values():
    u.mem_write(body["Address"], struct.pack("<" + "I" * len(body["Words"]), *body["Words"]))
for data in fixture["Data"]:
    u.mem_write(data["Address"], bytes.fromhex(data["Bytes"]))
checks = calls = scenarios = 0
events = []
owner = SELECTED
old_size = new_size = alignment = flags = label = 0
fail_allocate = False
fallback_label = 165
CONTEXT, RELEASE_FLAGS = 0x12345678, 0x35


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(f"{why}; registers={args(4)}; events={events}")


def word(at, value):
    u.mem_write(at, struct.pack("<Q", value))


def integer(at, value):
    u.mem_write(at, struct.pack("<I", value))


def args(count):
    return [u.reg_read(getattr(ac, f"UC_ARM64_REG_X{i}")) for i in range(count)]


def code_hook(machine, address, size, _):
    if address in (bodies["UnityManagerReleaseBody"]["Address"], bodies["UnityManagerTryReleaseBody"]["Address"]):
        current = args(5)
        release_entry = address == bodies["UnityManagerReleaseBody"]["Address"]
        # A direct public Release invocation has not executed its own AND yet.
        # Calls from Copy and recursive Release already carry the masked label.
        expected_label = label if release_entry and machine.reg_read(ac.UC_ARM64_REG_LR) == STOP else label & 0xFFFF
        check(current == [MANAGER, OLD, expected_label, CONTEXT, RELEASE_FLAGS] or
              fallback_label == 159 and current == [MANAGER, OLD, 159, CONTEXT, RELEASE_FLAGS],
              "recursive release retains context and flags while forwarding the selected label")
        events.append(("release" if release_entry else "try-release", current[2]))
        return
    if address == ALLOCATE:
        check(args(7) == [MANAGER, new_size, alignment, label & 0xFFFF, flags, CONTEXT, RELEASE_FLAGS],
              "manager allocation forwards size, alignment, masked label and both contexts")
        events.append("allocate")
        machine.reg_write(ac.UC_ARM64_REG_X0, 0 if fail_allocate else NEW)
    elif address == SELECT:
        actual_manager, actual_label = args(2)
        recursive = fallback_label == 159 and actual_label == 159
        check(actual_manager == MANAGER and (actual_label == label & 0xFFFF or recursive),
              "selection retains the original masked label or the explicit recursive label")
        events.append("select-recursive" if recursive else "select")
        machine.reg_write(ac.UC_ARM64_REG_X0, owner if recursive else SELECTED)
    elif address == CONTAINS:
        obj, pointer = args(2)
        check(obj in (SELECTED, OWNER, BOOTSTRAP, CUSTOM) and pointer == OLD, "ownership query uses the exact original pointer")
        events.append(("contains", obj))
        machine.reg_write(ac.UC_ARM64_REG_X0, int(obj == owner))
    elif address == CAPABILITY:
        events.append("capability")
        machine.reg_write(ac.UC_ARM64_REG_X0, 1)
    elif address == SIZE:
        check(args(2) == [owner, OLD], "size query uses the discovered owner and original pointer")
        events.append("size")
        machine.reg_write(ac.UC_ARM64_REG_X0, old_size)
    elif address == FREE:
        check(args(2) == [owner, OLD], "native virtual release uses the actual owner")
        events.append("free")
    elif address == TLS_CONTAINS:
        check(args(2) == [TLS, OLD], "TLS predicate receives the initialized TLS object")
        events.append("tls-contains")
        machine.reg_write(ac.UC_ARM64_REG_X0, int(owner == TLS))
    elif address == TLS_FREE:
        check(args(2) == [TLS, OLD], "TLS release receives the original pointer")
        events.append("tls-free")
        machine.reg_write(ac.UC_ARM64_REG_X0, int(owner == TLS))
    elif address == LABEL:
        check(args(2) == [MANAGER, label & 0xFFFF], "fallback label uses the original label")
        events.append("fallback-label")
        machine.reg_write(ac.UC_ARM64_REG_X0, fallback_label)
    elif address == fixture["Memcpy"]:
        destination, source, count = args(3)
        check((destination, source, count) == (NEW, OLD, min(old_size, new_size)), "copy transfers exactly min(old size,new size)")
        check("size" in events and "free" not in events, "size and copy occur before release")
        events.append("copy")
        machine.mem_write(destination, bytes(machine.mem_read(source, count)))
    elif address == fixture["Free"]:
        check(args(1) == [OLD], "unmatched native raw release keeps the original pointer")
        events.append("raw-free")
    elif address == fixture["ThreadSelf"]:
        events.append("thread-self")
        machine.reg_write(ac.UC_ARM64_REG_X0, 0x1234)
    elif address == 0x1F300:
        raise AssertionError(f"unbound call reached at LR={machine.reg_read(ac.UC_ARM64_REG_LR):#x}")
    else:
        return
    machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def write_hook(machine, access, address, size, value, _):
    if not any(start <= address and address + size <= end for start, end in (
        (MANAGER + 456, MANAGER + 532), (STACK, STACK + 0x10000))):
        raise AssertionError(f"native manager write outside scoped lock/stack: {address:#x}+{size}")


u.hook_add(UC_HOOK_CODE, code_hook)
u.hook_add(UC_HOOK_MEM_WRITE, write_hook)
for offset, target in ((32, FREE), (40, bodies["UnityOwnershipTryFreeBody"]["Address"]), (48, CONTAINS), (56, SIZE), (64, CAPABILITY)):
    word(TABLE + offset, target)
for obj in (SELECTED, OWNER, BOOTSTRAP, CUSTOM, TLS):
    word(obj, TABLE)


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
        raise RuntimeError(f"{name} args={values} PC={pc:#x} opcode={opcode} events={events}") from error
    check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, "native manager call terminates within its budget")
    check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xFFF0, "manager restores SP")
    for register in range(19, 30):
        check(u.reg_read(getattr(ac, f"UC_ARM64_REG_X{register}")) == 0xA5A50000 + register, f"manager preserves x{register}")
    return u.reg_read(ac.UC_ARM64_REG_X0)


def setup(mode):
    global owner, events, fallback_label
    u.mem_write(MANAGER, bytes(65536))
    u.mem_write(RADIX, bytes(4096))
    u.mem_write(MANAGER + 5, b"\x01")
    word(MANAGER + 32, BOOTSTRAP)
    fallback_label = 159 if mode == "recursive" else 165
    owner = {"recursive": OWNER, "selected": SELECTED, "registry": OWNER, "scan": OWNER, "bootstrap": BOOTSTRAP,
             "custom": CUSTOM, "tls": TLS, "unknown": 0}[mode]
    if mode in ("registry", "recursive"):
        word(MANAGER + 8528, RADIX)
        integer(RADIX, 7)
        word(MANAGER + 41312 + 7 * 8, OWNER)
    elif mode == "scan":
        integer(MANAGER, 2)
        word(MANAGER + 7 * 8, SELECTED)
        word(MANAGER + 8 * 8, OWNER)
    elif mode == "custom":
        word(MANAGER + 536, CUSTOM)
    elif mode == "tls":
        word(MANAGER + 16, TLS)
    events = []


for mode in ("selected", "registry", "scan", "bootstrap", "custom", "recursive"):
    for old_size, new_size in ((1, 1), (31, 7), (7, 127), (1024, 32769)):
        setup(mode)
        alignment, flags, label = 16, 1, 0xBEEF0010
        payload = bytes((i * 17 + 23) & 255 for i in range(old_size))
        u.mem_write(OLD, payload)
        u.mem_write(NEW, b"\xCC" * (new_size + 16))
        result = call("UnityManagerCopyFallbackBody", MANAGER, OLD, new_size, alignment, label, flags, CONTEXT, RELEASE_FLAGS)
        check(result == NEW, "manager returns the actual new allocation saved across release calls")
        check(bytes(u.mem_read(NEW, min(old_size, new_size))) == payload[:new_size], "new payload retains the old prefix")
        check(bytes(u.mem_read(NEW + min(old_size, new_size), new_size + 16 - min(old_size, new_size))) ==
              b"\xCC" * (new_size + 16 - min(old_size, new_size)), "copy does not touch the uninitialized new tail or its boundary")
        check(bytes(u.mem_read(OLD, old_size)) == payload, "manager does not overwrite the source")
        check(events.count("allocate") == events.count("size") == events.count("copy") == events.count("free") == 1,
              "exactly one allocation, size query, copy and original release")
        check(events.index("allocate") < events.index("size") < events.index("copy") < events.index("free"), "native operation ordering")
        check("raw-free" not in events, "known ownership never takes the unmatched raw-free branch")
        if mode == "recursive":
            check(events.count(("release", 159)) == 1 and events.count("select-recursive") == 1,
                  "nonterminal label executes the real recursive release exactly once")
        scenarios += 1
setup("selected")
fail_allocate = True
check(call("UnityManagerCopyFallbackBody", MANAGER, OLD, new_size, alignment, label, flags, CONTEXT, RELEASE_FLAGS) == 0,
      "nullable-allocation flag preserves the native null result")
check(events == ["allocate"], "allocation failure skips all ownership queries, copies and releases")
fail_allocate = False
scenarios += 1
for mode in ("registry", "scan", "bootstrap", "custom", "tls", "unknown"):
    setup(mode)
    check(call("UnityManagerFindOwnerBody", MANAGER, OLD) == owner, "actual complete owner lookup: " + mode)
    scenarios += 1
for mode in ("registry", "unknown"):
    setup(mode)
    u.mem_write(MANAGER + 5, b"\x00")
    call("UnityManagerReleaseBody", MANAGER, OLD, label, CONTEXT, RELEASE_FLAGS)
    check(events.count("free") == int(owner != 0) and "raw-free" not in events,
          "inactive manager frees a discovered owner and leaves unmatched pointers untouched")
    scenarios += 1
setup("unknown")
call("UnityManagerReleaseBody", MANAGER, OLD, label, CONTEXT, RELEASE_FLAGS)
check(events.count("raw-free") == 1 and "free" not in events,
      "only the active unmatched manager path performs the original raw free")
scenarios += 1
print(f"BURST_MANAGER_COPY_CPU_PASS calls={calls} assertions={checks} scenarios={scenarios} boundaries=explicit-caller-models")
