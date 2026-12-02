#!/usr/bin/env python3
"""Execute the native allocator base constructor; manager callbacks are explicit obligations."""
import json
import struct
import sys
from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE, UC_HOOK_MEM_WRITE
from unicorn import arm64_const as ac

with open(sys.argv[1], encoding="utf-8") as stream:
    fixture = json.load(stream)
body = next(b for b in fixture["Bodies"] if b["Name"] == "UnityJobBaseConstructor")
instructions = {body["Address"] + i * 4: word for i, word in enumerate(body["Words"])}
OBJECT, SOURCE, MANAGER, STACK, STOP = 0x200000, 0x210000, 0x220000, 0x300000, 0x1FFF0
u = Uc(UC_ARCH_ARM64, UC_MODE_ARM, cpu=ac.UC_CPU_ARM64_MAX)
for base, size in ((0x1000, 0x30000), (0x40000, 0x30000), (OBJECT, 0x30000), (STACK, 0x10000)):
    u.mem_map(base, size)
u.mem_write(body["Address"], struct.pack("<" + "I" * len(body["Words"]), *body["Words"]))
checks = calls = 0
events = []
name = b""
owner = 0
lazy = False


def check(value, why):
    global checks
    checks += 1
    if not value:
        raise AssertionError(f"{why}; PC={u.reg_read(ac.UC_ARM64_REG_PC):#x}; events={events}")


def reg(i):
    return u.reg_read(getattr(ac, f"UC_ARM64_REG_X{i}"))


def read64(at):
    return int.from_bytes(u.mem_read(at, 8), "little")


def code_hook(machine, address, size, _):
    if address == fixture["Strlen"]:
        check(reg(0) == SOURCE and not events, "strlen observes exactly the incoming name first")
        events.append("strlen")
        machine.reg_write(ac.UC_ARM64_REG_X0, len(name))
    elif address == fixture["Memcpy"]:
        count = min(len(name), 63) + 1
        check([reg(i) for i in range(3)] == [OBJECT + 8, SOURCE, count] and events == ["strlen"],
              "native name copy keeps its exact 64-byte bound, including the original long-name semantics")
        machine.mem_write(OBJECT + 8, bytes(machine.mem_read(SOURCE, count)))
        events.append("copy")
        machine.reg_write(ac.UC_ARM64_REG_X0, OBJECT + 8)
    elif address == fixture["BaseGetter"]:
        check(lazy and events == ["strlen", "copy"] and read64(fixture["BaseSingleton"]) == 0,
              "lazy manager initialization only occurs on the observed null singleton")
        machine.mem_write(fixture["BaseSingleton"], struct.pack("<Q", MANAGER))
        # Deliberately unrelated return: constructor must reload the published singleton.
        machine.reg_write(ac.UC_ARM64_REG_X0, 0xBAD)
        events.append("initialize")
    elif address == fixture["BaseRegistration"]:
        expected = ["strlen", "copy"] + (["initialize"] if lazy else [])
        check(events == expected and [reg(i) for i in range(2)] == [MANAGER, OBJECT],
              "owner registration receives the exact reloaded manager and original object")
        check(read64(OBJECT) == fixture["BaseTable"], "base vtable installed before registration")
        machine.reg_write(ac.UC_ARM64_REG_X0, owner)
        events.append("register")
    elif address == STOP:
        machine.emu_stop()
        return
    else:
        check(address in instructions, "no undeclared native transfer")
        return
    machine.reg_write(ac.UC_ARM64_REG_PC, machine.reg_read(ac.UC_ARM64_REG_LR))


def writes(machine, access, address, size, value, _):
    check((OBJECT <= address and address + size <= OBJECT + 74) or
          (STACK <= address and address + size <= STACK + 0x10000),
          "native writes remain inside constructor fields and its own stack")


u.hook_add(UC_HOOK_CODE, code_hook)
u.hook_add(UC_HOOK_MEM_WRITE, writes)
for lazy in (False, True):
    for length in (0, 1, 31, 62, 63, 64, 65, 200, 1024):
        for owner in (0, 7, 65535, 0x12345678):
            name = bytes(65 + i % 26 for i in range(length))
            events.clear()
            u.mem_write(OBJECT, bytes([0xA5]) * 128)
            u.mem_write(SOURCE, name + b"\0" + bytes([0xCC]) * 128)
            u.mem_write(fixture["BaseSingleton"], struct.pack("<Q", 0 if lazy else MANAGER))
            u.reg_write(ac.UC_ARM64_REG_SP, STACK + 0xF000)
            u.reg_write(ac.UC_ARM64_REG_LR, STOP)
            for i in range(19, 30):
                u.reg_write(getattr(ac, f"UC_ARM64_REG_X{i}"), 0xABC000 + i)
            u.reg_write(ac.UC_ARM64_REG_X0, OBJECT)
            u.reg_write(ac.UC_ARM64_REG_X1, SOURCE)
            try:
                u.emu_start(body["Address"], STOP + 4, count=1000)
            except UcError as exc:
                pc = u.reg_read(ac.UC_ARM64_REG_PC)
                raise AssertionError(f"native constructor failed at {pc:#x}, word={instructions.get(pc)}, events={events}") from exc
            calls += 1
            check(u.reg_read(ac.UC_ARM64_REG_PC) == STOP, "constructor returns within instruction budget")
            count = min(length, 63) + 1
            expected = bytearray([0xA5] * 128)
            expected[:8] = struct.pack("<Q", fixture["BaseTable"])
            expected[8:8 + count] = (name + b"\0")[:count]
            expected[72:74] = struct.pack("<H", owner & 0xFFFF)
            check(bytes(u.mem_read(OBJECT, 128)) == bytes(expected), "exact object writes preserve padding and surrounding fields")
            check(bytes(u.mem_read(SOURCE, length + 129)) == name + b"\0" + bytes([0xCC]) * 128,
                  "constructor leaves original name untouched")
            check(events.count("register") == 1, "each construction registers exactly once")
            check(u.reg_read(ac.UC_ARM64_REG_SP) == STACK + 0xF000 and all(
                reg(i) == 0xABC000 + i for i in range(19, 30)), "callee-saved registers and stack preserved")
print(f"BURST_ALLOCATOR_BASE_CPU_PASS calls={calls} checks={checks} lazy-paths=2 name-lengths=9 owner-values=4")
