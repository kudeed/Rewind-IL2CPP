#!/usr/bin/env python3
"""Bounded read-only ELF64/AArch64 disassembly using an existing Capstone library."""
import argparse
import ctypes
import hashlib
import mmap
import struct


def disassemble(elf, library, start, end):
    if start < 0 or not 0 < end-start <= 65536 or start % 4 or end % 4:
        raise ValueError("require an aligned native range of at most 64 KiB")
    with open(elf, "rb") as handle:
        image = mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ)
        try:
            if image[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", image, 18)[0] != 183:
                raise ValueError("require little-endian ELF64 AArch64")
            phoff = struct.unpack_from("<Q", image, 32)[0]
            phsize, phnum = struct.unpack_from("<HH", image, 54)
            for index in range(phnum):
                kind, flags, offset, va, _, filesz, _, _ = struct.unpack_from("<IIQQQQQQ", image, phoff + index*phsize)
                if kind == 1 and flags & 1 and va <= start < end <= va+filesz:
                    code = image[offset+start-va:offset+end-va]
                    break
            else:
                raise ValueError("range is not in one file-backed executable load segment")
        finally:
            image.close()
    lib = ctypes.CDLL(library)
    major, minor = ctypes.c_int(), ctypes.c_int()
    lib.cs_version.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)]
    lib.cs_version(ctypes.byref(major), ctypes.byref(minor))
    if major.value not in (4, 5):
        raise ValueError("unhandled Capstone instruction structure version")
    class Insn(ctypes.Structure):
        _fields_ = [("id", ctypes.c_uint), ("address", ctypes.c_uint64),
                    ("size", ctypes.c_uint16), ("bytes", ctypes.c_uint8 * (16 if major.value == 4 else 24)),
                    ("mnemonic", ctypes.c_char * 32), ("op_str", ctypes.c_char * 160),
                    ("detail", ctypes.c_void_p)]
    lib.cs_open.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_size_t)]
    lib.cs_open.restype = ctypes.c_int
    lib.cs_disasm.argtypes = [ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint64,
                             ctypes.c_size_t, ctypes.POINTER(ctypes.POINTER(Insn))]
    lib.cs_disasm.restype = ctypes.c_size_t
    lib.cs_free.argtypes = [ctypes.POINTER(Insn), ctypes.c_size_t]
    lib.cs_close.argtypes = [ctypes.POINTER(ctypes.c_size_t)]
    session = ctypes.c_size_t()
    if lib.cs_open(1, 0, ctypes.byref(session)):
        raise RuntimeError("Capstone ARM64 open failed")
    instructions = ctypes.POINTER(Insn)()
    count = 0
    try:
        buffer = ctypes.create_string_buffer(code)
        count = lib.cs_disasm(session.value, buffer, len(code), start, 0, ctypes.byref(instructions))
        result = [(instructions[i].address, bytes(instructions[i].bytes[:instructions[i].size]),
                   instructions[i].mnemonic.decode(), instructions[i].op_str.decode()) for i in range(count)]
        if sum(len(x[1]) for x in result) != len(code):
            raise ValueError("Capstone did not decode the entire requested range")
        return hashlib.sha256(code).hexdigest(), result
    finally:
        if instructions:
            lib.cs_free(instructions, count)
        lib.cs_close(ctypes.byref(session))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf")
    parser.add_argument("start", type=lambda x: int(x, 0))
    parser.add_argument("end", type=lambda x: int(x, 0))
    parser.add_argument("--library", required=True)
    args = parser.parse_args()
    digest, result = disassemble(args.elf, args.library, args.start, args.end)
    print("native_range_sha256=" + digest)
    for address, data, mnemonic, operands in result:
        print(f"0x{address:X}: {data.hex()}  {mnemonic} {operands}")
