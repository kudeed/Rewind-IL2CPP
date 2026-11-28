"""Independent CPU oracle; synthetic instruction bytes and full state only."""
import base64
import json
import random
import struct
import sys
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from unicorn import Uc, UC_ARCH_ARM64, UC_MODE_ARM
from unicorn import arm64_const as ac

rng = random.Random(20261128)
dis = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
mask = (1 << 64) - 1
encodings = []


def add(kind, word):
    inst = next(dis.disasm(struct.pack('<I', word), 0), None)
    if inst is None or inst.mnemonic != kind:
        raise RuntimeError(('Oracle encoding differs', kind, hex(word), str(inst)))
    encodings.append((kind, word))


for q in (0, 1):
    for size in ((0, 1) if q else (0,)):
        for kind, base in [('fcmeq', 0x0ea0d800), ('fcmgt', 0x0ea0c800),
                           ('fcmge', 0x2ea0c800), ('fcmle', 0x2ea0d800)]:
            for dest, source in [(0, 1), (1, 1), (31, 0)]:
                add(kind, base | (q << 30) | (size << 22) | (source << 5) | dest)
        for kind, base in [('facge', 0x2e20ec00), ('facgt', 0x2ea0ec00)]:
            for dest, source, second in [(0, 1, 2), (1, 1, 2), (2, 1, 2)]:
                add(kind, base | (q << 30) | (size << 22) | (second << 16) | (source << 5) | dest)
    for dest, source in [(0, 1), (1, 1), (31, 0)]:
        add('fcvtl2' if q else 'fcvtl', 0x0e617800 | (q << 30) | (source << 5) | dest)
    for dest, source, second in [(0, 1, 2), (1, 1, 2), (2, 1, 2)]:
        add('orn', 0x0ee01c00 | (q << 30) | (second << 16) | (source << 5) | dest)
    for registers, opcode in [(2, 8), (3, 4), (4, 0)]:
        for size in range(4 if q else 3):
            for load in (0, 1):
                for post in (0, 1):
                    for dest in (0, 30, 31):
                        word = 0x0c000000 | (q << 30) | (load << 22) | (opcode << 12) | (size << 10) | (9 << 5) | dest
                        if post:
                            word |= (1 << 23) | (31 << 16)
                        add(('ld' if load else 'st') + str(registers), word)

pool32 = [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x807fffff, 0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc01234, 0xffc01234, 0x7f801234]
pool64 = [0, 1 << 63, 1, (1 << 63) | 1, 0x3ff0000000000000, 0xbff0000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000001234, 0x7ff0000000001234]
rows = []
for kind, word in encodings:
    for iteration in range(16):
        gp = [rng.getrandbits(64) for _ in range(34)]
        gp[9] = 0x6000
        gp[27] = 0x3000
        vectors = [rng.getrandbits(128) for _ in range(32)]
        if kind.startswith('f'):
            bits = 32 if kind.startswith('fcvtl') or not (word >> 22) & 1 else 64
            pool = pool32 if bits == 32 else pool64
            for source in [(word >> 5) & 31] + ([(word >> 16) & 31] if kind.startswith('fac') else []):
                vectors[source] = sum(pool[(iteration + j) % len(pool)] << (bits * j) for j in range(128 // bits))
        memory = bytes(rng.getrandbits(8) for _ in range(256))
        uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        uc.mem_map(0x1000, 0x1000)
        uc.mem_map(0x6000, 0x1000)
        uc.mem_write(0x1000, struct.pack('<I', word))
        uc.mem_write(0x6000, memory)
        for j in range(31):
            uc.reg_write(getattr(ac, 'UC_ARM64_REG_X' + str(j)), gp[j])
        for j in range(32):
            uc.reg_write(getattr(ac, 'UC_ARM64_REG_Q' + str(j)), vectors[j])
        uc.reg_write(ac.UC_ARM64_REG_FPCR, 0)
        uc.emu_start(0x1000, 0x1004, count=1)
        expected = [uc.reg_read(getattr(ac, 'UC_ARM64_REG_Q' + str(j))) for j in range(32)]
        halves = lambda values: [half for value in values for half in (value & mask, value >> 64)]
        rows.append(dict(Name=kind + '-' + hex(word) + '-' + str(iteration), Word=word, Gp=gp, Vectors=halves(vectors),
                         Memory=base64.b64encode(memory).decode(), ExpectedVectors=halves(expected),
                         ExpectedMemory=base64.b64encode(bytes(uc.mem_read(0x6000, 256))).decode(),
                         ExpectedBase=uc.reg_read(ac.UC_ARM64_REG_X9), Fpcr=0))
with open(sys.argv[1], 'x') as output:
    json.dump(rows, output, separators=(',', ':'))
print('REQUIRED_SIMD_CPU_ORACLE cases=' + str(len(rows)))
