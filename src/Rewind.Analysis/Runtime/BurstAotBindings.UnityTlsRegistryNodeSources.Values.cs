using Rewind.Analysis.Arm64;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private sealed partial class UnityRegistrySourceAnalysis
    {
        // Parameter == -1 denotes an exact bit constant; otherwise Bits is the signed/modular
        // byte displacement from that incoming physical AAPCS word. A truncated parameter is
        // unknown, never silently promoted back to the original full pointer.
        private readonly record struct RegistryTerm(int Parameter, ulong Bits);
        private sealed class RegistryValue(RegistryTerm[] terms)
        {
            internal readonly RegistryTerm[] Terms = terms;
            internal static RegistryValue Constant(ulong value) => One(new(-1, value));
            internal static RegistryValue One(RegistryTerm value) => new([value]);
            internal static RegistryValue? Of(IEnumerable<RegistryTerm> terms)
            {
                RegistryTerm[] distinct = terms.Distinct().OrderBy(t => t.Parameter).ThenBy(t => t.Bits).ToArray();
                // Widen unrelated integer loops to unknown instead of enumerating an unbounded
                // succession of addresses. An actual node source containing unknown still fails.
                return distinct.Length is > 0 and <= 8 ? new(distinct) : null;
            }
            internal static bool Same(RegistryValue? a, RegistryValue? b) =>
                ReferenceEquals(a, b) || a != null && b != null && a.Terms.SequenceEqual(b.Terms);
            internal static RegistryValue? Join(RegistryValue? a, RegistryValue? b) =>
                a == null || b == null ? null : Same(a, b) ? a : Of(a.Terms.Concat(b.Terms));
        }

        private static RegistryValue? Map(RegistryValue? value, Func<RegistryTerm, RegistryTerm?> operation)
        {
            if (value == null) return null;
            var terms = new List<RegistryTerm>(value.Terms.Length);
            foreach (RegistryTerm input in value.Terms)
            {
                RegistryTerm? result = operation(input);
                if (result == null) return null;
                terms.Add(result.Value);
            }
            return RegistryValue.Of(terms);
        }
        private static RegistryValue? Pair(RegistryValue? left, RegistryValue? right,
            Func<RegistryTerm, RegistryTerm, RegistryTerm?> operation)
        {
            if (left == null || right == null) return null;
            var terms = new List<RegistryTerm>();
            foreach (RegistryTerm a in left.Terms)
                foreach (RegistryTerm b in right.Terms)
                {
                    RegistryTerm? result = operation(a, b);
                    if (result == null) return null;
                    terms.Add(result.Value);
                }
            return RegistryValue.Of(terms);
        }
        private static RegistryValue? Width(RegistryValue? value, bool wide) =>
            wide ? value : Map(value, t => t.Parameter < 0 ? new(-1, (uint)t.Bits) : null);
        private static RegistryValue? ConstantMap(RegistryValue? value, Func<ulong, ulong> operation) =>
            Map(value, t => t.Parameter < 0 ? new(-1, operation(t.Bits)) : null);
        private static RegistryValue? Add(RegistryValue? a, RegistryValue? b, bool subtract, bool wide)
        {
            RegistryValue? result = Pair(Width(a, wide), Width(b, wide), (x, y) =>
            {
                if (y.Parameter < 0)
                    return new(x.Parameter, subtract ? unchecked(x.Bits - y.Bits) : unchecked(x.Bits + y.Bits));
                if (!subtract && x.Parameter < 0) return new(y.Parameter, unchecked(x.Bits + y.Bits));
                if (subtract && x.Parameter == y.Parameter) return new(-1, unchecked(x.Bits - y.Bits));
                return null;
            });
            return Width(result, wide);
        }
        private static RegistryValue? Shift(RegistryValue? value, A64Shift shift, int amount, bool wide)
        {
            value = Width(value, wide);
            if (amount == 0) return value;
            int bits = wide ? 64 : 32;
            if (amount < 0 || amount >= bits) return null;
            return ConstantMap(value, raw =>
            {
                ulong result = shift switch
                {
                    A64Shift.Lsl => raw << amount,
                    A64Shift.Lsr => raw >> amount,
                    A64Shift.Asr => wide ? unchecked((ulong)((long)raw >> amount))
                        : unchecked((uint)((int)raw >> amount)),
                    A64Shift.Ror => wide ? (raw >> amount) | (raw << (64 - amount))
                        : (uint)((raw >> amount) | (raw << (32 - amount))),
                    _ => 0,
                };
                return wide ? result : (uint)result;
            });
        }
        private static RegistryValue? Extended(RegistryValue? value, A64Extend extend, int shift)
        {
            if (extend is A64Extend.Uxtx or A64Extend.Sxtx)
                return Shift(value, A64Shift.Lsl, shift, true);
            return ConstantMap(value, raw =>
            {
                ulong bits = extend switch
                {
                    A64Extend.Uxtb => (byte)raw,
                    A64Extend.Uxth => (ushort)raw,
                    A64Extend.Uxtw => (uint)raw,
                    A64Extend.Sxtb => unchecked((ulong)(sbyte)raw),
                    A64Extend.Sxth => unchecked((ulong)(short)raw),
                    A64Extend.Sxtw => unchecked((ulong)(int)raw),
                    _ => raw,
                };
                return bits << shift;
            });
        }

        private bool Transfer(A64Instruction op, RegistryValue?[] input, out RegistryValue?[] output)
        {
            var next = (RegistryValue?[])input.Clone();
            output = next;
            if (op.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Sys or A64Op.Svc) return false;
            for (byte r = 0; r < 31; r++) if (UnityCoreWrites(op, r)) next[r] = null;
            RegistryValue? Read(byte r) => r == A64Instruction.Zr ? RegistryValue.Constant(0) : input[r];
            void Write(byte r, RegistryValue? value)
            {
                if (r < 31) next[r] = value;
                // SP never becomes an invented static-object address.
                else if (r == A64Instruction.Sp) next[r] = null;
            }
            RegistryValue? left = Read(op.Rn), right = Read(op.Rm);
            switch (op.Op)
            {
                case A64Op.Adr or A64Op.Adrp:
                    Write(op.Rd, RegistryValue.Constant(op.Target)); break;
                case A64Op.MovZ or A64Op.MovN:
                {
                    ulong value = (ulong)op.Imm << op.Amount;
                    if (op.Op == A64Op.MovN) value = ~value;
                    Write(op.Rd, RegistryValue.Constant(op.Is64 ? value : (uint)value)); break;
                }
                case A64Op.MovK:
                    Write(op.Rd, Width(ConstantMap(Read(op.Rd), value =>
                        (value & ~(0xffffUL << op.Amount)) | ((ulong)op.Imm << op.Amount)), op.Is64));
                    break;
                case A64Op.AddImm or A64Op.SubImm:
                    Write(op.Rd, Add(left, RegistryValue.Constant((ulong)op.Imm), op.Op == A64Op.SubImm, op.Is64));
                    break;
                case A64Op.AddReg or A64Op.SubReg:
                    Write(op.Rd, Add(left, Shift(right, op.Shift, op.Amount, op.Is64),
                        op.Op == A64Op.SubReg, op.Is64)); break;
                case A64Op.AddExt or A64Op.SubExt:
                    Write(op.Rd, Add(left, Extended(right, op.Extend, op.Amount),
                        op.Op == A64Op.SubExt, op.Is64)); break;
                case A64Op.Orr when op.Rn == A64Instruction.Zr:
                    Write(op.Rd, Shift(right, op.Shift, op.Amount, op.Is64)); break;
                case A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm:
                    Write(op.Rd, Width(ConstantMap(Width(left, op.Is64), value => op.Op switch
                    {
                        A64Op.AndImm => value & (ulong)op.Imm,
                        A64Op.OrrImm => value | (ulong)op.Imm,
                        _ => value ^ (ulong)op.Imm,
                    }), op.Is64)); break;
                case A64Op.And or A64Op.Orr or A64Op.Eor or A64Op.Bic or A64Op.Orn or A64Op.Eon:
                    Write(op.Rd, Width(Pair(Width(left, op.Is64), Shift(right, op.Shift, op.Amount, op.Is64),
                        (a, b) => a.Parameter >= 0 || b.Parameter >= 0 ? null : new(-1, op.Op switch
                        {
                            A64Op.And => a.Bits & b.Bits, A64Op.Orr => a.Bits | b.Bits,
                            A64Op.Eor => a.Bits ^ b.Bits, A64Op.Bic => a.Bits & ~b.Bits,
                            A64Op.Orn => a.Bits | ~b.Bits, _ => a.Bits ^ ~b.Bits,
                        })), op.Is64)); break;
                case A64Op.Csel or A64Op.Csinc or A64Op.Csinv or A64Op.Csneg:
                {
                    RegistryValue? alternative = Width(right, op.Is64);
                    alternative = op.Op switch
                    {
                        A64Op.Csinc => Add(alternative, RegistryValue.Constant(1), false, op.Is64),
                        A64Op.Csinv => Width(ConstantMap(alternative, value => ~value), op.Is64),
                        A64Op.Csneg => Width(ConstantMap(alternative, value => unchecked(0UL - value)), op.Is64),
                        _ => alternative,
                    };
                    Write(op.Rd, op.Cond >= 14 ? Width(left, op.Is64)
                        : RegistryValue.Join(Width(left, op.Is64), alternative));
                    break;
                }
                case A64Op.Ubfm or A64Op.Sbfm:
                {
                    // The common LSL/LSR/ASR/extension aliases suffice for constant address
                    // arithmetic. Any other bitfield form remains unknown, including a sliced
                    // incoming pointer later presented as a full object address.
                    int width = op.Is64 ? 64 : 32;
                    RegistryValue? value = null;
                    if (op.Imm2 == width - 1)
                        value = Shift(left, op.Op == A64Op.Sbfm ? A64Shift.Asr : A64Shift.Lsr, (int)op.Imm, op.Is64);
                    else if (op.Op == A64Op.Ubfm && op.Imm > op.Imm2)
                        value = Width(ConstantMap(Width(left, op.Is64), raw =>
                            (raw & ((1UL << ((int)op.Imm2 + 1)) - 1)) << (width - (int)op.Imm)), op.Is64);
                    else if (op.Imm == 0)
                    {
                        int used = (int)op.Imm2 + 1;
                        value = ConstantMap(Width(left, op.Is64), raw =>
                        {
                            ulong bits = raw & ((1UL << used) - 1);
                            if (op.Op == A64Op.Sbfm && (bits & (1UL << (used - 1))) != 0)
                                bits |= ulong.MaxValue << used;
                            return op.Is64 ? bits : (uint)bits;
                        });
                    }
                    Write(op.Rd, value); break;
                }
                case A64Op.Ldr or A64Op.Ldp:
                {
                    bool pair = op.Op == A64Op.Ldp;
                    if (!op.Vector && !op.Signed && op.Size == 8 && op.Mode == A64Mode.Offset)
                    {
                        RegistryValue? PointerAt(long offset) => Map(left, t =>
                        {
                            if (t.Parameter >= 0) return null;
                            ulong at = unchecked(t.Bits + (ulong)offset);
                            return image.TryReadOnlyRelativePointer(at, out ulong value, out _)
                                ? new(-1, value) : null;
                        });
                        Write(op.Rd, PointerAt(op.Imm));
                        if (pair) Write(op.Ra, PointerAt(op.Imm + 8));
                    }
                    if (op.Mode is A64Mode.PreIndex or A64Mode.PostIndex)
                    {
                        if (!op.Vector && (op.Rn == op.Rd || pair && op.Rn == op.Ra)) return false;
                        Write(op.Rn, Add(left, RegistryValue.Constant(unchecked((ulong)op.Imm)), false, true));
                    }
                    break;
                }
                case A64Op.Str or A64Op.Stp:
                    if (op.Mode is A64Mode.PreIndex or A64Mode.PostIndex)
                        Write(op.Rn, Add(left, RegistryValue.Constant(unchecked((ulong)op.Imm)), false, true));
                    break;
                case A64Op.LdrLit:
                    if (!op.Vector && !op.Signed && op.Size == 8 &&
                        image.TryReadOnlyRelativePointer(op.Target, out ulong literal, out _))
                        Write(op.Rd, RegistryValue.Constant(literal));
                    break;
                case A64Op.Ld1Lane or A64Op.Ld1R or A64Op.St1Lane:
                    if (op.Mode == A64Mode.PostIndex) Write(op.Rn, null);
                    break;
            }
            // Calls retain x19..x29 only. UnityCoreWrites applies the actual caller-saved mask
            // (x0..x18 and x30); no previous x0 value is mistaken for a constructor return.
            output[A64Instruction.Zr] = RegistryValue.Constant(0);
            output[A64Instruction.Sp] = null;
            return true;
        }
    }
}
