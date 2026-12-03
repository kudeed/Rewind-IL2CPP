using System.Numerics;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;

internal static partial class Program
{
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static readonly Dictionary<string, Action> Groups = new()
    {
        ["original-opcodes"] = OriginalOpcodes, ["bit-select"] = BitSelect,
        ["variable-shifts"] = VariableShifts, ["float-predicates"] = FloatPredicates,
        ["float-rounding"] = FloatRounding, ["integer-accumulate"] = IntegerAccumulate,
        ["widen-narrow"] = WidenNarrow, ["shift-accumulate"] = ShiftAccumulate,
        ["fixed-conversion"] = FixedConversion, ["count-reduction"] = CountReduction,
        ["reject"] = RejectedEncodings,
    };

    private static int Main(string[] args)
    {
        string? report = null;
        var selected = new HashSet<string>(Groups.Keys);
        for (int i = 0; i < args.Length; i++)
            if (args[i] == "--groups" && i + 1 < args.Length) selected = args[++i].Split(',').ToHashSet();
            else if (args[i] == "--report" && i + 1 < args.Length) report = args[++i];
            else throw new ArgumentException("Usage: vector delta tests [--groups comma,separated,names] [--report file.json]");
        if (selected.Count == 0 || selected.Any(g => !Groups.ContainsKey(g))) throw new ArgumentException("Unknown/empty group selection.");
        foreach (var (name, body) in Groups)
            if (selected.Contains(name))
                try { body(); passed.Add(name); }
                catch (Exception e) { failed.Add(name + ": " + e.Message); Console.Error.WriteLine(e); }
        var result = new
        {
            suite = "arm64-vector-r26-delta", assertions, passed, failed,
            analysis_binary_sha256 = Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(typeof(A64Lifter).Assembly.Location))),
            scope = "Only new vector delta groups; no R19 numeric or R22 REV64 suite, native recovery, Unity or full export."
        };
        string json = JsonSerializer.Serialize(result, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json);
        if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }

    private static void Check(bool condition, string label)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(label);
    }

    private static int Size(int bytes) => bytes switch { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => throw new ArgumentException() };
    private static uint Same(bool unsigned, int opcode, int bytes, bool q, int rd = 0, int rn = 1, int rm = 2, bool scalar = false) =>
        (scalar ? 0x5E200400U : 0x0E200400U) | (unsigned ? 1U << 29 : 0) | (q ? 1U << 30 : 0) |
        ((uint)Size(bytes) << 22) | ((uint)opcode << 11) | ((uint)rm << 16) | ((uint)rn << 5) | (uint)rd;
    private static uint Misc(bool unsigned, int opcode, int size, bool q, int rd = 0, int rn = 1, bool scalar = false) =>
        (scalar ? 0x5E200800U : 0x0E200800U) | (unsigned ? 1U << 29 : 0) | (q ? 1U << 30 : 0) |
        ((uint)size << 22) | ((uint)opcode << 12) | ((uint)rn << 5) | (uint)rd;
    private static uint Shift(bool unsigned, int opcode, int bytes, int amount, bool q, int rd = 0, int rn = 1) =>
        0x0F000400U | (unsigned ? 1U << 29 : 0) | (q ? 1U << 30 : 0) |
        ((uint)(bytes * 16 - amount) << 16) | ((uint)opcode << 11) | ((uint)rn << 5) | (uint)rd;
    private static uint LongSum(bool unsigned, int bytes, bool q, int rd = 0, int rn = 1) =>
        0x0E303800U | (unsigned ? 1U << 29 : 0) | (q ? 1U << 30 : 0) |
        ((uint)Size(bytes) << 22) | ((uint)rn << 5) | (uint)rd;
    private static ulong Wrap(BigInteger value, int bits) => (ulong)(value & ((BigInteger.One << bits) - 1));
    private static byte[] Pattern(int seed) => Enumerable.Range(0, 16).Select(k => (byte)(seed + 37 * k)).ToArray();

    private static void OriginalOpcodes()
    {
        string[] rows = File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, "NativeWords.tsv"));
        Check(rows.Length == 84, "all 84 de-duplicated original opcode words are present");
        foreach (string row in rows)
        {
            string[] c = row.Split('\t'); uint word = Convert.ToUInt32(c[0][2..], 16);
            A64Instruction i = A64Decoder.Decode(word, 0x1000);
            bool floor = c[1] == "FRintM";
            Check(i.Op == A64Op.VecOp && (VecKind)i.Imm == (floor ? VecKind.FRint : Enum.Parse<VecKind>(c[1])), c[0] + " family agrees with independent Capstone disassembly");
            Check(i.ElemSize == int.Parse(c[2]) && i.Amount == (floor ? (int)A64Rounding.MinusInfinity : int.Parse(c[3])), c[0] + " arrangement/shift amount");
            Check(i.Rd == int.Parse(c[4]) && i.Rn == int.Parse(c[5]) && (int.Parse(c[6]) < 0 || i.Rm == int.Parse(c[6])), c[0] + " actual source/destination registers");
            var f = new Fixture(); f.Execute(word);
            Check(f.Function.Problems.Count == 0 && f.Lifter.UnsupportedCounts.Count == 0, c[0] + " actual word reaches supported lifter");
        }
    }

    private static void BitSelect()
    {
        foreach (int operation in new[] { 1, 2, 3 }) // BSL, BIT, BIF
        foreach (bool q in new[] { false, true })
        foreach (var (d, n, m) in new[] { (0, 1, 2), (1, 1, 2), (2, 1, 2), (31, 31, 31), (30, 31, 29) })
        {
            var f = new Fixture(); var initial = new Dictionary<int, byte[]>();
            foreach (int r in new[] { d, n, m }.Distinct()) { initial[r] = Pattern(19 + r * 13); f.Bytes(r, initial[r]); }
            var expected = new byte[16];
            // Per-bit selection oracle, independent of the IR's AND/OR formulas.
            for (int bit = 0; bit < (q ? 128 : 64); bit++)
            {
                int k = bit / 8, b = bit % 8;
                bool D = ((initial[d][k] >> b) & 1) != 0, N = ((initial[n][k] >> b) & 1) != 0, M = ((initial[m][k] >> b) & 1) != 0;
                bool chosen = operation == 1 ? (D ? N : M) : operation == 2 ? (M ? N : D) : (M ? D : N);
                if (chosen) expected[k] |= (byte)(1 << b);
            }
            f.Execute(Same(true, 3, 1 << operation, q, d, n, m));
            Result(f, d, expected, $"bit-select {operation} Q={q} aliases={d}/{n}/{m}");
        }
    }

    private static void VariableShifts()
    {
        foreach (bool unsigned in new[] { false, true })
        foreach (int bytes in new[] { 1, 2, 4, 8 })
        foreach (bool q in new[] { false, true })
        {
            if (bytes == 8 && !q) continue;
            int bits = bytes * 8, count = (q ? 16 : 8) / bytes;
            foreach (int shift in new[] { 0, 1, bits - 1, bits, bits + 1, 127, -1, 1 - bits, -bits, -bits - 1, -128, 257, 511 })
            foreach (bool alias in new[] { false, true })
            {
                var f = new Fixture(); int rd = alias ? 1 : 0;
                ulong[] a = Enumerable.Range(0, 16 / bytes).Select(k => (Mask(bits) - (ulong)(17 * k)) & Mask(bits)).ToArray();
                ulong[] b = Enumerable.Repeat(unchecked((ulong)shift) & Mask(bits), 16 / bytes).ToArray();
                f.Vector(1, bytes, a); f.Vector(2, bytes, b); f.Poison(0);
                var expected = new ulong[count];
                int amount = unchecked((sbyte)shift);
                for (int k = 0; k < count; k++)
                {
                    BigInteger value = unsigned ? new BigInteger(a[k]) : new BigInteger(Signed(a[k], bits));
                    expected[k] = Wrap(amount >= 0 ? value << amount : value >> -amount, bits);
                }
                f.Execute(Same(unsigned, 8, bytes, q, rd));
                Result(f, rd, Pack(bytes, expected), $"variable shift u={unsigned} {bits}-bit Q={q} amount={shift} alias={alias}");
            }
        }
        // Scalar D shares the register shift semantics and clears the remaining 64 bits.
        var scalar = new Fixture(); scalar.Vector(1, 8, [0x8000000000000000UL, 0xDEADBEEF]); scalar.Vector(2, 8, [unchecked((ulong)-64L), 0]);
        scalar.Execute(Same(false, 8, 8, true, scalar: true));
        Result(scalar, 0, Pack(8, ulong.MaxValue), "scalar SSHL signed full-width right shift");
    }

    private static void FloatPredicates()
    {
        double[] values = [0.0, -0.0, 1.25, -2.5, double.PositiveInfinity, double.NegativeInfinity, double.NaN];
        foreach (int bytes in new[] { 4, 8 })
        foreach (bool q in new[] { false, true })
        foreach (bool scalar in new[] { false, true })
        {
            if (scalar && !q || !scalar && bytes == 8 && !q) continue;
            int count = scalar ? 1 : (q ? 16 : 8) / bytes;
            foreach (int operation in new[] { 0, 1, 2, 3, 4, 5 }) // EQ/GE/GT/LE zero; absolute GE/GT
            foreach (int offset in Enumerable.Range(0, values.Length))
            {
                var f = new Fixture(); int rd = offset % 2 == 0 ? 1 : 0;
                double[] a = Enumerable.Range(0, 16 / bytes).Select(k => values[(offset + k) % values.Length]).ToArray();
                double[] b = Enumerable.Range(0, 16 / bytes).Select(k => values[(offset + k + 2) % values.Length]).ToArray();
                f.Vector(1, bytes, a.Select(x => FBits(x, bytes)).ToArray()); f.Vector(2, bytes, b.Select(x => FBits(x, bytes)).ToArray());
                ulong[] expected = new ulong[count];
                for (int k = 0; k < count; k++)
                {
                    bool yes = operation switch { 0 => a[k] == 0, 1 => a[k] >= 0, 2 => a[k] > 0, 3 => a[k] <= 0,
                        4 => Math.Abs(a[k]) >= Math.Abs(b[k]), _ => Math.Abs(a[k]) > Math.Abs(b[k]) };
                    expected[k] = yes ? Mask(bytes * 8) : 0;
                }
                uint word = operation >= 4
                    ? Same(true, 29, 1 << ((operation == 5 ? 2 : 0) + (bytes == 8 ? 1 : 0)), q, rd, scalar: scalar)
                    : Misc(operation is 1 or 3, operation is 0 or 3 ? 13 : 12, 2 + (bytes == 8 ? 1 : 0), q, rd, scalar: scalar);
                f.Execute(word);
                Result(f, rd, Pack(bytes, expected), $"float predicate {operation} bytes={bytes} Q={q} scalar={scalar} offset={offset}");
            }
        }
    }

    private static void FloatRounding()
    {
        double[] values = [-3.75, 2.5, -0.0, 0.0, double.PositiveInfinity, double.NegativeInfinity, double.NaN];
        foreach (int bytes in new[] { 4, 8 })
        foreach (bool q in new[] { false, true })
        {
            if (bytes == 8 && !q) continue;
            int count = (q ? 16 : 8) / bytes;
            for (int offset = 0; offset < values.Length; offset++)
            {
                var f = new Fixture();
                double[] input = Enumerable.Range(0, 16 / bytes).Select(k => values[(offset + k) % values.Length]).ToArray();
                f.Vector(31, bytes, input.Select(x => FBits(x, bytes)).ToArray());
                f.Execute(Misc(false, 25, bytes == 8 ? 1 : 0, q, 31, 31));
                Result(f, 31, Pack(bytes, input.Take(count).Select(x => FBits(Math.Floor(x), bytes)).ToArray()), $"FRINTM {bytes} Q={q} offset={offset}");
            }
        }
    }

    private static void IntegerAccumulate()
    {
        foreach (bool subtract in new[] { false, true })
        foreach (int bytes in new[] { 1, 2, 4 })
        foreach (bool q in new[] { false, true })
        foreach (int rd in new[] { 0, 1, 2 })
        {
            var f = new Fixture(); var input = new[] { Pattern(7), Pattern(73), Pattern(198) };
            for (int r = 0; r < 3; r++) f.Bytes(r, input[r]);
            ulong[] a = Elements(input[1], bytes), b = Elements(input[2], bytes), d = Elements(input[rd], bytes);
            var expected = new ulong[(q ? 16 : 8) / bytes];
            for (int k = 0; k < expected.Length; k++)
            {
                BigInteger product = new BigInteger(a[k]) * b[k];
                expected[k] = Wrap(subtract ? d[k] - product : d[k] + product, bytes * 8);
            }
            f.Execute(Same(subtract, 18, bytes, q, rd));
            Result(f, rd, Pack(bytes, expected), $"integer multiply accumulate sub={subtract} bytes={bytes} Q={q} rd={rd}");
        }
    }

    private static void WidenNarrow()
    {
        foreach (int bytes in new[] { 1, 2, 4 })
        foreach (bool q in new[] { false, true })
        foreach (bool alias in new[] { false, true })
        {
            int rd = alias ? 1 : 0; byte[] source = Pattern(195);
            var f = new Fixture(); f.Bytes(1, source); f.Bytes(0, Pattern(17));
            ulong[] values = Elements(source, bytes); int n = 8 / bytes;
            f.Execute(Misc(true, 19, Size(bytes), q, rd));
            Result(f, rd, Pack(bytes * 2, values.Skip(q ? n : 0).Take(n).Select(x => x << (bytes * 8)).ToArray()), $"SHLL bytes={bytes} high={q} alias={alias}");
            foreach (int amount in new[] { 1, bytes * 8 })
            {
                var narrow = new Fixture(); byte[] destination = alias ? source : Pattern(17);
                narrow.Bytes(1, source); if (!alias) narrow.Bytes(0, destination);
                ulong[] wide = Elements(source, bytes * 2);
                byte[] narrowed = Pack(bytes, wide.Select(x => (x >> amount) & Mask(bytes * 8)).ToArray());
                byte[] expected = new byte[16];
                if (q) { Array.Copy(destination, expected, 8); Array.Copy(narrowed, 0, expected, 8, 8); }
                else Array.Copy(narrowed, expected, 8);
                narrow.Execute(Shift(false, 16, bytes, amount, q, rd));
                Result(narrow, rd, expected, $"SHRN bytes={bytes} amount={amount} high={q} alias={alias}");
            }
        }
    }

    private static void ShiftAccumulate()
    {
        foreach (bool unsigned in new[] { false, true })
        foreach (int bytes in new[] { 1, 2, 4, 8 })
        foreach (bool q in new[] { false, true })
        {
            if (bytes == 8 && !q) continue;
            foreach (int amount in new[] { 1, bytes * 8 })
            foreach (bool alias in new[] { false, true })
            {
                var f = new Fixture(); byte[] source = Pattern(241), destination = alias ? source : Pattern(113); int rd = alias ? 1 : 0;
                f.Bytes(1, source); if (!alias) f.Bytes(0, destination);
                ulong[] a = Elements(source, bytes), d = Elements(destination, bytes); int count = (q ? 16 : 8) / bytes;
                ulong[] expected = Enumerable.Range(0, count).Select(k =>
                {
                    BigInteger value = unsigned ? new BigInteger(a[k]) : new BigInteger(Signed(a[k], bytes * 8));
                    return Wrap(d[k] + (value >> amount), bytes * 8);
                }).ToArray();
                f.Execute(Shift(unsigned, 2, bytes, amount, q, rd));
                Result(f, rd, Pack(bytes, expected), $"shift accumulate u={unsigned} bytes={bytes} amount={amount} Q={q} alias={alias}");
            }
        }
    }

    // Decode the IEEE significand as an exact integer times a power of two, then truncate and clamp.
    // This oracle does not perform the lifter's floating multiplication or threshold comparisons.
    private static ulong FixedOracle(ulong raw, int bytes, int fbits, bool unsigned)
    {
        int mantissaBits = bytes == 4 ? 23 : 52, exponentBits = bytes == 4 ? 8 : 11, bias = bytes == 4 ? 127 : 1023;
        ulong mantissa = raw & ((1UL << mantissaBits) - 1), exponent = (raw >> mantissaBits) & ((1UL << exponentBits) - 1);
        bool negative = (raw & (1UL << (bytes * 8 - 1))) != 0;
        BigInteger lo = unsigned ? 0 : -(BigInteger.One << (bytes * 8 - 1));
        BigInteger hi = (BigInteger.One << (unsigned ? bytes * 8 : bytes * 8 - 1)) - 1;
        if (exponent == (1UL << exponentBits) - 1) return mantissa != 0 ? 0 : Wrap(negative ? lo : hi, bytes * 8);
        BigInteger significant = mantissa;
        int power;
        if (exponent == 0) power = 1 - bias - mantissaBits + fbits;
        else { significant += BigInteger.One << mantissaBits; power = (int)exponent - bias - mantissaBits + fbits; }
        BigInteger integer = power >= 0 ? significant << power : significant >> -power;
        if (negative) integer = -integer;
        return Wrap(BigInteger.Clamp(integer, lo, hi), bytes * 8);
    }

    private static void FixedConversion()
    {
        foreach (bool unsigned in new[] { false, true })
        foreach (int bytes in new[] { 4, 8 })
        foreach (bool q in new[] { false, true })
        {
            if (bytes == 8 && !q) continue;
            foreach (int fbits in new[] { 1, 10, bytes * 8 })
            {
                double limit = Math.ScaleB(1.0, (unsigned ? bytes * 8 : bytes * 8 - 1) - fbits);
                double[] samples = [0, -0.0, 1.125, -2.875, limit, -limit, limit * 2, double.PositiveInfinity, double.NegativeInfinity, double.NaN];
                ulong[] raw = samples.Select(x => FBits(x, bytes)).Concat(new ulong[] { 1, 1UL << (bytes * 8 - 1) | 1 }).ToArray();
                for (int offset = 0; offset < raw.Length; offset++)
                {
                    var f = new Fixture(); ulong[] input = Enumerable.Range(0, 16 / bytes).Select(k => raw[(offset + k) % raw.Length]).ToArray();
                    f.Vector(7, bytes, input); f.Execute(Shift(unsigned, 31, bytes, fbits, q, 7, 7));
                    ulong[] expected = input.Take((q ? 16 : 8) / bytes).Select(x => FixedOracle(x, bytes, fbits, unsigned)).ToArray();
                    Result(f, 7, Pack(bytes, expected), $"fixed FCVT u={unsigned} bytes={bytes} fbits={fbits} Q={q} offset={offset}");
                }
            }
        }
    }

    private static void CountReduction()
    {
        foreach (bool q in new[] { false, true })
        {
            var f = new Fixture(); byte[] input = [0, 1, 2, 3, 15, 16, 127, 128, 170, 85, 254, 255, 64, 32, 8, 4];
            f.Bytes(31, input); f.Execute(Misc(false, 5, 0, q, 31, 31));
            byte[] expected = new byte[16];
            for (int k = 0; k < (q ? 16 : 8); k++) expected[k] = (byte)BitOperations.PopCount((uint)input[k]);
            Result(f, 31, expected, "CNT all byte bit-count patterns Q=" + q);
            f.Execute(LongSum(true, 1, q, 31, 31));
            Result(f, 31, Pack(2, (ulong)expected.Sum(x => x)), "real CNT/UADDLV composition Q=" + q);
        }
        foreach (bool unsigned in new[] { false, true })
        foreach (int bytes in new[] { 1, 2, 4 })
        foreach (bool q in new[] { false, true })
        {
            if (bytes == 4 && !q) continue;
            var f = new Fixture(); byte[] input = Pattern(213); f.Bytes(1, input);
            BigInteger sum = 0;
            foreach (ulong value in Elements(input, bytes).Take((q ? 16 : 8) / bytes)) sum += unsigned ? new BigInteger(value) : new BigInteger(Signed(value, bytes * 8));
            f.Execute(LongSum(unsigned, bytes, q, 1, 1));
            Result(f, 1, Pack(bytes * 2, Wrap(sum, bytes * 16)), $"long reduction u={unsigned} bytes={bytes} Q={q}");
        }
    }

    private static void RejectedEncodings()
    {
        var words = new (uint Word, VecKind Forbidden, string Name)[]
        {
            (Same(true, 3, 8, true, scalar: true), VecKind.Bif, "scalar BIF is reserved"),
            (Same(false, 18, 8, true), VecKind.Mla, "64-bit element MLA is reserved"),
            (Same(true, 8, 8, false), VecKind.Ushl, "one-D vector USHL is reserved"),
            (Misc(false, 25, 0, true, scalar: true), VecKind.FRintM, "not an ASIMD scalar FRINTM encoding"),
            (Misc(true, 19, 3, true), VecKind.Ushll, "SHLL cannot widen D elements"),
            (Shift(false, 16, 8, 1, true), VecKind.Shrn, "SHRN cannot narrow 128-bit elements"),
            (Shift(false, 31, 2, 1, true), VecKind.FCvtzsFixed, "FP16 fixed conversion is not supported"),
            (Shift(false, 31, 8, 1, false), VecKind.FCvtzsFixed, "one-D vector fixed conversion is reserved"),
            (LongSum(true, 4, false), VecKind.UAddLongV, "UADDLV .2S is reserved"),
            (LongSum(false, 8, true), VecKind.SAddLongV, "SADDLV D input is reserved"),
        };
        foreach (var (word, forbidden, name) in words)
        {
            A64Instruction i = A64Decoder.Decode(word, 0x1000);
            Check(i.Op != A64Op.VecOp || (VecKind)i.Imm != forbidden, name);
        }
    }
}
