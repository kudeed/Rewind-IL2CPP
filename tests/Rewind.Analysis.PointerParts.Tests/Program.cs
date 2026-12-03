using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class Program
{
    static partial void RegisterPointerBaseGroups(Dictionary<string, Action> groups);
    private static int Main(string[] args)
    {
        var groups = new Dictionary<string, Action>
        {
            ["pointer-scalar-fields"] = ScalarFields, ["pointer-word-ranges"] = WordRanges,
            ["pointer-address-width"] = AddressWidth, ["pointer-single-access"] = SingleAccess,
            ["pointer-layout-reject"] = LayoutReject,
        };
        RegisterPointerBaseGroups(groups);
        string? report = null, journal = null;
        var selected = new HashSet<string>();
        for (int i = 0; i < args.Length; i++)
            if (args[i] == "--group" && i + 1 < args.Length) selected.UnionWith(args[++i].Split(',', StringSplitOptions.RemoveEmptyEntries));
            else if (args[i] == "--journal" && i + 1 < args.Length) journal = args[++i];
            else if (args[i] == "--report" && i + 1 < args.Length) report = args[++i];
            else throw new ArgumentException("Usage: pointer parts --group name[,name] [--journal file.jsonl] [--report file.json]");
        if (selected.Count == 0 || selected.Any(g => !groups.ContainsKey(g))) throw new ArgumentException("Choose known new pointer groups.");
        var results = new List<object>(); int failures = 0;
        foreach (var (name, run) in groups)
        {
            if (!selected.Contains(name)) continue;
            int before = assertions; string? error = null;
            try { run(); } catch (Exception e) { error = e.ToString(); failures++; }
            var result = new { group = name, passed = error == null, assertions = assertions - before, error };
            results.Add(result);
            if (journal != null) File.AppendAllText(journal, JsonSerializer.Serialize(result) + Environment.NewLine);
        }
        string json = JsonSerializer.Serialize(new
        {
            suite = "pointer-parts-r28-delta", assertions, failures, groups = results,
            analysis_binary_sha256 = Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(typeof(HirBuilder).Assembly.Location)))
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failures == 0 ? 0 : 1;
    }

    private static HExpr Loaded(object sem) => (HExpr)sem.GetType().GetField("Expr", All)!.GetValue(sem)!;
    private static HExpr Located(object place) => (HExpr)place.GetType().GetProperty("Location", All)!.GetValue(place)!;
    private static Node Address(Fixture f, Node pointer, Node index, long scale, long offset) =>
        f.Ir.Add(f.Ir.Add(pointer, f.Ir.Mul(index, f.Ir.Const(VT.I64, scale))), f.Ir.Const(VT.I64, offset));
    private static TypeSig Triple(Fixture f, TypeSig scalar) => f.Struct("Triple", 12, (0, scalar), (4, scalar), (8, scalar));

    // The oracle models the actual bytes of a native access. Field address calculation never reads the
    // containing struct: this is the same distinction the emitter makes with ldflda/ldfld versus ldobj.
    private sealed class Memory(Fixture fixture, ulong start, int length)
    {
        public readonly byte[] Bytes = Enumerable.Range(0, length).Select(i => (byte)(i * 37 + 73)).ToArray();
        public readonly Dictionary<int, ulong> Arguments = [];
        public readonly Dictionary<HVar, ulong> Locals = [];
        public readonly List<(bool Write, ulong Address, int Size)> Accesses = [];
        public readonly Dictionary<MethodDef, Func<ulong>> Calls = [];
        private int Width(TypeSig type) => fixture.Layouts.SizeOf(type).Size;
        private static ulong Mask(int size) => size >= 8 ? ulong.MaxValue : (1UL << (size * 8)) - 1;
        private ulong Read(ulong address, int size)
        {
            if (address < start || address - start > (ulong)(Bytes.Length - size)) throw new InvalidOperationException("Recovered access touched bytes outside the native access buffer");
            Accesses.Add((false, address, size)); ulong value = 0;
            for (int i = 0; i < size; i++) value |= (ulong)Bytes[(int)(address - start) + i] << (8 * i);
            return value;
        }
        private void Write(ulong address, int size, ulong value)
        {
            if (address < start || address - start > (ulong)(Bytes.Length - size)) throw new InvalidOperationException("Recovered write touched bytes outside the native access buffer");
            Accesses.Add((true, address, size));
            for (int i = 0; i < size; i++) Bytes[(int)(address - start) + i] = (byte)(value >> (8 * i));
        }
        public ulong Location(HExpr e) => e switch
        {
            HDeref d => Eval(d.Pointer),
            HField f => unchecked(Location(f.Object!) + (ulong)fixture.Slots[f.Field].Offset),
            _ => throw new InvalidOperationException("Unexpected memory location: " + e.GetType().Name)
        };
        public ulong Eval(HExpr e)
        {
            switch (e)
            {
                case HArg a: return Arguments[a.Index];
                case HLocal l: return Locals[l.Variable];
                case HConst { Value: float floatValue }: return (uint)BitConverter.SingleToInt32Bits(floatValue);
                case HConst { Value: double doubleValue }: return (ulong)BitConverter.DoubleToInt64Bits(doubleValue);
                case HConst c: return unchecked((ulong)Convert.ToInt64(c.Value));
                case HCall c: return Calls[c.Method]();
                case HField or HDeref: return Read(Location(e), Width(e.Type!));
                case HConv c:
                {
                    ulong value = Eval(c.Operand);
                    return c.Kind switch
                    {
                        HConvKind.I1 => unchecked((ulong)(sbyte)value), HConvKind.U1 => (byte)value,
                        HConvKind.I2 => unchecked((ulong)(short)value), HConvKind.U2 => (ushort)value,
                        HConvKind.I4 => unchecked((ulong)(int)value), HConvKind.U4 => (uint)value,
                        HConvKind.I8 when c.Operand.Type is PrimitiveSig { Element: Il2CppTypeEnum.I4 } => unchecked((ulong)(long)(int)value),
                        HConvKind.U8 when Width(c.Operand.Type!) < 8 => value & Mask(Width(c.Operand.Type!)),
                        HConvKind.I or HConvKind.U or HConvKind.I8 or HConvKind.U8 => value,
                        _ => throw new InvalidOperationException("Unexpected conversion " + c.Kind)
                    };
                }
                case HBinary b:
                {
                    ulong left = Eval(b.Left), right = Eval(b.Right);
                    ulong value = b.Op switch
                    {
                        HBinaryOp.Add => unchecked(left + right), HBinaryOp.Sub => unchecked(left - right),
                        HBinaryOp.Mul => unchecked(left * right), HBinaryOp.Or => left | right, HBinaryOp.And => left & right,
                        HBinaryOp.Shl => left << (int)(right & 63), HBinaryOp.ShrUn => left >> (int)(right & 63),
                        _ => throw new InvalidOperationException("Unexpected arithmetic " + b.Op)
                    };
                    return value & Mask(Width(b.Type!));
                }
                default: throw new InvalidOperationException("Unexpected HIR expression " + e.GetType().Name);
            }
        }
        public void Run()
        {
            foreach (HStmt s in fixture.Block.Statements)
            {
                if (s is not HAssign a) throw new InvalidOperationException("Unexpected pointer access effect");
                if (a.Target is HLocal local) Locals[local.Variable] = Eval(a.Value);
                else
                {
                    ulong address = Location(a.Target); ulong value = Eval(a.Value);
                    Write(address, Width(a.Target.Type!), value);
                }
            }
        }
        public void OneAccess(bool write, ulong address, int width, string label) =>
            Check(Accesses.Count == 1 && Accesses[0] == (write, address, width), label + " retains exactly one native-width access");
    }

    private static void ScalarFields()
    {
        foreach (bool floating in new[] { false, true })
        foreach (int offset in new[] { 0, 4, 8 })
        foreach (uint bits in new uint[] { 0, 0x80000000, 0x7FC12345, 0xFFFFFFFF })
        {
            var f = new Fixture(); TypeSig scalar = floating ? f.Float : f.Int, triple = Triple(f, scalar);
            Node pointer = f.Argument(0, f.Sigs.Pointer(triple)), index = f.Argument(1, f.Long);
            Node address = Address(f, pointer, index, 12, offset);
            HExpr target = Located(f.Resolve(address, 4));
            Check(target is HField && target.Type!.Key == scalar.Key, "a partial triple access names only its exact scalar field");
            Node store = f.Ir.Raw(Op.Store, VT.None, address, f.Ir.Const(VT.I32, (long)bits)); f.Write(store);
            var memory = new Memory(f, 0x1000, 40); memory.Arguments[0] = 0x1000; memory.Arguments[1] = 1;
            byte[] expected = memory.Bytes.ToArray();
            for (int i = 0; i < 4; i++) expected[12 + offset + i] = (byte)(bits >> (8 * i));
            memory.Run(); memory.OneAccess(true, (ulong)(0x100C + offset), 4, "triple scalar store");
            Check(memory.Bytes.SequenceEqual(expected), "scalar store preserves bits and every neighboring field");
            Check(f.Method.Problems.Count == 0, "scalar store does not request whole-struct reconstruction");

            Node load = f.Ir.Raw(Op.Load, VT.I32, address); HExpr read = Loaded(f.Read(load));
            memory.Accesses.Clear(); Check((uint)memory.Eval(read) == bits, "scalar load keeps the original bits, including float NaN payloads");
            memory.OneAccess(false, (ulong)(0x100C + offset), 4, "triple scalar load");
        }
    }

    private static void WordRanges()
    {
        // ShapeMesh has a 64-byte transform, a 24-byte bounds value and three ints: the actual 100-byte
        // stride and observed 4/8-byte accesses are retained. The fixture type names are intentionally neutral.
        foreach (var (stride, offset, size) in new[] {
            (12, 0, 8), (12, 4, 8), (12, 8, 8), (12, 2, 2), (12, 3, 1),
            (100, 0, 8), (100, 8, 8), (100, 16, 8), (100, 24, 8), (100, 32, 8), (100, 40, 8),
            (100, 48, 8), (100, 56, 8), (100, 64, 8), (100, 72, 4), (100, 76, 8),
            (100, 84, 4), (100, 88, 4), (100, 92, 4), (100, 96, 4) })
        {
            var f = new Fixture();
            TypeSig type = f.Struct("Record", stride, Enumerable.Range(0, stride / 4).Select(i => (i * 4, (TypeSig)f.Int)).ToArray());
            Node pointer = f.Argument(0, f.Sigs.Pointer(type)), index = f.Argument(1, f.Long);
            Node address = Address(f, pointer, index, stride, offset);
            long bits = unchecked((long)0x7FC1234580000000UL); VT width = VTExtensions.IntOfBytes(size);
            f.Write(f.Ir.Raw(Op.Store, VT.None, address, f.Ir.Const(width, bits)));
            ulong exact = (ulong)(0x2000 + stride + offset);
            var memory = new Memory(f, exact, size); memory.Arguments[0] = 0x2000; memory.Arguments[1] = 1;
            memory.Run(); memory.OneAccess(true, exact, size, "word and boundary store");
            Check(memory.Bytes.SequenceEqual(Enumerable.Range(0, size).Select(i => (byte)((ulong)bits >> (8 * i)))), "word bytes are neither expanded to the record nor split/reordered");
            memory.Accesses.Clear(); Node load = f.Ir.Raw(Op.Load, width, address);
            HExpr read = Loaded(f.Read(load)); memory.Eval(read); memory.OneAccess(false, exact, size, "word and boundary load");
            Check(f.Method.Problems.Count == 0, "word range has no struct_from_bits diagnostic");
        }
        var padded = new Fixture(); TypeSig paddingType = padded.Struct("Padding", 16, (0, padded.Int), (8, padded.Long));
        Node p = padded.Argument(0, padded.Sigs.Pointer(paddingType));
        Node paddingAddress = padded.Ir.Add(p, padded.Ir.Const(VT.I64, 4));
        HExpr paddingRead = Loaded(padded.Read(padded.Ir.Raw(Op.Load, VT.I32, paddingAddress)));
        var bytes = new Memory(padded, 0x3004, 4); bytes.Arguments[0] = 0x3000; bytes.Eval(paddingRead);
        bytes.OneAccess(false, 0x3004, 4, "explicit unsafe padding read is retained");
    }

    private static void AddressWidth()
    {
        foreach (var (indexValue, scale, offset) in new (long, long, long)[] {
            (0, 12, 4), (-1, 12, 8), (0x100000003, 12, 4), (2, 12, 0x100000004),
            (2, 12, -4), (0x100000001, 4, 1) })
        {
            var f = new Fixture(); TypeSig triple = Triple(f, f.Int);
            Node pointer = f.Argument(0, f.Sigs.Pointer(triple)), index = f.Argument(1, f.Long);
            Node address = Address(f, pointer, index, scale, offset);
            HExpr read = Loaded(f.Read(f.Ir.Raw(Op.Load, VT.I32, address)));
            ulong baseAddress = 0x10000000000UL, expected = unchecked(baseAddress + (ulong)indexValue * (ulong)scale + (ulong)offset);
            var memory = new Memory(f, expected, 4); memory.Arguments[0] = baseAddress; memory.Arguments[1] = unchecked((ulong)indexValue);
            memory.Eval(read); memory.OneAccess(false, expected, 4, "native-width positive/negative index and displacement");
        }
    }

    private static void SingleAccess()
    {
        foreach (int size in new[] { 4, 8 })
        foreach (bool write in new[] { false, true })
        {
            var f = new Fixture(); TypeSig triple = Triple(f, f.Int), pointerType = f.Sigs.Pointer(triple);
            Node pointer = f.Argument(0, pointerType);
            var call = new MethodDef { Name = "NextPointer", DeclaringType = f.Method.Method.DeclaringType, ReturnType = pointerType };
            f.Meanings[pointer] = f.Meaning(new HCall { Method = call, Type = pointerType });
            Node address = f.Ir.Add(pointer, f.Ir.Const(VT.I64, 4));
            var memory = new Memory(f, 0x4004, size); int called = 0;
            memory.Calls[call] = () => ++called == 1 ? 0x4000UL : 0x9000UL;
            if (write)
            {
                f.Write(f.Ir.Raw(Op.Store, VT.None, address, f.Ir.Const(VTExtensions.IntOfBytes(size), 0x12345678)));
                memory.Run();
            }
            else memory.Eval(Loaded(f.Read(f.Ir.Raw(Op.Load, VTExtensions.IntOfBytes(size), address))));
            Check(called == 1, "the pointer expression is evaluated once even when a word crosses fields");
            memory.OneAccess(write, 0x4004, size, "exact native access boundary");
        }
    }

    private static void LayoutReject()
    {
        var unknown = new Fixture(); TypeSig type = Triple(unknown, unknown.Int); unknown.Layouts.Of(type).Known = false;
        Node pointer = unknown.Argument(0, unknown.Sigs.Pointer(type));
        Check(unknown.Resolve(pointer, 4).GetType().Name == "PUnknown", "unknown aggregate layout is not silently treated as a closed typed record");
        var generic = new Fixture(); TypeSig parameter = generic.Sigs.GenericParam(new GenericParam { Index = 1, Name = "T" });
        TypeSig genericType = generic.Struct("GenericRecord", 16, (0, parameter), (8, generic.Long));
        Node g = generic.Argument(0, generic.Sigs.Pointer(genericType));
        Check(generic.Resolve(g, 8).GetType().Name == "PUnknown", "unbound field layout remains unsupported");
        var whole = new Fixture(); TypeSig pair = whole.Struct("WholePair", 8, (0, whole.Int), (4, whole.Int));
        Node p = whole.Argument(0, whole.Sigs.Pointer(pair)); HExpr expression = Located(whole.Resolve(p, 8));
        Check(expression.Type!.Key == pair.Key, "a complete matching small value keeps its existing typed representation");
        var plain = new Fixture(); Node integer = plain.Argument(0, plain.Sigs.Pointer(plain.Int));
        Check(Located(plain.Resolve(integer, 4)).Type!.Key == plain.Int.Key, "primitive pointer behavior is preserved");
        Node opaque = plain.Argument(1, plain.Sigs.Pointer(plain.Sigs.Primitive(Il2CppTypeEnum.Void)));
        Check(Located(plain.Resolve(opaque, 8)).Type!.Key == plain.Long.Key, "void pointer behavior is preserved without inferring a new aggregate");
        Check(unknown.Block.Statements.Count == 0 && generic.Block.Statements.Count == 0, "layout refusals emit no speculative memory accesses");
    }
}
