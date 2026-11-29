using System.Collections;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// R30 delta only: new block layout inference and raw frame views, with a byte-memory oracle.
// No native recovery, old vector suite, Unity, or assembly export is performed by this executable.
internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly Dictionary<string, Action> Groups = new()
    {
        ["block-layout-propagation"] = Propagation, ["block-local-result"] = LocalResult,
        ["block-raw-frame"] = RawFrame, ["block-layout-refusals"] = Refusals,
        ["block-padding-refusals"] = PaddingRefusals,
    };

    private static int Main(string[] args)
    {
        string? report = null, journal = null;
        var selected = new HashSet<string>();
        for (int i = 0; i < args.Length; i++)
            if (args[i] == "--group" && i + 1 < args.Length)
                selected.UnionWith(args[++i].Split(',', StringSplitOptions.RemoveEmptyEntries));
            else if (args[i] == "--report" && i + 1 < args.Length) report = args[++i];
            else if (args[i] == "--journal" && i + 1 < args.Length) journal = args[++i];
            else throw new ArgumentException("Usage: frame block tests --group name[,name] [--journal file.jsonl] [--report file.json]");
        if (selected.Count == 0 || selected.Any(g => !Groups.ContainsKey(g))) throw new ArgumentException("Choose at least one known new memory group.");
        var results = new List<object>();
        int failures = 0;
        foreach (var (name, body) in Groups)
        {
            if (!selected.Contains(name)) continue;
            int before = assertions;
            string? error = null;
            try { body(); }
            catch (Exception e) { error = e.ToString(); failures++; }
            var result = new { group = name, passed = error == null, assertions = assertions - before, error };
            results.Add(result);
            if (journal != null) File.AppendAllText(journal, JsonSerializer.Serialize(result) + Environment.NewLine);
        }
        var final = new
        {
            suite = "block-layouts-r30-delta", assertions, failures, groups = results,
            analysis_binary_sha256 = Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(typeof(HirBuilder).Assembly.Location)))
        };
        string json = JsonSerializer.Serialize(final, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json);
        if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failures == 0 ? 0 : 1;
    }

    private static void Check(bool condition, string text)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(text);
    }
    private static void Set(object obj, string field, object? value) => obj.GetType().GetField(field, All)!.SetValue(obj, value);
    private static void Backing(object obj, string property, object value) => Set(obj, "<" + property + ">k__BackingField", value);
    private static object Call(object obj, string method, params object?[] args)
    {
        try { return obj.GetType().GetMethods(All).Single(m => m.Name == method && m.GetParameters().Length == args.Length).Invoke(obj, args)!; }
        catch (TargetInvocationException e) when (e.InnerException != null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw(); throw;
        }
    }
    private static void Collections(object obj)
    {
        foreach (FieldInfo field in obj.GetType().GetFields(All).Where(f => !f.IsStatic))
        {
            Type t = field.FieldType;
            if (t.IsGenericType && t.GetGenericTypeDefinition() is var generic &&
                (generic == typeof(Dictionary<,>) || generic == typeof(List<>) || generic == typeof(HashSet<>)))
                field.SetValue(obj, Activator.CreateInstance(t));
        }
    }

    private sealed class Fixture
    {
        public readonly SigFactory Sigs = new();
        public readonly HirBuilder Builder;
        public readonly HMethod Method;
        public readonly HBlock Block = new();
        public readonly LayoutCalculator Layouts;
        public readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        public readonly IrBuilder Ir;
        public readonly Node Stack;
        public readonly Dictionary<int, TypeSig> FrameTypes;
        public readonly Dictionary<FieldDef, (int Offset, int Size)> Slots = [];
        public readonly Dictionary<HVar, int> NamedLocals = [];
        public readonly Dictionary<HExpr, int> ExternalPointers = [];
        private int nextType = 1;
        public PrimitiveSig Int => Sigs.Primitive(Il2CppTypeEnum.I4);
        public PrimitiveSig Float => Sigs.Primitive(Il2CppTypeEnum.R4);
        public PrimitiveSig Long => Sigs.Primitive(Il2CppTypeEnum.I8);

        public Fixture()
        {
            var owner = new TypeDef { Index = nextType++, Name = "FrameFixture", Assembly = new AssemblyModel { Name = "Fixture" } };
            owner.Sig = Sigs.TypeDef(owner);
            var method = new MethodDef { Name = "Copy", DeclaringType = owner, ReturnType = Sigs.Primitive(Il2CppTypeEnum.Void) };
            Method = new HMethod { Method = method }; Method.Blocks.Add(Block);
            Builder = (HirBuilder)RuntimeHelpers.GetUninitializedObject(typeof(HirBuilder)); Collections(Builder);
            var model = (Il2CppModel)RuntimeHelpers.GetUninitializedObject(typeof(Il2CppModel)); Collections(model); Backing(model, "Sigs", Sigs);
            Layouts = (LayoutCalculator)RuntimeHelpers.GetUninitializedObject(typeof(LayoutCalculator)); Collections(Layouts);
            Set(Layouts, "_model", model); Set(Layouts, "_ptr", 8); Set(Layouts, "_header", 16);
            var program = (ProgramAnalysis)RuntimeHelpers.GetUninitializedObject(typeof(ProgramAnalysis));
            Backing(program, "Model", model); Backing(program, "Layouts", Layouts);
            Set(Builder, "_p", program); Set(Builder, "_m", model); Set(Builder, "_method", method);
            Set(Builder, "_h", Method); Set(Builder, "_cur", Block); Set(Builder, "_fn", Function);
            Set(Builder, "_l", new LiftedMethod { Method = method, Function = Function, Normalization = new NormalizeResult() });
            Set(Builder, "_ptr", 8); Set(Builder, "_header", 16);
            foreach (var (field, element) in new (string, Il2CppTypeEnum)[] {
                ("_int", Il2CppTypeEnum.I4), ("_uint", Il2CppTypeEnum.U4), ("_long", Il2CppTypeEnum.I8), ("_ulong", Il2CppTypeEnum.U8),
                ("_float", Il2CppTypeEnum.R4), ("_double", Il2CppTypeEnum.R8), ("_bool", Il2CppTypeEnum.Boolean),
                ("_byte", Il2CppTypeEnum.U1), ("_sbyte", Il2CppTypeEnum.I1), ("_short", Il2CppTypeEnum.I2), ("_ushort", Il2CppTypeEnum.U2),
                ("_char", Il2CppTypeEnum.Char), ("_nint", Il2CppTypeEnum.I), ("_object", Il2CppTypeEnum.Object), ("_void", Il2CppTypeEnum.Void) })
                Set(Builder, field, Sigs.Primitive(element));
            FrameTypes = (Dictionary<int, TypeSig>)typeof(HirBuilder).GetField("_frameTypes", All)!.GetValue(Builder)!;
            var block = new Block(); Function.Blocks.Add(block);
            Ir = new IrBuilder(Function) { Current = block, CurrentAddr = 0x1000 };
            Stack = Function.NewNode(Op.Param, VT.I64, null); Function.Params[Function.Regs.StackPointer] = Stack;
            var sem = (IDictionary)typeof(HirBuilder).GetField("_sem", All)!.GetValue(Builder)!;
            Type frame = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!;
            sem[Stack] = Activator.CreateInstance(frame, 0)!;
        }

        public TypeSig Struct(string name, int size, params (int Offset, TypeSig Type)[] fields)
        {
            var type = new TypeDef { Index = nextType++, Name = name, IsValueType = true,
                Assembly = Method.Method.DeclaringType.Assembly, Sizes = new RawTypeSizes((uint)(size + 16), size, 0, 0) };
            type.Sig = Sigs.TypeDef(type);
            type.Fields = fields.Select((f, i) => new FieldDef { Name = "field" + i, Type = f.Type, Offset = f.Offset + 16,
                DeclaringType = type, Attrs = 6 }).ToArray();
            for (int i = 0; i < fields.Length; i++) Slots[type.Fields[i]] = (fields[i].Offset, Layouts.SizeOf(fields[i].Type).Size);
            return type.Sig;
        }
        public TypeSig Ints(string name, int bytes) => Struct(name, bytes,
            Enumerable.Range(0, bytes / 4).Select(i => (i * 4, (TypeSig)Int)).ToArray());
        public void At(int offset, TypeSig type) => FrameTypes.Add(offset, type);
        public Node Address(int offset) => Ir.Add(Stack, Ir.Const(VT.I64, offset));
        public bool Copy(int to, int from, int size) => (bool)Call(Builder, "TryEmitCopy", Address(to), Address(from), size, 0x1000UL, true);
        public bool Fill(int to, int size) => (bool)Call(Builder, "TryEmitFill", Address(to), size, 0x1000UL, true);
        public bool NewCopy(Node to, Node from, int size) => (bool)Call(Builder, "TryEmitFrameCopy", to, from, size, 0x1000UL);
        public bool FullCopy(Node to, Node from, int size) => (bool)Call(Builder, "TryEmitCopy", to, from, size, 0x1000UL, true);
        public void CopyEdge(int to, int from, int size)
        {
            Node call = Ir.Raw(Op.Call, VT.None, Address(to), Address(from), Ir.Const(VT.I64, size));
            call.Aux = new CallInfo { Intrinsic = BlockCopies.Copy };
        }
        public void Spread() => Call(Builder, "SpreadFrameTypes");
        public Node Meaning(string kind, HExpr value, TypeSig? type = null)
        {
            Node node = Function.NewNode(Op.Param, VT.I64, null);
            var sem = (IDictionary)typeof(HirBuilder).GetField("_sem", All)!.GetValue(Builder)!;
            Type meaning = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + kind, true)!;
            sem[node] = Activator.CreateInstance(meaning, type == null ? new object[] { value } : new object[] { value, type })!;
            return node;
        }
        public Node ReturnBuffer(TypeSig type, int memoryOffset)
        {
            HVar variable = Method.NewLocal(type, "result");
            NamedLocals[variable] = memoryOffset;
            return Meaning("SRef", new HLocal(variable) { Type = type }, type);
        }
        public Node RawPointer(int memoryOffset, bool effectful = false, TypeSig? type = null)
        {
            type ??= Sigs.Pointer(Sigs.Primitive(Il2CppTypeEnum.Void));
            HExpr expression = effectful ? new HCall { Type = type } : new HArg(ExternalPointers.Count) { Type = type };
            ExternalPointers.Add(expression, memoryOffset);
            return Meaning("SVal", expression);
        }
    }

    private sealed class Machine
    {
        private const int Bias = 2048;
        private readonly Fixture fixture;
        private readonly Dictionary<HVar, int> frame = [];
        private readonly Dictionary<HVar, byte[]> saved = [];
        public int PointerEvaluations;
        public readonly byte[] Memory = Enumerable.Range(0, 4096).Select(i => (byte)(i * 37 + i / 11 + 73)).ToArray();
        public Machine(Fixture f)
        {
            fixture = f;
            var vars = (Dictionary<(int Offset, string Key), HVar>)typeof(HirBuilder).GetField("_frameVars", All)!.GetValue(f.Builder)!;
            foreach (var (key, value) in vars) frame[value] = key.Offset;
            foreach (var (local, offset) in f.NamedLocals) frame[local] = offset;
        }
        private int Width(TypeSig type) => fixture.Layouts.SizeOf(type).Size;
        private int Location(HExpr e) => e switch
        {
            HLocal local when frame.TryGetValue(local.Variable, out int offset) => offset,
            HField field => Location(field.Object!) + fixture.Slots[field.Field].Offset,
            HDeref deref => checked((int)BitConverter.ToInt64(Eval(deref.Pointer))),
            _ => throw new InvalidOperationException("New copy introduced a non-frame destination")
        };
        private byte[] Eval(HExpr e)
        {
            if (fixture.ExternalPointers.TryGetValue(e, out int pointer))
            {
                PointerEvaluations++;
                return BitConverter.GetBytes((long)pointer);
            }
            return e switch
            {
            HLocal local when frame.TryGetValue(local.Variable, out int offset) => Memory.AsSpan(Bias + offset, Width(local.Type!)).ToArray(),
            HLocal local => saved[local.Variable].ToArray(),
            HField field => Eval(field.Object!).AsSpan(fixture.Slots[field.Field].Offset, fixture.Slots[field.Field].Size).ToArray(),
            HTypeExpr { Op: HTypeOp.Default } value => new byte[Width(value.Target)],
            HConst { Value: null } value => new byte[Width(value.Type!)],
            HConv conv => Eval(conv.Operand),
            HDeref deref => Memory.AsSpan(Bias + Location(deref), Width(deref.Type!)).ToArray(),
            _ => throw new InvalidOperationException("New copy introduced an unexpected read or call")
            };
        }
        public byte[] ExpectedCopy(int to, int from, int size)
        {
            byte[] expected = Memory.ToArray();
            expected.AsSpan(Bias + from, size).CopyTo(expected.AsSpan(Bias + to, size));
            return expected;
        }
        public byte[] ExpectedFill(int to, int size)
        {
            byte[] expected = Memory.ToArray(); expected.AsSpan(Bias + to, size).Clear(); return expected;
        }
        public void Run()
        {
            foreach (HStmt statement in fixture.Block.Statements)
            {
                if (statement is not HAssign a) throw new InvalidOperationException("Unexpected effect in frame copy");
                byte[] value = Eval(a.Value);
                if (a.Target is HLocal l && !frame.ContainsKey(l.Variable)) saved[l.Variable] = value;
                else value.CopyTo(Memory, Bias + Location(a.Target));
            }
        }
        public void Expect(byte[] expected, string label)
        {
            Run(); Check(Memory.SequenceEqual(expected), label + ": all written and untouched bytes agree with independent memory operation");
        }
    }

    private static void Propagation()
    {
        foreach (int bytes in new[] { 80, 84, 88, 136 })
        foreach (bool knownSource in new[] { true, false })
        {
            var f = new Fixture();
            // The last copied member is a pointer-sized field inside a larger trailing aggregate.
            TypeSig suffix = f.Struct("Suffix", 16, (0, f.Long), (8, f.Int), (12, f.Int));
            var fields = Enumerable.Range(0, (bytes - 8) / 4).Select(i => (i * 4, (TypeSig)f.Int)).ToList();
            fields.Add((bytes - 8, suffix));
            TypeSig whole = f.Struct("Job", bytes + 8, fields.ToArray());
            f.At(-1024, whole);
            f.CopyEdge(knownSource ? -512 : -1024, knownSource ? -1024 : -512, bytes);
            f.Spread();
            Check(f.FrameTypes[-512 + bytes - 8].Key == f.Long.Key, "partial nested aggregate propagates its complete pointer-sized field");
            Check(!f.FrameTypes.Keys.Any(k => k >= -512 + bytes && k < -512 + bytes + 8), "uncopied suffix never acquires a type");
            int to = knownSource ? -512 : -1024, from = knownSource ? -1024 : -512;
            Check(f.Copy(to, from, bytes), $"{bytes} byte inferred prefix is translated in direction {knownSource}");
            var machine = new Machine(f);
            machine.Expect(machine.ExpectedCopy(to, from, bytes), "inferred prefix preserves copied and untouched bytes");
        }

        var chain = new Fixture();
        TypeSig dense = chain.Ints("DenseJob", 32);
        chain.At(-1024, dense);
        // Reverse list order requires more than one propagation round.
        chain.CopyEdge(-256, -512, 24); chain.CopyEdge(-512, -1024, 24); chain.Spread();
        Check(chain.FrameTypes[-256].Key == chain.Int.Key && chain.FrameTypes[-240].Key == chain.Int.Key,
            "field layout follows a reversed copy chain");
        Check(chain.Copy(-256, -512, 24), "complete occupied ranges follow the same chain");
        var c = new Machine(chain);
        c.Expect(c.ExpectedCopy(-256, -512, 24), "no byte of the inferred span is omitted");
        Check(chain.Method.Problems.Count == 0 && chain.Method.Notes.Count == 0, "layout inference introduces no synthetic diagnostics");
    }

    private static void LocalResult()
    {
        foreach (bool intoResult in new[] { true, false })
        {
            var f = new Fixture(); TypeSig resultType = f.Ints("Result", 88);
            f.At(-1024, resultType); f.CopyEdge(-512, -1024, 80); f.Spread();
            Node result = f.ReturnBuffer(resultType, -256);
            Node frame = f.Address(-512);
            Check(f.NewCopy(intoResult ? result : frame, intoResult ? frame : result, 80), "hidden result buffer pairs with inferred complete fields");
            var machine = new Machine(f);
            machine.Expect(machine.ExpectedCopy(intoResult ? -256 : -512, intoResult ? -512 : -256, 80), "partial result buffer leaves suffix intact");
            Check(f.Block.Statements.Take(20).All(s => s is HAssign { Target: HLocal }), "all source fields are captured before result/frame writes");
        }
    }

    private static void RawFrame()
    {
        foreach (bool intoFrame in new[] { true, false })
        foreach (int rawOffset in new[] { 512, -1016, -1032, -1024 })
        {
            var f = new Fixture();
            TypeSig array = f.Struct("Buffer", 24, (0, f.Sigs.Pointer(f.Int)), (8, f.Long), (16, f.Int), (20, f.Int));
            TypeSig buffers = f.Struct("MeshBuffers", 216, Enumerable.Range(0, 9).Select(i => (i * 24, array)).ToArray());
            f.At(-1024, buffers);
            Node raw = f.RawPointer(rawOffset, effectful: true), frame = f.Address(-1024);
            Check(f.FullCopy(intoFrame ? frame : raw, intoFrame ? raw : frame, 216), "whole closed layout permits an explicit void pointer view");
            var machine = new Machine(f);
            machine.Expect(machine.ExpectedCopy(intoFrame ? -1024 : rawOffset, intoFrame ? rawOffset : -1024, 216), "raw copy preserves both overlap directions and self aliasing");
            Check(machine.PointerEvaluations == 1, "raw pointer expression is evaluated exactly once");
            Check(f.Block.Statements.Count == (intoFrame ? 2 : 3), "source snapshot precedes one destination write");
            Check(f.Method.Problems.Count == 0 && f.Method.Notes.Count == 0, "raw copy does not invent a helper or unsupported operation");
        }
    }

    private static void NoInference(Fixture f, int to, int from, int bytes, string label)
    {
        var before = f.FrameTypes.ToDictionary(kv => kv.Key, kv => kv.Value.Key);
        f.CopyEdge(to, from, bytes); f.Spread();
        Check(before.Count == f.FrameTypes.Count && before.All(kv => f.FrameTypes.TryGetValue(kv.Key, out TypeSig? type) && type.Key == kv.Value),
            label + " does not partially mutate type planning");
        Check(f.Block.Statements.Count == 0, label + " emits no speculative reads or stores");
    }

    private static void Refusals()
    {
        var scalar = new Fixture(); scalar.At(-128, scalar.Struct("CutsScalar", 24, (0, scalar.Long), (8, scalar.Long), (16, scalar.Long)));
        NoInference(scalar, -64, -128, 12, "range ending within a scalar");
        var conflict = new Fixture(); conflict.At(-128, conflict.Ints("Job", 24)); conflict.At(-60, conflict.Float);
        NoInference(conflict, -64, -128, 16, "existing field type conflict");
        var overlap = new Fixture(); overlap.At(-128, overlap.Ints("Job", 24)); overlap.At(-126, overlap.Int);
        NoInference(overlap, -64, -128, 16, "ambiguous overlapping source objects");
        var gap = new Fixture(); gap.At(-128, gap.Int); gap.At(-120, gap.Long);
        NoInference(gap, -64, -128, 16, "untyped source gap");
        var padding = new Fixture(); padding.At(-128, padding.Struct("Padded", 24, (0, padding.Int), (8, padding.Long), (16, padding.Long)));
        NoInference(padding, -64, -128, 16, "layout padding alone does not prove its bytes unobservable");
        padding.At(-60, padding.Int);
        NoInference(padding, -64, -128, 16, "copied padding cannot erase an existing value");
        var union = new Fixture(); union.At(-128, union.Struct("Union", 24, (0, union.Long), (0, union.Int), (16, union.Long)));
        NoInference(union, -64, -128, 16, "overlapping fields in a partial struct");
        var unknown = new Fixture(); TypeSig type = unknown.Ints("Unknown", 24); unknown.Layouts.Of(type).Known = false;
        unknown.At(-128, type); NoInference(unknown, -64, -128, 16, "unknown layout");
        var overflow = new Fixture(); overflow.At(-128, overflow.Ints("Job", 24));
        NoInference(overflow, int.MaxValue - 4, -128, 16, "overflowing destination range");
        var resultPadding = new Fixture();
        TypeSig paddedResult = resultPadding.Struct("Result", 24, (0, resultPadding.Int), (8, resultPadding.Long), (16, resultPadding.Long));
        resultPadding.At(-128, paddedResult);
        Check(!resultPadding.NewCopy(resultPadding.ReturnBuffer(paddedResult, -64), resultPadding.Address(-128), 16),
            "new local-result bridge rejects padding holes after field expansion");
        Check(resultPadding.Block.Statements.Count == 0, "padding refusal emits no partial copy");

        foreach (string kind in new[] { "integer", "byref", "managed", "wrong-size", "unknown", "union" })
        {
            var f = new Fixture();
            TypeSig held = kind == "managed" ? f.Struct("Managed", 24, (0, f.Sigs.Primitive(Il2CppTypeEnum.Object)), (8, f.Long), (16, f.Long))
                : kind == "union" ? f.Struct("Union", 24, (0, f.Long), (0, f.Int), (16, f.Long)) : f.Ints("Payload", 24);
            if (kind == "unknown") f.Layouts.Of(held).Known = false;
            f.At(-128, held);
            TypeSig pointer = kind == "integer" ? f.Long : kind == "byref" ? f.Sigs.ByRef(f.Int) : f.Sigs.Pointer(f.Sigs.Primitive(Il2CppTypeEnum.Void));
            Node raw = f.RawPointer(256, type: pointer);
            object? place = Call(f.Builder, "BlockPlace", f.Address(-128), 24, null);
            Check(!(bool)Call(f.Builder, "TryEmitRawFrameBlockCopy", f.Address(-128), raw, place, null, kind == "wrong-size" ? 16 : 24, 0x1000UL),
                kind + " cannot manufacture a typed raw view");
            Check(f.Block.Statements.Count == 0, kind + " refusal has no pointer evaluation or source read");
        }
        var fill = new Fixture();
        Check(!fill.Fill(-128, 216), "unknown Drawing-style memset remains unsupported");
        Check(fill.Block.Statements.Count == 0, "unknown fill is not silently discarded or replaced");
    }

    private static void PaddingRefusals()
    {
        foreach (bool sameType in new[] { true, false })
        {
            var f = new Fixture();
            TypeSig first = f.Struct("Padded", 24, (0, f.Int), (8, f.Long), (16, f.Long));
            TypeSig second = sameType ? first : f.Struct("Other", 24, (0, f.Int), (8, f.Long), (16, f.Long));
            f.At(-128, first); f.At(-64, second);
            Check(!f.Copy(-64, -128, 16), "copy cannot omit a padding hole even when both sides share its offset");
            Check(f.Block.Statements.Count == 0, "padding refusal happens before snapshots, pending-copy registration or writes");
            Check(!f.Fill(-128, 16), "partial fill cannot omit observable padding bytes");
            Check(f.Block.Statements.Count == 0, "fill refusal emits no partial defaults");
        }
        var whole = new Fixture(); TypeSig padded = whole.Struct("Whole", 24, (0, whole.Int), (8, whole.Long), (16, whole.Long));
        whole.At(-128, padded); whole.At(-64, padded);
        Check(whole.Copy(-64, -128, 24), "whole-value assignment retains its original complete-width path");
        var machine = new Machine(whole);
        machine.Expect(machine.ExpectedCopy(-64, -128, 24), "one whole snapshot includes the original value's complete width");
    }
}

