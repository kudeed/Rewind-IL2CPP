using System.Collections;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

// Delta only: real HIR block-copy/fill entry points, compared to an independent byte-memory oracle.
// No native recovery, old vector suite, Unity, or assembly export is performed by this executable.
internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly Dictionary<string, Action> Groups = new()
    {
        ["frame-span-copy"] = SpanCopies, ["frame-move-overlap"] = Overlap,
        ["frame-prefix-layout"] = PrefixLayouts, ["frame-zero-spans"] = ZeroSpans,
        ["frame-padding"] = Padding, ["frame-reject"] = Reject,
        ["forwarded-owner-lifetime"] = ForwardedOwnerLifetime, ["boxed-planning-context"] = BoxedPlanningContext,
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
            suite = "frame-blocks-r27-delta", assertions, failures, groups = results,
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
    }

    private sealed class Machine
    {
        private const int Bias = 2048;
        private readonly Fixture fixture;
        private readonly Dictionary<HVar, int> frame = [];
        private readonly Dictionary<HVar, byte[]> saved = [];
        public readonly byte[] Memory = Enumerable.Range(0, 4096).Select(i => (byte)(i * 37 + i / 11 + 73)).ToArray();
        public Machine(Fixture f)
        {
            fixture = f;
            var vars = (Dictionary<(int Offset, string Key), HVar>)typeof(HirBuilder).GetField("_frameVars", All)!.GetValue(f.Builder)!;
            foreach (var (key, value) in vars) frame[value] = key.Offset;
        }
        private int Width(TypeSig type) => fixture.Layouts.SizeOf(type).Size;
        private int Location(HExpr e) => e switch
        {
            HLocal local when frame.TryGetValue(local.Variable, out int offset) => offset,
            HField field => Location(field.Object!) + fixture.Slots[field.Field].Offset,
            _ => throw new InvalidOperationException("New copy introduced a non-frame destination")
        };
        private byte[] Eval(HExpr e) => e switch
        {
            HLocal local when frame.TryGetValue(local.Variable, out int offset) => Memory.AsSpan(Bias + offset, Width(local.Type!)).ToArray(),
            HLocal local => saved[local.Variable].ToArray(),
            HField field => Eval(field.Object!).AsSpan(fixture.Slots[field.Field].Offset, fixture.Slots[field.Field].Size).ToArray(),
            HTypeExpr { Op: HTypeOp.Default } value => new byte[Width(value.Target)],
            HConst { Value: null } value => new byte[Width(value.Type!)],
            _ => throw new InvalidOperationException("New copy introduced an unexpected read or call")
        };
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
        public void IgnorePadding(byte[] expected, int offset, int size) => Memory.AsSpan(Bias + offset, size).CopyTo(expected.AsSpan(Bias + offset, size));
    }

    private static void ForwardedOwnerLifetime()
    {
        foreach (int promoted in new[] { 0, 1, 2, 3 })
        foreach (bool wrongField in new[] { false, true })
        {
            if (wrongField && promoted == 0) continue;
            var f = new Fixture();
            TypeSig payload = f.Ints("Payload", 16), different = f.Ints("DifferentPayload", 16);
            const int from = -128, to = -64;
            f.At(from, payload); f.At(to, payload);
            for (int offset = 0; offset < 16; offset += 8)
                f.Ir.Store(f.Address(to + offset), f.Ir.Load(f.Address(from + offset), VT.I64));
            Block block = f.Function.Blocks[0];
            var fields = f.Layouts.Of(payload).Fields.Select(field => (field.Offset, field.Size)).ToArray();
            FrameCopyPlan proof = FrameCopyProof.TryProve(f.Function, block, block.Nodes, to, 16, fields, out string reason)
                ?? throw new InvalidOperationException("Real segmented-copy certificate missing: " + reason);
            Check(proof.Source == from && proof.Target == to && proof.Stores.Count == 2,
                "The original independent byte certificate fixes both ranges before owner promotion");
            TypeSig envelope = f.Struct("Envelope", 32, (0, f.Long), (8, f.Long),
                (16, wrongField ? different : payload));
            if ((promoted & 1) != 0) { f.FrameTypes.Remove(from); f.At(from - 16, envelope); }
            if ((promoted & 2) != 0) { f.FrameTypes.Remove(to); f.At(to - 16, envelope); }
            Type record = typeof(HirBuilder).GetNestedType("TypedForwardCopy", BindingFlags.NonPublic)
                ?? throw new MissingMemberException("HirBuilder.TypedForwardCopy");
            object captured = Activator.CreateInstance(record, All, null, [proof, payload], null)!;
            if (wrongField)
            {
                bool rejected = false;
                try { Call(f.Builder, "EmitForwardedCopy", captured); }
                catch (InvalidOperationException error) when (error.Message.Contains("lost its exact frame types", StringComparison.Ordinal))
                { rejected = true; }
                Check(rejected && f.Block.Statements.Count == 0,
                    "An equal-size field of a different managed type cannot satisfy an earlier byte certificate");
                continue;
            }
            Call(f.Builder, "EmitForwardedCopy", captured);
            var machine = new Machine(f);
            machine.Expect(machine.ExpectedCopy(to, from, 16), "Original certified copy after owner promotion " + promoted);
            var vars = (Dictionary<(int Offset, string Key), HVar>)typeof(HirBuilder).GetField("_frameVars", All)!.GetValue(f.Builder)!;
            Check(((promoted & 1) == 0 || !vars.ContainsKey((from, payload.Key))) &&
                  ((promoted & 2) == 0 || !vars.ContainsKey((to, payload.Key))),
                "A promoted field must keep its enclosing owner instead of creating an independent alias local");
        }
    }

    private static void BoxedPlanningContext()
    {
        var f = new Fixture();
        Set(f.Builder, "_cfg", new Cfg(f.Function));
        Node obj = f.Function.NewNode(Op.Param, VT.I64, null);
        Check(Call(f.Builder, "BoxedType", obj) == null,
            "Storage planning without an executing block has no dominating boxed-class fact");
        var facts = (Dictionary<Block, List<(Node Object, TypeSig Type)>>)typeof(HirBuilder)
            .GetField("_typeFacts", All)!.GetValue(f.Builder)!;
        facts[f.Function.Blocks[0]] = [(obj, f.Int)];
        Set(f.Builder, "_block", f.Function.Blocks[0]);
        Check(ReferenceEquals(Call(f.Builder, "BoxedType", obj), f.Int),
            "A concrete execution block retains its actual dominating boxed-type fact");
        Set(f.Builder, "_block", null);
        Check(Call(f.Builder, "BoxedType", obj) == null,
            "Leaving that execution site cannot leak its fact back into shape planning");
    }

    private static void SpanCopies()
    {
        // Sizes observed in frozen GraphUpdateObject/GridGraph/RuleTexture/TileBuilder source, not a new Recover.
        foreach (int size in new[] { 80, 84, 88, 128, 136, 176, 328 })
        foreach (bool toAggregate in new[] { true, false })
        {
            var f = new Fixture(); TypeSig payload = f.Ints("Payload", size);
            TypeSig job = f.Struct("LargerJob", size + 8, (0, payload), (size, f.Long));
            int aggregate = -1024, separate = -512;
            f.At(aggregate, job);
            for (int i = 0; i < size; i += 4) f.At(separate + i, f.Int);
            int to = toAggregate ? aggregate : separate, from = toAggregate ? separate : aggregate;
            Check(f.Copy(to, from, size), $"{size} byte copy across distinct stack locals is translated");
            var m = new Machine(f); m.Expect(m.ExpectedCopy(to, from, size), $"{size} byte span direction {toAggregate}");
            Check(f.Method.Problems.Count == 0 && f.Method.Notes.Count == 0, "successful copy does not leave false frame diagnostics");
        }
    }

    private static void Overlap()
    {
        foreach (var (to, from, size) in new[] { (4, 0, 24), (0, 4, 24), (8, 0, 24), (0, 8, 24), (4, 4, 24) })
        {
            var f = new Fixture(); f.At(-128, f.Ints("Buffer", 40));
            Check(f.Copy(-128 + to, -128 + from, size), "overlapping ranges of one typed stack object are translated");
            var m = new Machine(f); m.Expect(m.ExpectedCopy(-128 + to, -128 + from, size), "memmove overlap and alias case");
            int firstWrite = f.Block.Statements.FindIndex(s => s is HAssign { Target: HField });
            Check(firstWrite == size / 4, "every source value is captured before the first overlapping write");
        }
    }

    private static void PrefixLayouts()
    {
        var f = new Fixture();
        TypeSig vector = f.Struct("Vector", 8, (0, f.Float), (4, f.Float));
        TypeSig a = f.Struct("Source", 24, (0, vector), (8, f.Long), (16, f.Long));
        TypeSig b = f.Struct("Destination", 24, (0, f.Float), (4, f.Float), (8, f.Long), (16, f.Long));
        f.At(-64, a); f.At(-32, b);
        Check(f.Copy(-32, -64, 16), "a nested complete vector can be paired with separate fields of another known type");
        var m = new Machine(f); m.Expect(m.ExpectedCopy(-32, -64, 16), "different aggregate prefix layouts");
        Check(f.Block.Statements.Count == 6, "matching long fields remain whole rather than byte-converted");

        var refs = new Fixture(); TypeSig reference = refs.Sigs.Primitive(Il2CppTypeEnum.Object);
        TypeSig source = refs.Struct("RefPair", 16, (0, reference), (8, reference));
        refs.At(-64, source); refs.At(-32, reference); refs.At(-24, reference);
        Check(refs.Copy(-32, -64, 16), "reference-valued fields are copied as references, without dereferencing them");
        var r = new Machine(refs); r.Expect(r.ExpectedCopy(-32, -64, 16), "reference identity bytes");
    }

    private static void ZeroSpans()
    {
        var f = new Fixture(); TypeSig pair = f.Struct("Pair", 8, (0, f.Float), (4, f.Float));
        f.At(-64, f.Long); f.At(-56, pair); f.At(-48, f.Int);
        Check(f.Fill(-64, 20), "zero fill spans independent known stack values");
        var m = new Machine(f); m.Expect(m.ExpectedFill(-64, 20), "zero mixed scalar and struct span");
        var partial = new Fixture(); partial.At(-64, partial.Ints("Prefix", 32)); partial.At(-32, partial.Long);
        Check(partial.Fill(-60, 36), "zero fill starts inside one aggregate and ends in the next complete local");
        var p = new Machine(partial); p.Expect(p.ExpectedFill(-60, 36), "partial prefix plus adjacent local");
    }

    private static void Padding()
    {
        var f = new Fixture();
        TypeSig source = f.Struct("PaddedSource", 16, (0, f.Int), (8, f.Long));
        TypeSig target = f.Struct("PaddedTarget", 16, (0, f.Int), (8, f.Long));
        f.At(-64, source); f.At(-32, target);
        Check(f.Copy(-32, -64, 16), "matching recorded padding is not treated as another value");
        var m = new Machine(f); byte[] expected = m.ExpectedCopy(-32, -64, 16);
        m.IgnorePadding(expected, -28, 4); m.Expect(expected, "only padding is omitted by field assignments");
        Check(f.Block.Statements.Count == 4, "padded transfer copies exactly the two actual fields");
    }

    private static void Rejected(Fixture f, int to, int from, int size, string label)
    {
        Check(!f.NewCopy(f.Address(to), f.Address(from), size), label + " remains unsupported");
        Check(f.Block.Statements.Count == 0, label + " emits no partial copy or source reads");
    }
    private static void Reject()
    {
        foreach (int size in new[] { 1, 2, 3, 5, 6, 7 })
        {
            var f = new Fixture(); f.At(-64, f.Long); f.At(-32, f.Long);
            Rejected(f, -32, -64, size, "partial scalar " + size);
        }
        var gap = new Fixture(); gap.At(-64, gap.Int); gap.At(-56, gap.Int); gap.At(-32, gap.Ints("Dense", 12));
        Rejected(gap, -32, -64, 12, "untyped storage gap");
        var conflict = new Fixture(); conflict.At(-64, conflict.Long); conflict.At(-60, conflict.Int); conflict.At(-32, conflict.Long);
        Rejected(conflict, -32, -64, 8, "overlapping competing frame types");
        var types = new Fixture(); types.At(-64, types.Int); types.At(-32, types.Float);
        Rejected(types, -32, -64, 4, "equal width but different scalar semantics");
        var padding = new Fixture();
        padding.At(-64, padding.Struct("Padded", 12, (0, padding.Int), (8, padding.Float)));
        padding.At(-32, padding.Struct("Occupied", 12, (0, padding.Int), (4, padding.Int), (8, padding.Float)));
        Rejected(padding, -32, -64, 12, "source padding would supply a destination value");
        var union = new Fixture(); union.At(-64, union.Struct("Union", 8, (0, union.Long), (0, union.Int)));
        union.At(-32, union.Ints("Two", 8)); Rejected(union, -32, -64, 8, "ambiguous union expansion");
        var unknown = new Fixture(); TypeSig unknownType = unknown.Ints("Unknown", 8); unknown.Layouts.Of(unknownType).Known = false;
        unknown.At(-64, unknownType); unknown.At(-32, unknown.Long); Rejected(unknown, -32, -64, 8, "unknown recorded layout");
        var open = new Fixture(); TypeSig generic = open.Sigs.GenericParam(new GenericParam { Index = 1, Name = "T" });
        open.At(-64, generic); open.At(-32, open.Long); Rejected(open, -32, -64, 8, "unbound generic width");
        var byref = new Fixture(); byref.At(-64, byref.Sigs.ByRef(byref.Int)); byref.At(-32, byref.Sigs.ByRef(byref.Int));
        Rejected(byref, -32, -64, 8, "managed byref storage");
        var external = new Fixture(); external.At(-64, external.Long);
        Node pointer = external.Function.NewNode(Op.Param, VT.I64, null);
        Check(!external.NewCopy(external.Address(-64), pointer, 8), "an unknown external pointer gains no invented layout");
        Check(!external.NewCopy(pointer, external.Address(-64), 8), "an external destination gains no managed null/bounds behavior");
        Check(external.Block.Statements.Count == 0, "external-address refusals emit no speculative reads");
        var zero = new Fixture(); zero.At(-64, zero.Long); zero.At(-32, zero.Long);
        Rejected(zero, -32, -64, 0, "zero size handled outside the fixed-positive-range lowering");
        Rejected(zero, int.MaxValue - 2, -64, 8, "overflowing frame extent");
    }
}
