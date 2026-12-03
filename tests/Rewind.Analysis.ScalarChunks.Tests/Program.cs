using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Rewind.Output;
using Mono.Cecil.Cil;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static readonly Type SRef = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SRef", true)!;
    private static int assertions;
    private static void Check(bool condition, string message)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(message);
    }
    private static object? Get(object obj, string name) => obj.GetType().GetField(name, All)!.GetValue(obj);
    private static void Set(object obj, string name, object value) => obj.GetType().GetField(name, All)!.SetValue(obj, value);
    private static object Call(object obj, string method, params object?[] args)
    {
        try { return obj.GetType().GetMethods(All).Single(m => m.Name == method && m.GetParameters().Length == args.Length).Invoke(obj, args)!; }
        catch (TargetInvocationException e) when (e.InnerException != null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw();
            throw;
        }
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("il2cpp", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        }
    }

    private sealed class Fixture
    {
        public readonly Il2CppModel Model;
        public readonly TypeDef Struct;
        public readonly FieldDef Field;
        public readonly ProgramAnalysis Analysis;
        public readonly HirBuilder Builder;
        public readonly Function Function = new() { Address = 0x1100, End = 0x1200, Regs = RegisterModel.Arm64 };
        public readonly Block IrBlock = new() { Id = 0, Start = 0x1100, End = 0x1200 };
        public readonly HBlock Block = new() { Id = 0 };
        public readonly HMethod Method;
        public readonly Node Address;
        public readonly IDictionary Meanings;
        public Fixture(Il2CppTypeEnum element = Il2CppTypeEnum.U8, bool overlapping = false, bool adjacent = false, bool enumeration = false)
        {
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            var assembly = new AssemblyModel { Name = "ScalarChunkFixture", ImageName = "ScalarChunkFixture.dll" };
            Model.Assemblies = [assembly];
            Struct = new TypeDef { Index = 0, Assembly = assembly, Name = "Flags", Namespace = "Fixture",
                Token = 0x02000001, IsValueType = true, Flags = TypeDef.SequentialLayout | 1 };
            Struct.Sig = Model.Sigs.TypeDef(Struct); assembly.Types.Add(Struct); Model.Types = [Struct];
            TypeSig fieldType = Model.Sigs.Primitive(element);
            if (enumeration)
            {
                var enumType = new TypeDef { Index = 1, Assembly = assembly, Name = "FlagBits", Namespace = "Fixture",
                    Token = 0x02000002, IsValueType = true, IsEnum = true, EnumUnderlyingType = fieldType };
                enumType.Sig = Model.Sigs.TypeDef(enumType); assembly.Types.Add(enumType); Model.Types = [Struct, enumType];
                fieldType = enumType.Sig;
            }
            Field = new FieldDef { Index = 0, DeclaringType = Struct, Name = "packed", Type = fieldType,
                Attrs = 6, Offset = 16, Token = 0x04000001 };
            Struct.Fields = [Field];
            if (overlapping || adjacent)
            {
                var other = new FieldDef { Index = 1, DeclaringType = Struct, Name = "other",
                    Type = Model.Sigs.Primitive(element), Attrs = 6, Offset = adjacent ? 20 : 16, Token = 0x04000002 };
                Struct.Fields = [Field, other];
                if (overlapping) Struct.Flags = TypeDef.ExplicitLayout | 1;
            }
            var caller = new MethodDef { Index = 0, DeclaringType = Struct, Name = "Read", Address = 0x1100,
                ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void), Flags = MethodDef.Static | 6,
                Slot = MethodDef.InvalidSlot, Token = 0x06000001 };
            Struct.Methods = [caller]; Model.Methods = [caller]; Model.MethodsByAddress[0x1100] = [caller];
            Analysis = new ProgramAnalysis(Model, new Helpers());
            Function.Blocks.Add(IrBlock);
            IrBlock.Nodes.Add(Function.NewNode(Op.Return, VT.None, IrBlock));
            var lifted = new LiftedMethod { Function = Function, Method = caller,
                Abi = Analysis.Abi.For(caller, [], []), Normalization = new NormalizeResult() };
            Builder = new HirBuilder(Analysis, lifted);
            Method = (HMethod)Get(Builder, "_h")!; Method.Blocks.Add(Block);
            Set(Builder, "_cur", Block); Set(Builder, "_block", IrBlock); Set(Builder, "_cfg", new Cfg(Function));
            ((Dictionary<Block, HBlock>)Get(Builder, "_hblock")!)[IrBlock] = Block;
            Meanings = (IDictionary)Get(Builder, "_sem")!;
            Address = Function.NewNode(Op.Param, VT.I64, IrBlock); Address.Imm = 0;
            Meanings[Address] = Activator.CreateInstance(SRef, All, null,
                [new HArg(0) { Type = Struct.Sig }, Struct.Sig], null)!;
        }

        public Node Load(int offset, int size)
        {
            var constant = Function.NewNode(Op.Const, VT.I64, null); constant.Imm = offset;
            var address = Function.NewNode(Op.Add, VT.I64, IrBlock, Address, constant);
            var load = Function.NewNode(Op.Load, Bits(size * 8), IrBlock, address); load.Addr = 0x1120;
            IrBlock.Nodes.Add(address); IrBlock.Nodes.Add(load);
            return load;
        }
        public Node Cast(Node from, Op op, int bits) => Function.NewNode(op, Bits(bits), IrBlock, from);
        public HExpr Value(Node node) => (HExpr)Call(Builder, "Value", node);
        public object Meaning(Node node) => Call(Builder, "Eval", node);
    }

    private static VT Bits(int bits) => bits switch { 1 => VT.I1, 8 => VT.I8, 16 => VT.I16, 32 => VT.I32, _ => VT.I64 };
    private static int TypeBits(TypeSig? type)
    {
        if (type?.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig p ? p.Element switch
        {
            Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 8,
            Il2CppTypeEnum.Char or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 => 16,
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 => 32,
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 => 64, _ => 0
        } : 0;
    }
    private static ulong Mask(int bits) => bits == 64 ? ulong.MaxValue : (1UL << bits) - 1;

    // An interpreter for the emitted scalar HIR, not for chunks. Its only memory operation is a
    // value copy of the fixture struct. The oracle below reads independent little-endian bytes.
    private sealed class State
    {
        public readonly Dictionary<FieldDef, ulong> Source = [];
        private readonly Dictionary<HVar, Dictionary<FieldDef, ulong>> snapshots = [];
        public int SourceReads;
        public void Capture(HBlock block)
        {
            foreach (HStmt statement in block.Statements)
            {
                if (statement is not HAssign { Target: HLocal target, Value: HArg { Index: 0 } })
                    throw new InvalidOperationException("Unexpected snapshot statement");
                SourceReads++; snapshots[target.Variable] = new Dictionary<FieldDef, ulong>(Source);
            }
        }
        public ulong Eval(HExpr expression) => expression switch
        {
            HConst constant => constant.Value switch
            {
                bool boolean => boolean ? 1UL : 0UL, int integer => unchecked((ulong)(long)integer),
                long wide => unchecked((ulong)wide), uint unsigned => unsigned, ulong big => big,
                _ => throw new InvalidOperationException("Unexpected constant")
            },
            HField { Object: HLocal owner } field => snapshots[owner.Variable][field.Field],
            HConv conversion => ConvertBits(conversion),
            HBinary binary => Binary(binary),
            HCompare compare => compare.Op switch
            {
                HCompareOp.Eq => Eval(compare.Left) == Eval(compare.Right) ? 1UL : 0UL,
                HCompareOp.Ne => Eval(compare.Left) != Eval(compare.Right) ? 1UL : 0UL,
                _ => throw new InvalidOperationException("Unexpected compare")
            },
            HSelect select => Eval(select.Condition) != 0 ? Eval(select.WhenTrue) : Eval(select.WhenFalse),
            _ => throw new InvalidOperationException("Unexpected HIR " + expression.GetType().Name)
        };
        private ulong Binary(HBinary expression)
        {
            ulong left = Eval(expression.Left), right = Eval(expression.Right);
            int width = TypeBits(expression.Left.Type) > 32 ? 64 : 32;
            return expression.Op switch
            {
                HBinaryOp.And => left & right,
                HBinaryOp.Or => left | right,
                HBinaryOp.ShrUn => (left & Mask(width)) >> ((int)right & (width - 1)),
                _ => throw new InvalidOperationException("Unexpected binary")
            };
        }
        private ulong ConvertBits(HConv conversion)
        {
            ulong value = Eval(conversion.Operand);
            return conversion.Kind switch
            {
                HConvKind.U1 => (byte)value, HConvKind.I1 => unchecked((ulong)(long)(sbyte)value),
                HConvKind.U2 => (ushort)value, HConvKind.I2 => unchecked((ulong)(long)(short)value),
                HConvKind.U4 => (uint)value, HConvKind.I4 => unchecked((ulong)(long)(int)value),
                HConvKind.U8 => TypeBits(conversion.Operand.Type) <= 32 ? (uint)value : value,
                HConvKind.I8 => TypeBits(conversion.Operand.Type) <= 32 ? unchecked((ulong)(long)(int)value) : value,
                _ => throw new InvalidOperationException("Unexpected conversion")
            };
        }
    }

    private static ulong ByteOracle(ulong payload, int offset, int size)
    {
        byte[] storage = new byte[8];
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64LittleEndian(storage, payload);
        var bytes = storage.AsSpan(offset, size);
        return size switch
        {
            1 => bytes[0], 2 => System.Buffers.Binary.BinaryPrimitives.ReadUInt16LittleEndian(bytes),
            4 => System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes),
            _ => System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes)
        };
    }
    private static ulong Evaluate(Fixture fixture, Node node, ulong payload)
    {
        HExpr expression = fixture.Value(node);
        Check(fixture.Method.Problems.Count == 0, "Proved integral slice has no recovery gap");
        var state = new State(); state.Source[fixture.Field] = payload; state.Capture(fixture.Block);
        Check(state.SourceReads == 1, "Scalar consumption uses the original single snapshot");
        return state.Eval(expression) & Mask(node.Type.Bits());
    }

    private static void IntegralSlices()
    {
        Il2CppTypeEnum[] types = [Il2CppTypeEnum.I2, Il2CppTypeEnum.U2, Il2CppTypeEnum.Char,
            Il2CppTypeEnum.I4, Il2CppTypeEnum.U4, Il2CppTypeEnum.I8, Il2CppTypeEnum.U8];
        ulong[] payloads = [0, ulong.MaxValue, 0xFEDCBA9876543210UL, 0x8000800080008000UL, 0x0102030405060708UL];
        foreach (var type in types)
        {
            int width = type is Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 ? 8 :
                type is Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 ? 4 : 2;
            foreach (int size in new[] { 1, 2, 4 })
                for (int offset = 1; offset + size <= width; offset++)
                    foreach (ulong payload in payloads)
                    {
                        var fixture = new Fixture(type);
                        Node load = fixture.Load(offset, size);
                        Check(Evaluate(fixture, load, payload) == ByteOracle(payload, offset, size),
                            $"Read {size} bytes at {offset} from {type}");
                    }
        }
        var enumeration = new Fixture(Il2CppTypeEnum.U8, enumeration: true);
        Check(Evaluate(enumeration, enumeration.Load(4, 4), 0xABCDEF0123456789UL) == 0xABCDEF01,
            "Enum backing fields preserve their underlying raw bits");
    }

    private static void WidthChains()
    {
        foreach (int from in new[] { 8, 16, 32 })
            foreach (int to in new[] { 32, 64 }.Where(x => x > from))
                foreach (bool signed in new[] { false, true })
                    foreach (ulong payload in new[] { 0UL, 0xFFFFFFFFFFFFFFFFUL, 0x1234FFFF80008000UL, 0x0102030405060708UL })
                    {
                        var fixture = new Fixture();
                        Node load = fixture.Load(1, from / 8);
                        Node extended = fixture.Cast(load, signed ? Op.SExt : Op.ZExt, to);
                        ulong original = ByteOracle(payload, 1, from / 8);
                        ulong expected = signed ? from switch
                        {
                            8 => unchecked((ulong)(long)(sbyte)original),
                            16 => unchecked((ulong)(long)(short)original),
                            _ => unchecked((ulong)(long)(int)original)
                        } : original;
                        Check(Evaluate(fixture, extended, payload) == (expected & Mask(to)),
                            $"{(signed ? "Signed" : "Zero")} extension {from} to {to}");
                    }
        foreach (ulong payload in new[] { 0UL, 0x8000000000000000UL, 0xFF01000000000000UL, ulong.MaxValue })
        {
            var fixture = new Fixture();
            Node load = fixture.Load(4, 4);
            Node narrow = fixture.Cast(load, Op.Trunc, 8);
            Node signed = fixture.Cast(narrow, Op.SExt, 64);
            Check(Evaluate(fixture, signed, payload) == unchecked((ulong)(long)(sbyte)ByteOracle(payload, 4, 1)),
                "Truncation before sign extension preserves the narrowed sign bit");
        }
        foreach (ulong payload in new[] { 0UL, 0x100UL, 0x200UL, 0xFF00UL })
        {
            var fixture = new Fixture();
            Node bit = fixture.Cast(fixture.Load(1, 1), Op.Trunc, 1);
            Node extended = fixture.Cast(bit, Op.SExt, 64);
            ulong expected = (ByteOracle(payload, 1, 1) & 1) == 0 ? 0UL : ulong.MaxValue;
            Check(Evaluate(fixture, extended, payload) == expected, "One-bit sign extension is zero or all ones");
        }
    }

    private static void SnapshotAndCopyMeaning()
    {
        var fixture = new Fixture();
        Node load = fixture.Load(3, 1);
        Node widened = fixture.Cast(load, Op.ZExt, 64);
        object original = fixture.Meaning(load);
        Check(original.GetType().Name == "SChunk", "A partial field read retains the existing chunk semantic");
        HExpr first = fixture.Value(widened), second = fixture.Value(load);
        Check(ReferenceEquals(original, fixture.Meaning(load)) && ReferenceEquals(original, fixture.Meaning(widened)),
            "Numeric consumers do not rewrite the chunk used by existing CopyChunk");
        Check(fixture.Block.Statements.Count == 1, "Repeated consumers do not reread the original struct");
        var state = new State(); state.Source[fixture.Field] = 0x1122334455667788UL; state.Capture(fixture.Block);
        state.Source[fixture.Field] = 0;
        Check(state.Eval(first) == 0x55 && state.Eval(second) == 0x55, "Later source mutation cannot change captured bits");
        Check(state.SourceReads == 1, "Original owner is evaluated exactly once");
        Check(fixture.Method.Problems.Count == 0, "Snapshot checks preserve a clean diagnostic result");
    }

    private static void Rejections()
    {
        void Reject(Fixture fixture, int offset, int size, string name)
        {
            HExpr value = fixture.Value(fixture.Load(offset, size));
            Check(value is HOpaque && fixture.Method.Problems.Count != 0, name + " remains an explicit gap");
        }
        Reject(new Fixture(Il2CppTypeEnum.U4, adjacent: true), 2, 4, "Cross-field bytes");
        Reject(new Fixture(Il2CppTypeEnum.U8, overlapping: true), 3, 1, "Ambiguous union");
        Reject(new Fixture(Il2CppTypeEnum.Object), 1, 1, "Object-reference bytes");
        Reject(new Fixture(Il2CppTypeEnum.I), 1, 1, "Native-sized integer");
        Reject(new Fixture(Il2CppTypeEnum.R8), 1, 1, "Floating field outside this patch");
        var unknown = new Fixture(); unknown.Analysis.Layouts.Of(unknown.Struct.Sig).Known = false;
        Reject(unknown, 1, 1, "Unknown owner layout");

        var mismatch = new Fixture(); Node load = mismatch.Load(1, 1); object chunk = mismatch.Meaning(load);
        Node forged = mismatch.Function.NewNode(Op.Param, VT.I8, mismatch.IrBlock); mismatch.Meanings[forged] = chunk;
        Check(mismatch.Value(forged) is HOpaque, "A chunk without the exact load origin cannot acquire numeric meaning");
        var tooWide = new Fixture(); Node actual = tooWide.Load(1, 1);
        Node invalid = tooWide.Cast(actual, Op.ZExt, 8);
        Check(tooWide.Value(invalid) is HOpaque, "Malformed equal-width extension remains explicit");
    }

    private static void EmittedIl()
    {
        foreach (bool enumeration in new[] { false, true })
        {
            var fixture = new Fixture(enumeration: enumeration);
            fixture.Struct.Assembly.Name = "ScalarChunkClr" + Guid.NewGuid().ToString("N");
            fixture.Struct.Assembly.ImageName = fixture.Struct.Assembly.Name + ".dll";
            fixture.Struct.Flags |= TypeDef.Sealed;
            MethodDef caller = fixture.Method.Method;
            caller.ReturnType = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.U8);
            caller.Parameters = [new ParamDef { Name = "value", Position = 0, Type = fixture.Struct.Sig }];
            if (enumeration)
            {
                TypeDef enumType = fixture.Field.Type.Definition!;
                enumType.Flags |= TypeDef.Sealed | 1;
                enumType.Fields = [new FieldDef { DeclaringType = enumType, Name = "value__",
                    Type = enumType.EnumUnderlyingType!, Attrs = 6 | 0x200 | 0x400, Token = 0x04000002, Offset = 16 }];
            }
            Node upper = fixture.Load(4, 4);
            Node wide = fixture.Cast(upper, Op.ZExt, 64);
            Node bit = fixture.Cast(wide, Op.Trunc, 1);
            Node signed = fixture.Cast(bit, Op.SExt, 64);
            HExpr expression = fixture.Value(signed);
            Check(fixture.Method.Problems.Count == 0, "The real IL fixture has no hidden recovery gaps");
            fixture.Block.Statements.Add(new HReturn(expression));

            var emitter = new AssemblyEmitter(fixture.Model); emitter.Build();
            var module = emitter[fixture.Struct].Module;
            // The minimal fixture omits the original mscorlib model; supply the CLR framework
            // base references needed to load its struct/enum definitions, not replacement bodies.
            emitter[fixture.Struct].BaseType = module.ImportReference(typeof(ValueType));
            if (enumeration)
                emitter[fixture.Field.Type.Definition!].BaseType = module.ImportReference(typeof(Enum));
            var output = new BodyEmitter(emitter, fixture.Model);
            string? issue = output.Emit(caller, fixture.Method);
            Check(issue == null, "Actual BodyEmitter accepts 64-to-1-to-64 HIR: " + issue);
            var instructions = emitter[caller].Body.Instructions;
            int andAt = instructions.ToList().FindIndex(x => x.OpCode == OpCodes.And);
            Check(andAt > 0 && instructions[andAt - 1].OpCode == OpCodes.Conv_I8,
                "BodyEmitter widens the Int32 mask before the actual Int64 AND");
            int equalAt = instructions.ToList().FindIndex(x => x.OpCode == OpCodes.Ceq);
            Check(equalAt > 0 && instructions[equalAt - 1].OpCode == OpCodes.Conv_I8,
                "BodyEmitter widens the Int32 zero before the actual Int64 comparison");
            using var stream = new MemoryStream();
            emitter.Assemblies[fixture.Struct.Assembly].Write(stream);
            var loaded = System.Reflection.Assembly.Load(stream.ToArray());
            Type valueType = loaded.GetType("Fixture.Flags", true)!;
            var field = valueType.GetField("packed")!;
            var method = valueType.GetMethod("Read")!;
            foreach (ulong payload in new[] { 0UL, 0x100000000UL, 0x200000000UL, 0xFFFFFFFFFFFFFFFFUL })
            {
                object value = Activator.CreateInstance(valueType)!;
                field.SetValue(value, enumeration ? Enum.ToObject(field.FieldType, payload) : payload);
                ulong actual = (ulong)method.Invoke(null, [value])!;
                ulong expected = (ByteOracle(payload, 4, 1) & 1) == 0 ? 0UL : ulong.MaxValue;
                Check(actual == expected, "Real emitted CLR method preserves scalar/enum subword and sign extension");
            }
        }
    }

    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static int Main(string[] args)
    {
        string? journal = null, report = null; string selection = "integral-slices,width-chains,snapshot-copy,rejections,emitted-il";
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Option value missing");
            switch (args[i])
            {
                case "--group": selection = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group names --journal file.jsonl --report file.json");
            }
        }
        if (journal == null) throw new ArgumentException("--journal is required");
        Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(journal))!);
        var identity = new { fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location), output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location) };
        string key = Convert.ToHexStringLower(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(JsonSerializer.Serialize(identity))));
        var passed = new HashSet<string>();
        if (File.Exists(journal))
            foreach (string line in File.ReadLines(journal).Where(x => !string.IsNullOrWhiteSpace(x)))
            {
                using var doc = JsonDocument.Parse(line); var row = doc.RootElement;
                if (row.GetProperty("identity_key").GetString() == key && row.GetProperty("status").GetString() == "pass")
                    passed.Add(row.GetProperty("group").GetString()!);
            }
        var groups = new Dictionary<string, Action> { ["integral-slices"] = IntegralSlices, ["width-chains"] = WidthChains,
            ["snapshot-copy"] = SnapshotAndCopyMeaning, ["rejections"] = Rejections, ["emitted-il"] = EmittedIl };
        var rows = new List<object>(); bool failed = false;
        foreach (string group in selection.Split(',').Distinct())
        {
            if (!groups.TryGetValue(group, out var run)) throw new ArgumentException("Unknown group " + group);
            int before = assertions; string? error = null; bool skip = passed.Contains(group);
            if (!skip) try { run(); } catch (Exception e) { error = e.ToString(); failed = true; }
            var row = new { identity_key = key, group, status = skip ? "skip-pass" : error == null ? "pass" : "fail",
                assertions = assertions - before, error, utc = DateTime.UtcNow.ToString("O") };
            rows.Add(row); string json = JsonSerializer.Serialize(row); File.AppendAllText(journal, json + Environment.NewLine);
            Console.WriteLine(json);
        }
        string result = JsonSerializer.Serialize(new { suite = "scalar-chunks-v10", identity, assertions, groups = rows,
            scope = "New scalar chunk extraction only; no historical tests, native export or Unity." },
            new JsonSerializerOptions { WriteIndented = true });
        if (report != null) File.WriteAllText(report, result + Environment.NewLine);
        Console.WriteLine(result);
        return failed ? 1 : 0;
    }
}
