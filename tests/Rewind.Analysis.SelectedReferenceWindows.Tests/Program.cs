using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private const string Group = "selected-reference-windows";
    private const string Scope = "Exact selected field windows, real saved-value timing, conservative argument history and a single ordinary eight-byte read. Fixture definitions do not establish native batch acceptance.";
    private static int assertions;
    private static readonly List<string> cases = [];
    private static object Get(object value, string field) => value.GetType().GetField(field, Instance)!.GetValue(value)!;
    private static void Set(object value, string field, object? data) => value.GetType().GetField(field, Instance)!.SetValue(value, data);
    private static object? Invoke(object value, string method, params object?[] args)
    {
        try
        {
            return value.GetType().GetMethods(Instance).Single(m => m.Name == method &&
                m.GetParameters().Length == args.Length).Invoke(value, args);
        }
        catch (TargetInvocationException error) when (error.InnerException != null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(error.InnerException).Throw();
            throw;
        }
    }
    private static object Meaning(string name, params object?[] args) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!,
            Instance, null, args, null)!;
    private static void Check(bool value, string reason)
    {
        assertions++;
        if (!value) throw new InvalidOperationException(reason);
    }

    private static int Main(string[] args)
    {
        string? group = Group, journal = null, report = null;
        var options = new HashSet<string>(StringComparer.Ordinal);
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            if (!options.Add(args[i])) throw new ArgumentException("Duplicate option: " + args[i]);
            switch (args[i])
            {
                case "--group": group = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group, --journal and --report");
            }
        }
        if (args.Length == 0)
        {
            RunCases();
            Console.WriteLine($"SELECTED_REFERENCE_WINDOWS_PASS assertions={assertions} cases={cases.Count}");
            return 0;
        }
        if (group != Group || string.IsNullOrWhiteSpace(journal) || string.IsNullOrWhiteSpace(report))
            throw new ArgumentException("The explicit selected-reference-windows group, journal and new report are required.");
        // Reserve this exact output before any fixture can run. A concurrent invocation with the
        // same report fails here, rather than duplicating work before the final write notices it.
        using var reportStream = new FileStream(report, FileMode.CreateNew, FileAccess.Write, FileShare.None);
        static string Hash(string file) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(file)));
        var identity = new
        {
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(AssemblyEmitter).Assembly.Location),
            cecil_sha256 = Hash(typeof(Mono.Cecil.AssemblyDefinition).Assembly.Location)
        };
        string key = Convert.ToHexStringLower(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(JsonSerializer.Serialize(identity))));
        bool priorPass = false;
        if (File.Exists(journal))
            foreach (string line in File.ReadLines(journal))
            {
                if (string.IsNullOrWhiteSpace(line)) continue;
                using JsonDocument document = JsonDocument.Parse(line);
                JsonElement row = document.RootElement;
                if (row.GetProperty("identity_key").GetString() == key &&
                    row.GetProperty("group").GetString() == group &&
                    row.GetProperty("status").GetString() == "pass") priorPass = true;
            }
        string? error = null;
        if (!priorPass)
            try { RunCases(); }
            catch (Exception exception) { error = exception.ToString(); }
        var result = new
        {
            identity_key = key, group, status = priorPass ? "skip-pass" : error == null ? "pass" : "fail",
            assertions, cases, error, utc = DateTime.UtcNow.ToString("O")
        };
        string json = JsonSerializer.Serialize(result);
        File.AppendAllText(journal, json + Environment.NewLine);
        Console.WriteLine(json);
        JsonSerializer.Serialize(reportStream, new { identity, identity_key = key, groups = new[] { result }, scope = Scope },
            new JsonSerializerOptions { WriteIndented = true });
        return error == null ? 0 : 1;
    }

    private sealed class Image : NativeImage
    {
        private ImageFormat format = ImageFormat.Elf;
        public override ImageFormat Format => format;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read | SectionFlags.Execute));
            for (ulong address = 0x1000; address < 0x1100; address += 4) Word(address, 0xD503201F);
        }
        public void Word(ulong address, uint value) =>
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(address - MemoryBase), 4), value);
        public void Architecture(CpuArch value) => Arch = value;
        public void Container(ImageFormat value) => format = value;
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Root, Payload, Mode, Other;
        public readonly TypeSig I4, I8, Bool;
        public readonly MethodDef Method, Escape;
        public readonly ProgramAnalysis Analysis;
        public readonly Function Function = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        public readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        public readonly HBlock Output = new() { Id = 0 };
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        public readonly Node Basis, Argument, Source, Mask, Condition, Select, Load, Return;
        public Node Address;
        public int RequestedSize = 8;
        public readonly bool FieldCondition;
        public readonly bool Generic;
        public TypeSig PayloadType;
        public IDictionary Meanings => (IDictionary)Get(Builder, "_sem");
        public IDictionary Captures => (IDictionary)Get(Builder, "_capturedValues");
        public HArg Formal => new(0) { Type = Bool };
        public HArg Receiver => new(-1) { Type = Root.Sig };

        public Fixture(string shape = "pair", bool fieldCondition = false, bool generic = false)
        {
            FieldCondition = fieldCondition; Generic = generic;
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            Assembly = new AssemblyModel { Name = "SelectedWindows" + Guid.NewGuid().ToString("N") };
            Assembly.ImageName = Assembly.Name + ".dll";
            TypeDef Type(int index, string name) => new()
            {
                Index = index, Token = 0x02000001U + (uint)index, Assembly = Assembly, Namespace = "Fixture",
                Name = name, IsValueType = true, Flags = 1 | TypeDef.Sealed | TypeDef.SequentialLayout
            };
            Root = Type(0, "Root"); Payload = Type(1, generic ? "Payload" + (char)96 + "1" : "Payload");
            Mode = Type(2, "Mode"); Mode.IsEnum = true;
            Mode.Flags &= ~TypeDef.LayoutMask; Other = Type(3, "Other");
            foreach (TypeDef type in new[] { Root, Payload, Mode, Other })
            {
                type.Sig = Model.Sigs.TypeDef(type); Assembly.Types.Add(type);
            }
            I4 = Model.Sigs.Primitive(Il2CppTypeEnum.I4); I8 = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            Bool = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
            Mode.EnumUnderlyingType = I4;
            int fieldIndex = 0;
            FieldDef Field(TypeDef owner, string name, TypeSig type, int offset) => new()
            {
                Index = fieldIndex, Token = 0x04000001U + (uint)fieldIndex++, Name = name,
                DeclaringType = owner, Type = type, Offset = offset, Attrs = 6
            };
            Mode.Fields = [Field(Mode, "value__", I4, 16)]; Mode.Fields[0].Attrs = 0x606;
            TypeSig head = Model.Sigs.Pointer(Model.Sigs.Primitive(Il2CppTypeEnum.Void));
            if (shape == "reference") head = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            if (shape == "unknown")
                head = Model.Sigs.GenericParam(new GenericParam { Index = 1, Name = "U", Position = 0 });
            if (generic)
            {
                var parameter = new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = Payload };
                Payload.GenericParameters = [parameter];
                PayloadType = Model.Sigs.GenericInst(Payload, [Bool]);
            }
            else PayloadType = Payload.Sig;
            int Offset(int value) => generic ? 0 : value + 16;
            TypeSig low = shape == "float" ? Model.Sigs.Primitive(Il2CppTypeEnum.R4) :
                shape == "unsigned" ? Model.Sigs.Primitive(Il2CppTypeEnum.U4) : I4;
            TypeSig high = shape == "bool" ? Bool : shape == "wide" ? I8 : Mode.Sig;
            Payload.Fields = [
                Field(Payload, "Head", head, Offset(0)),
                Field(Payload, "Length", low, Offset(8)),
                Field(Payload, "Mode", high, Offset(shape == "gap" ? 16 : shape == "overlap" ? 10 : 12))
            ];
            if (shape == "alias")
                Payload.Fields = [.. Payload.Fields, Field(Payload, "Alias", I4, Offset(8))];
            if (shape is "overlap" or "alias")
                Payload.Flags = (Payload.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout;
            if (shape == "tail-padding") Payload.Sizes = new RawTypeSizes(40, 24, 0, 0);
            Other.Fields = [
                Field(Other, "Head", head, 16), Field(Other, "Length", I4, 24), Field(Other, "Mode", Mode.Sig, 28)
            ];
            Root.Fields = [
                Field(Root, "First", PayloadType, 16),
                Field(Root, "Second", shape == "different-parent-type" ? Other.Sig : PayloadType, 32)
            ];
            Method = new MethodDef
            {
                Index = 0, Token = 0x06000001, Name = "Read", DeclaringType = Root, Flags = 6,
                Slot = MethodDef.InvalidSlot, Address = Function.Address, ReturnType = I8,
                Parameters = [new ParamDef { Index = 0, Position = 0, Name = "choose", Type = Bool }]
            };
            Escape = new MethodDef
            {
                Index = 1, Token = 0x06000002, Name = "Escape", DeclaringType = Root, Flags = 6 | MethodDef.Static,
                Slot = MethodDef.InvalidSlot, ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Index = 1, Position = 0, Name = "value", Type = Model.Sigs.ByRef(Bool) }]
            };
            Root.Methods = [Method, Escape];
            Model.Assemblies = [Assembly]; Model.Types = [Root, Payload, Mode, Other];
            Model.Fields = Model.Types.SelectMany(t => t.Fields).OrderBy(f => f.Index).ToArray();
            Model.Methods = [Method, Escape];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Function.Blocks.Add(Block);
            for (int register = 0; register < 8; register++) Parameter(register);
            Basis = Function.Params[0]; Argument = Function.Params[1];
            if (fieldCondition)
            {
                Node at = Add(Op.Add, VT.I64, Basis, Constant(8));
                Source = Add(Op.Load, VT.I32, at);
                Image.Word(Source.Addr, 0xB9400809); // ldr w9, [x0, #8]
            }
            else Source = Add(Op.Trunc, VT.I32, Argument);
            Mask = Add(Op.And, VT.I32, Source, Constant(1, VT.I32));
            Condition = Add(Op.CmpNe, VT.I1, Mask, Constant(0, VT.I32));
            Select = Add(Op.Select, VT.I64, Condition, Constant(24), Constant(8));
            Address = Add(Op.Add, VT.I64, Basis, Select);
            Load = Add(Op.Load, VT.I64, Address); Load.Addr = 0x1080;
            Image.Word(Load.Addr, 0xF8686815); // ldr x21, [x0, x8]
            Return = Add(Op.Return, VT.None, Load); Return.Addr = 0x1084;
            Builder = new HirBuilder(Analysis, new LiftedMethod
            {
                Function = Function, Method = Method, Abi = Analysis.Abi.For(Method, [], []),
                ClassArguments = [], MethodArguments = [], Normalization = new NormalizeResult()
            });
            Hir = (HMethod)Get(Builder, "_h"); Hir.Blocks.Add(Output);
            ((Dictionary<Block, HBlock>)Get(Builder, "_hblock"))[Block] = Output;
            Set(Builder, "_cur", Output); Set(Builder, "_block", Block);
            Invoke(Builder, "BindParameters"); Refresh();
        }

        public Node Constant(long value, VT type = VT.I64)
        {
            Node node = Function.NewNode(Op.Const, type, null); node.Imm = value; return node;
        }
        public Node Parameter(int register)
        {
            Node node = Function.NewNode(Op.Param, VT.I64, null); node.Imm = register;
            Function.Params[register] = node; return node;
        }
        public Node Add(Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, Block, inputs);
            node.Addr = 0x1010 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(node); return node;
        }
        public void Refresh(bool uses = true)
        {
            Set(Builder, "_cfg", new Cfg(Function));
            if (uses)
            {
                var table = (Dictionary<Node, List<Node>>)Get(Builder, "_uses"); table.Clear();
                foreach (var (node, readers) in DeadCode.Uses(Function)) table[node] = readers;
            }
            var positions = (Dictionary<Node, int>)Get(Builder, "_position"); positions.Clear();
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
            Set(Builder, "_node", Load); Set(Builder, "_cur", Output); Set(Builder, "_block", Block);
        }
        public object Resolve() => Invoke(Builder, "ResolveMemoryPlace", Address, RequestedSize, Load)!;
        public HExpr Read()
        {
            object sem = Invoke(Builder, "LoadSem", Load)!;
            Check(sem.GetType().Name == "SVal", "The real LoadSem entry yields one scalar value");
            return (HExpr)Get(sem, "Expr");
        }
        public HLocal Capture(Node node)
        {
            Refresh();
            Set(Builder, "_node", node); Set(Builder, "_block", node.Block);
            Set(Builder, "_cur", ((Dictionary<Block, HBlock>)Get(Builder, "_hblock"))[node.Block!]);
            Invoke(Builder, "Materialize", node);
            Refresh();
            Check(Captures.Contains(node), "Actual Materialize records the capture, without a seeded proof verdict");
            return (HLocal)Get(Meanings[node]!, "Expr");
        }
        public HAssign CaptureAssignment(Node node)
        {
            HLocal saved = (HLocal)Get(Meanings[node]!, "Expr");
            return Hir.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Single(s =>
                s.Target is HLocal local && ReferenceEquals(local.Variable, saved.Variable));
        }
        public void MaterializeRead()
        {
            Invoke(Builder, "Materialize", Load);
            HExpr value = (HExpr)Get(Meanings[Load]!, "Expr");
            Output.Statements.Add(new HReturn(value));
        }
        public HBlock PriorBlock(params HStmt[] statements)
        {
            var earlier = new HBlock { Id = Hir.Blocks.Count };
            earlier.Statements.AddRange(statements); Hir.Blocks.Insert(0, earlier); return earlier;
        }
        public Node InsertBefore(Node before, Op op, VT type, params Node[] inputs)
        {
            Node node = Add(op, type, inputs); Block.Nodes.Remove(node);
            Block.Nodes.Insert(Block.Nodes.IndexOf(before), node); Refresh(); return node;
        }
        public HCall Escaping(HExpr value) => new()
        {
            Method = Escape, Type = Escape.ReturnType, Arguments = [value]
        };
        public HExpr ReadExpression() => (HExpr)Invoke(Builder, "IntValue", Select)!;
        public void CachedExpression(HExpr expression) => Meanings[Select] = Meaning("SVal", expression);
        public void PredecessorSource()
        {
            var prefix = new Block { Id = 1, Start = Function.Address, End = Source.Addr + 4 };
            Block.Start = prefix.End;
            int count = Block.Nodes.IndexOf(Source) + 1;
            Node[] moved = Block.Nodes.Take(count).ToArray(); Block.Nodes.RemoveRange(0, count);
            foreach (Node node in moved) { node.Block = prefix; prefix.Nodes.Add(node); }
            prefix.Succs.Add(Block); Block.Preds.Add(prefix); Function.Blocks.Insert(0, prefix);
            var output = new HBlock { Id = 1 }; Hir.Blocks.Insert(0, output);
            ((Dictionary<Block, HBlock>)Get(Builder, "_hblock"))[prefix] = output;
            Refresh();
        }
    }

    private sealed class UnknownExpression : HExpr { }
    private sealed class UnknownStatement : HStmt { }

    private static bool WideWindow(object place) =>
        place.GetType().Name == "PLocation" &&
        place.GetType().GetProperty("Location", Instance)!.GetValue(place) is HDeref
        {
            Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 },
            Pointer: HBinary { Left: HSelect { WhenTrue: HAddressOf, WhenFalse: HAddressOf } },
            Unaligned: true
        };

    private static HSelect PointerSelection(HExpr read)
    {
        Check(read is HDeref { Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 }, Unaligned: true },
            "The read is the original eight-byte scalar, not two field values");
        Check(((HDeref)read).Pointer is HBinary { Op: HBinaryOp.Add, Right: HConst { Value: 0L } },
            "The existing byte-window wrapper is retained");
        return (HSelect)((HBinary)((HDeref)read).Pointer).Left;
    }

    private static Fixture Accept(string name, Fixture fixture)
    {
        string native = fixture.Function.Dump();
        int statements = fixture.Hir.Blocks.Sum(b => b.Statements.Count);
        Check(WideWindow(fixture.Resolve()), name + " reaches the new bridge through real ResolvePlace");
        HExpr read = fixture.Read(); HSelect selected = PointerSelection(read);
        Check(selected.Condition is HCompare { Op: HCompareOp.Eq, Right: HConst { Value: 24L } },
            name + " consumes the complete original index instead of recomputing its condition");
        Check(fixture.Hir.Problems.Count == 0, name + " adds no unproved marker");
        Check(statements == fixture.Hir.Blocks.Sum(b => b.Statements.Count),
            name + " resolution emits no speculative statements");
        Check(native == fixture.Function.Dump(), name + " keeps source nodes and uses intact");
        cases.Add(name); return fixture;
    }

    private static void Reject(string name, Action<Fixture>? mutate = null, string shape = "pair",
        bool fieldCondition = false, Action<Fixture>? inspect = null)
    {
        var fixture = new Fixture(shape, fieldCondition); mutate?.Invoke(fixture);
        string native = fixture.Function.Dump();
        HStmt[] statements = fixture.Hir.Blocks.SelectMany(b => b.Statements).ToArray();
        HVar[] locals = fixture.Hir.Locals.ToArray();
        object place = fixture.Resolve();
        Check(!WideWindow(place), name + " does not admit a selected wide field view");
        Check(place.GetType().Name == (fixture.RequestedSize == 4 ? "PLocation" : "PUnknown"),
            name + " keeps the original unresolved boundary, except the existing narrow scalar rule");
        Check(statements.SequenceEqual(fixture.Hir.Blocks.SelectMany(b => b.Statements)),
            name + " refusal adds no HIR statement, store or capture");
        Check(locals.SequenceEqual(fixture.Hir.Locals), name + " refusal creates no speculative local");
        Check(native == fixture.Function.Dump(), name + " refusal does not rewrite or add source nodes");
        inspect?.Invoke(fixture);
        cases.Add(name);
    }

    // Independent byte oracle: taking an address records no read. Only evaluating an actual field or
    // HDeref does. This catches splitting, rereading a condition, and touching the unselected arm.
    private sealed class Memory(Fixture fixture)
    {
        public readonly byte[] Bytes = Enumerable.Range(0, 64).Select(i => (byte)(i * 37 + 19)).ToArray();
        public readonly Dictionary<HVar, ulong> Locals = [];
        public readonly List<(int Offset, int Size)> Reads = [];
        public bool Choice;
        private int Size(TypeSig? type) => fixture.Analysis.Layouts.SizeOf(type!).Size;
        public int Location(HExpr expression) => expression switch
        {
            HArg { Index: -1 } => 0,
            HField { Object: { } parent } field => Location(parent) +
                fixture.Analysis.Layouts.Of(parent.Type!).Fields.Single(s => ReferenceEquals(s.Field, field.Field)).Offset,
            HDeref dereference => checked((int)Eval(dereference.Pointer)),
            _ => throw new InvalidOperationException("Unexpected address " + expression.GetType().Name)
        };
        public ulong At(int offset, int size)
        {
            ulong result = 0;
            for (int i = 0; i < size; i++) result |= (ulong)Bytes[offset + i] << (8 * i);
            return result;
        }
        public void Put(int offset, int size, ulong value)
        {
            for (int i = 0; i < size; i++) Bytes[offset + i] = (byte)(value >> (8 * i));
        }
        public ulong Eval(HExpr expression)
        {
            switch (expression)
            {
                case HConst constant: return unchecked((ulong)Convert.ToInt64(constant.Value));
                case HArg { Index: 0 }: return Choice ? 1UL : 0UL;
                case HArg { Index: -1 }: return 0;
                case HLocal local: return Locals[local.Variable];
                case HAddressOf address: return (ulong)Location(address.Target);
                case HField or HDeref:
                    int offset = Location(expression), size = Size(expression.Type);
                    Reads.Add((offset, size)); return At(offset, size);
                case HSelect select: return Eval(Eval(select.Condition) != 0 ? select.WhenTrue : select.WhenFalse);
                case HCompare compare:
                    ulong left = Eval(compare.Left), right = Eval(compare.Right);
                    return compare.Op switch
                    {
                        HCompareOp.Eq => left == right ? 1UL : 0UL,
                        HCompareOp.Ne => left != right ? 1UL : 0UL,
                        _ => throw new InvalidOperationException("Unexpected comparison")
                    };
                case HBinary binary:
                    ulong a = Eval(binary.Left), b = Eval(binary.Right);
                    return binary.Op switch
                    {
                        HBinaryOp.Add => unchecked(a + b), HBinaryOp.And => a & b, HBinaryOp.Or => a | b,
                        HBinaryOp.Xor => a ^ b, _ => throw new InvalidOperationException("Unexpected arithmetic")
                    };
                case HUnary { Op: HUnaryOp.LogicalNot } unary: return Eval(unary.Operand) == 0 ? 1UL : 0UL;
                case HConv conversion:
                    ulong value = Eval(conversion.Operand);
                    return conversion.Kind switch
                    {
                        HConvKind.I1 => unchecked((ulong)(sbyte)value), HConvKind.U1 => (byte)value,
                        HConvKind.I2 => unchecked((ulong)(short)value), HConvKind.U2 => (ushort)value,
                        HConvKind.I4 => unchecked((ulong)(int)value), HConvKind.U4 => (uint)value,
                        HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U => value,
                        _ => throw new InvalidOperationException("Unexpected conversion")
                    };
                default: throw new InvalidOperationException("Unexpected expression " + expression.GetType().Name);
            }
        }
        public void Run(IEnumerable<HStmt> statements)
        {
            foreach (HStmt statement in statements)
            {
                if (statement is not HAssign assignment) throw new InvalidOperationException("Unexpected statement");
                ulong value = Eval(assignment.Value);
                if (assignment.Target is HLocal local) Locals[local.Variable] = value;
                else if (assignment.Target is HArg { Index: 0 }) Choice = value != 0;
                else Put(Location(assignment.Target), Size(assignment.Target.Type), value);
            }
        }
    }

    private static void CheckSingleRead(Fixture fixture, string name)
    {
        HExpr read = fixture.Read();
        foreach (bool choice in new[] { false, true })
        {
            var memory = new Memory(fixture) { Choice = choice };
            memory.Run(fixture.Hir.Blocks.SelectMany(b => b.Statements));
            int at = choice ? 24 : 8; ulong expected = memory.At(at, 8);
            Check(memory.Eval(read) == expected, name + " preserves all eight original bytes");
            Check(memory.Reads.SequenceEqual(new[] { (at, 8) }),
                name + " performs one eight-byte read from only the selected fields");
        }
    }

    private static void CheckClr(Fixture fixture, string name)
    {
        fixture.MaterializeRead();
        var emitter = new AssemblyEmitter(fixture.Model);
        using var coreLibrary = EmissionCoreLibrary.Attach(fixture.Model, emitter);
        void Stage(string stage, params object[] arguments) =>
            typeof(AssemblyEmitter).GetMethod(stage, Instance)!.Invoke(emitter, arguments);
        Stage("CreateAssemblies"); Stage("CreateTypeShells"); Stage("MarkPrimitives");
        foreach (TypeDef type in fixture.Model.Types)
            emitter[type].BaseType = emitter[type].Module.ImportReference(type.IsEnum ? typeof(Enum) : typeof(ValueType));
        foreach (TypeDef type in fixture.Model.Types) Stage("DefineHierarchy", type);
        foreach (TypeDef type in fixture.Model.Types) Stage("DefineMembers", type);
        foreach (TypeDef type in fixture.Model.Types) Stage("DefineOverrides", type);
        Stage("DefineAttributes");
        // Synthetic CLR bases are assigned before importing closed field signatures.
        // Verify the resulting value/class discriminator, definition and generic argument.
        if (fixture.PayloadType is GenericInstSig payload)
            foreach (FieldDef field in fixture.Root.Fields)
                Check(emitter[field].FieldType is Mono.Cecil.GenericInstanceType instance &&
                    instance.IsValueType == payload.IsValueType &&
                    ReferenceEquals(instance.ElementType, emitter[payload.Definition]) &&
                    instance.GenericArguments.Count == 1 &&
                    instance.GenericArguments[0].MetadataType == Mono.Cecil.MetadataType.Boolean,
                    name + " closed field signature keeps its original value type, definition and Boolean argument");
        foreach (TypeDef type in new[] { fixture.Root, fixture.Payload, fixture.Other })
            emitter[type].BaseType = emitter[type].Module.ImportReference(typeof(ValueType));
        emitter[fixture.Mode].BaseType = emitter[fixture.Mode].Module.ImportReference(typeof(Enum));
        Check(new BodyEmitter(emitter, fixture.Model).Emit(fixture.Method, fixture.Hir) == null,
            name + " actual recovered managed-byref body emits");
        var emitted = emitter[fixture.Root].Methods.Single(m => m.Name == fixture.Method.Name);
        var indirectReads = emitted.Body.Instructions.Where(i => i.OpCode.Code is
            Mono.Cecil.Cil.Code.Ldobj or Mono.Cecil.Cil.Code.Ldind_I or
            Mono.Cecil.Cil.Code.Ldind_I1 or Mono.Cecil.Cil.Code.Ldind_U1 or
            Mono.Cecil.Cil.Code.Ldind_I2 or Mono.Cecil.Cil.Code.Ldind_U2 or
            Mono.Cecil.Cil.Code.Ldind_I4 or Mono.Cecil.Cil.Code.Ldind_U4 or
            Mono.Cecil.Cil.Code.Ldind_I8 or Mono.Cecil.Cil.Code.Ldind_R4 or
            Mono.Cecil.Cil.Code.Ldind_R8 or Mono.Cecil.Cil.Code.Ldind_Ref).ToArray();
        // ldobj Int64/UInt64 and ldind.i8 each read one eight-byte integer at the selected
        // address. Do not require one encoding, or accept another ldobj operand by name alone.
        Check(indirectReads is [var read] && (read.OpCode.Code == Mono.Cecil.Cil.Code.Ldind_I8 ||
            read.OpCode.Code == Mono.Cecil.Cil.Code.Ldobj && read.Operand is Mono.Cecil.TypeReference operand &&
            (operand.MetadataType == Mono.Cecil.MetadataType.Int64 && operand.FullName == "System.Int64" ||
             operand.MetadataType == Mono.Cecil.MetadataType.UInt64 && operand.FullName == "System.UInt64")),
            name + " IL retains one eight-byte integer indirect load");
        Check(!emitted.Body.Instructions.Any(i => i.OpCode.Code is Mono.Cecil.Cil.Code.Ldind_I4 or Mono.Cecil.Cil.Code.Ldind_U4),
            name + " IL does not split the original access into two four-byte reads");
        using var stream = new MemoryStream(); emitter.Assemblies[fixture.Assembly].Write(stream);
        var assembly = System.Reflection.Assembly.Load(stream.ToArray());
        Type root = assembly.GetType("Fixture.Root", true)!;
        Type mode = assembly.GetType("Fixture.Mode", true)!;
        object receiver = Activator.CreateInstance(root)!;
        FieldInfo first = root.GetField("First")!, second = root.GetField("Second")!;
        object A = Activator.CreateInstance(first.FieldType)!, B = Activator.CreateInstance(second.FieldType)!;
        first.FieldType.GetField("Length")!.SetValue(A, unchecked((int)0x89ABCDEF));
        first.FieldType.GetField("Mode")!.SetValue(A, Enum.ToObject(mode, 0x12345678));
        second.FieldType.GetField("Length")!.SetValue(B, 0x76543210);
        second.FieldType.GetField("Mode")!.SetValue(B, Enum.ToObject(mode, unchecked((int)0xFEDCBA98)));
        first.SetValue(receiver, A); second.SetValue(receiver, B);
        MethodInfo method = root.GetMethod("Read")!;
        Check((long)method.Invoke(receiver, [false])! == 0x1234567889ABCDEFL,
            name + " CLR reads both false-arm words as one value");
        Check((long)method.Invoke(receiver, [true])! == unchecked((long)0xFEDCBA9876543210UL),
            name + " CLR reads both true-arm words as one value");
        cases.Add(name + "_clr");
    }

    private static void RunCases()
    {
        Fixture plain = Accept("exact_inline_field_pairs", new Fixture());
        CheckSingleRead(plain, "exact_inline_field_pairs");
        CheckClr(plain, "exact_inline_field_pairs");
        Fixture generic = Accept("generic_registration_zeros_derive_independent_layout", new Fixture(generic: true));
        Check(generic.Payload.Fields.All(f => f.Offset == 0), "Original generic registration zeros remain unchanged");
        CheckSingleRead(generic, "generic_registration_zeros_derive_independent_layout");
        CheckClr(generic, "generic_registration_zeros_derive_independent_layout");
        CheckSingleRead(Accept("unsigned_integer_fields", new Fixture("unsigned")), "unsigned_integer_fields");
        var commuted = new Fixture(); commuted.Address.In = [commuted.Select, commuted.Basis]; commuted.Refresh();
        CheckSingleRead(Accept("commuted_exact_address_add", commuted), "commuted_exact_address_add");
        var earlierPure = new Fixture(); earlierPure.PredecessorSource();
        CheckSingleRead(Accept("dominating_pure_parameter_conversion", earlierPure), "dominating_pure_parameter_conversion");

        var captured = new Fixture(); HLocal saved = captured.Capture(captured.Select);
        Accept("whole_select_keeps_real_saved_barrier", captured);
        HSelect chosen = PointerSelection(captured.Read());
        Check(chosen.Condition is HCompare { Left: HLocal chosenSaved } &&
            ReferenceEquals(chosenSaved.Variable, saved.Variable), "Pointer choice consumes Saved, never capture.Before");
        CheckSingleRead(captured, "whole_select_keeps_real_saved_barrier");
        var capturedSource = new Fixture(fieldCondition: true);
        capturedSource.PredecessorSource(); capturedSource.Capture(capturedSource.Source);
        Node changed = capturedSource.InsertBefore(capturedSource.Select, Op.Store, VT.None,
            capturedSource.Source.In[0], capturedSource.Constant(0, VT.I32));
        capturedSource.Image.Word(changed.Addr, 0xB900081F); // str wzr, [x0, #8]
        Set(capturedSource.Builder, "_node", changed);
        Invoke(capturedSource.Builder, "EmitStore", changed); capturedSource.Refresh();
        Accept("memory_condition_saved_before_real_store", capturedSource);
        var oracle = new Memory(capturedSource);
        oracle.Put(8, 4, 1); ulong expectedSecond = oracle.At(24, 8);
        oracle.Run(capturedSource.Hir.Blocks.SelectMany(b => b.Statements));
        Check(oracle.At(8, 4) == 0 && oracle.Eval(capturedSource.Read()) == expectedSecond,
            "The selected index uses the old captured condition after the actual source field changes");
        Check(oracle.Reads.SequenceEqual(new[] { (8, 4), (24, 8) }),
            "The condition loads once at capture and the original wide read loads once at its use");

        Reject("uncaptured_memory_condition", fieldCondition: true);
        Reject("earlier_argument_assignment", f => f.Output.Statements.Add(new HAssign(f.Formal, new HConst(false, f.Bool))));
        Reject("earlier_argument_read", f => f.Output.Statements.Add(new HAssign(
            new HLocal(f.Hir.NewLocal(f.Bool)) { Type = f.Bool }, f.Formal)));
        Reject("earlier_argument_address_escape", f => f.Output.Statements.Add(new HEval(f.Escaping(
            new HAddressOf(f.Formal) { Type = f.Model.Sigs.ByRef(f.Bool) }))));
        Reject("argument_escape_in_another_hir_block", f => f.PriorBlock(new HEval(f.Escaping(
            new HAddressOf(f.Formal) { Type = f.Model.Sigs.ByRef(f.Bool) }))));
        Reject("argument_write_in_another_hir_block", f => f.PriorBlock(new HAssign(f.Formal, new HConst(true, f.Bool))));
        Reject("nested_receiver_argument_use", f => f.Output.Statements.Add(new HEval(new HCall
        {
            Method = f.Escape, Type = f.Escape.ReturnType,
            This = new HAddressOf(f.Formal) { Type = f.Model.Sigs.ByRef(f.Bool) }
        })));
        Reject("opaque_indirect_argument_address_escape", f => f.Output.Statements.Add(new HEval(
            new HOpaque("indirect_call", new HAddressOf(f.Formal) { Type = f.Model.Sigs.ByRef(f.Bool) }))));
        Reject("unknown_prior_expression", f => f.PriorBlock(new HEval(new UnknownExpression())));
        Reject("unknown_prior_statement", f => f.PriorBlock(new UnknownStatement()));
        Reject("opaque_prior_expression", f => f.PriorBlock(new HEval(new HOpaque("unknown_effect"))));
        Reject("cached_delegate_has_unvisited_cache", f => f.PriorBlock(new HEval(new HCachedDelegate(
            new HField { Object = f.Receiver, Field = f.Root.Fields[0], Type = f.PayloadType },
            new HNewObject { Constructor = f.Method, Type = f.Root.Sig }))));

        Reject("ordinary_local_is_not_a_capture", f =>
        {
            f.CachedExpression(new HLocal(f.Hir.NewLocal(f.I8)) { Type = f.I8 });
        });
        Reject("capture_dictionary_entry_missing", f => { f.Capture(f.Select); f.Captures.Remove(f.Select); });
        Reject("capture_saving_assignment_missing", f => { f.Capture(f.Select); f.Output.Statements.Clear(); });
        Reject("capture_saved_value_rewritten", f =>
        {
            HLocal local = f.Capture(f.Select);
            f.Output.Statements.Add(new HAssign(new HLocal(local.Variable) { Type = f.I8 }, new HConst(8L, f.I8)));
        });
        Reject("capture_address_escaped", f =>
        {
            HLocal local = f.Capture(f.Select);
            f.Output.Statements.Add(new HEval(f.Escaping(new HAddressOf(local) { Type = f.Model.Sigs.ByRef(f.I8) })));
        });
        Reject("capture_address_taken_flag", f => f.Capture(f.Select).Variable.AddressTaken = true);
        Reject("capture_rewrite_in_other_hir_block", f =>
        {
            HLocal local = f.Capture(f.Select);
            f.PriorBlock(new HAssign(new HLocal(local.Variable) { Type = f.I8 }, new HConst(8L, f.I8)));
        });
        Reject("capture_already_consumed", f =>
        {
            HLocal local = f.Capture(f.Select);
            f.Output.Statements.Add(new HAssign(new HLocal(f.Hir.NewLocal(f.I8)) { Type = f.I8 }, local));
        });
        Reject("capture_original_value_mismatch", f =>
        {
            f.Capture(f.Select); f.CaptureAssignment(f.Select).Value = new HConst(24L, f.I8);
        });
        Reject("capture_original_address_mismatch", f =>
        {
            f.Capture(f.Select); f.CaptureAssignment(f.Select).Address += 4;
        });
        Reject("capture_current_semantic_mismatch", f =>
        {
            HLocal local = f.Capture(f.Select);
            f.Meanings[f.Select] = Meaning("SVal", new HLocal(local.Variable) { Type = f.I8 });
        });
        Reject("two_capture_definitions_share_saved_variable", f =>
        {
            f.Capture(f.Select); f.Captures[f.Mask] = f.Captures[f.Select];
        });
        Reject("held_select_not_released_by_probe", f =>
        {
            f.ReadExpression();
            ((IDictionary)Get(f.Builder, "_heldProblems"))[f.Select] = new List<string> { "held" };
            // An existing peek must retain held facts. The bridge itself may not release them.
            Set(f.Builder, "_peeking", 1);
        }, inspect: f => Check(((IDictionary)Get(f.Builder, "_heldProblems")).Contains(f.Select),
            "The failed bridge does not release the held select"));
        Reject("unchecked_field_in_cached_index_tree", f =>
        {
            HExpr index = f.ReadExpression();
            ((HSelect)index).Condition = new HField { Object = f.Receiver, Field = f.Root.Fields[0], Type = f.Bool };
        });
        Reject("checked_conversion_in_cached_tree", f =>
        {
            var index = (HSelect)f.ReadExpression();
            index.Condition = new HConv(HConvKind.OvfI1, f.Formal) { Type = f.Bool };
        });
        Reject("division_in_cached_tree", f =>
        {
            var index = (HSelect)f.ReadExpression();
            index.Condition = new HBinary(HBinaryOp.Div, f.Formal, new HConst(0, f.I4)) { Type = f.Bool };
        });
        Reject("unexplained_call_in_cached_tree", f =>
        {
            var index = (HSelect)f.ReadExpression();
            index.Condition = new HCall { Method = f.Method, Type = f.Bool, Arguments = [f.Formal] };
        });
        Reject("uncaptured_call_result_with_pure_cached_view", f =>
        {
            Node call = f.InsertBefore(f.Source, Op.Call, VT.None);
            call.Aux = new CallInfo { Target = 0x1800 };
            f.Source.Op = Op.Proj; f.Source.In = [call];
            f.Meanings[f.Source] = Meaning("SVal", f.Formal); f.Refresh();
        });
        Reject("unexplained_pure_ir_opcode", f =>
        {
            f.ReadExpression(); f.Mask.Op = Op.DivU;
        });

        Reject("floating_pair_field", shape: "float");
        Reject("boolean_pair_field", shape: "bool");
        Reject("eight_byte_high_field", shape: "wide");
        Reject("hole_inside_window", shape: "gap");
        Reject("overlapping_pair", shape: "overlap");
        Reject("alias_overlapping_field", shape: "alias");
        Reject("parent_tail_padding", shape: "tail-padding");
        Reject("managed_reference_parent", shape: "reference");
        Reject("unknown_parent_layout", shape: "unknown");
        Reject("different_inline_parent_types", shape: "different-parent-type");
        Reject("missing_layout_fact", f => f.Analysis.Layouts.Of(f.PayloadType).Known = false);

        Reject("single_use_index_required", f =>
        {
            f.Add(Op.Store, VT.None, f.Constant(0x1800), f.Select); f.Refresh();
        });
        Reject("single_use_address_required", f =>
        {
            f.Add(Op.Store, VT.None, f.Address, f.Constant(0)); f.Refresh();
        });
        Reject("stale_uses_table_cannot_hide_consumer", f =>
        {
            f.Add(Op.Store, VT.None, f.Constant(0x1800), f.Select); f.Refresh(uses: false);
        });
        Reject("same_block_effect_before_read", f => f.InsertBefore(f.Address, Op.Store, VT.None, f.Constant(0x1800), f.Constant(0)));
        Reject("same_block_load_before_read", f => f.InsertBefore(f.Address, Op.Load, VT.I64, f.Constant(0x1800)));
        Reject("protected_scope", f => f.Block.Scope = 0);
        Reject("function_has_exception_region", f => f.Function.TryRegions.Add(new TryRegionInfo { Index = 0 }));
        Reject("select_in_another_block", f =>
        {
            f.PredecessorSource();
            Block prefix = f.Function.Entry;
            f.Block.Nodes.Remove(f.Select); prefix.Nodes.Add(f.Select); f.Select.Block = prefix; f.Refresh();
        });
        Reject("cyclic_prefix_with_unobserved_previous_iteration", f =>
        {
            f.Block.Preds.Add(f.Block); f.Block.Succs.Add(f.Block); f.Refresh();
        });
        Reject("stale_position_map", f => ((IDictionary)Get(f.Builder, "_position"))[f.Load] = 0);
        Reject("missing_cfg_context", f => Set(f.Builder, "_cfg", null));
        Reject("different_current_node", f => Set(f.Builder, "_node", f.Select));
        Reject("missing_output_block", f => f.Hir.Blocks.Clear());
        Reject("equal_offsets", f => f.Select.In[2] = f.Select.In[1]);
        Reject("nonconstant_offset", f => f.Select.In[2] = f.Argument);
        Reject("partial_width_select", f => f.Select.Type = VT.I32);
        Reject("select_with_unexplained_auxiliary", f => f.Select.Aux = "unknown");
        Reject("narrow_read_keeps_old_rules", f => { f.RequestedSize = 4; f.Load.Type = VT.I32; });
        Reject("store_is_not_a_read", f => { f.Load.Op = Op.Store; f.Load.Type = VT.None; f.Load.In = [f.Address, f.Constant(0)]; });
        Reject("scaled_offset_is_out_of_scope", f =>
        {
            Node scale = f.InsertBefore(f.Address, Op.Mul, VT.I64, f.Select, f.Constant(2));
            f.Address.In[1] = scale; f.Refresh();
        });
        Reject("additional_displacement_is_out_of_scope", f =>
        {
            Node old = f.Address;
            f.Address = f.InsertBefore(f.Load, Op.Add, VT.I64, old, f.Constant(8));
            f.Load.In[0] = f.Address; f.Refresh();
        });

        Reject("native_pair_load", f => f.Image.Word(f.Load.Addr, 0xA9400415));
        Reject("native_floating_load", f => f.Image.Word(f.Load.Addr, 0xFD400015));
        Reject("native_vector_load", f => f.Image.Word(f.Load.Addr, 0x3DC00015));
        Reject("native_partial_load", f => f.Image.Word(f.Load.Addr, 0xB9400015));
        Reject("native_atomic_load", f => f.Image.Word(f.Load.Addr, 0xC8DFFC15));
        Reject("native_writeback_load", f => f.Image.Word(f.Load.Addr, 0xF8408415));
        Reject("native_store_encoding", f => f.Image.Word(f.Load.Addr, 0xF9000015));
        Reject("function_memory_barrier", f => f.Image.Word(0x1000, 0xD5033BBF));
        Reject("instruction_outside_function", f => f.Load.Addr = f.Function.End);
        Reject("foreign_architecture", f => f.Image.Architecture(CpuArch.X64));
        Reject("foreign_image_format", f => f.Image.Container(ImageFormat.PE));
    }
}
