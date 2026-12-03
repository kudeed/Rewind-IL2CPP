using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static void Check(bool condition, string reason) { assertions++; if (!condition) throw new InvalidOperationException(reason); }
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image(uint[] code)
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", 0x1000, 0x804, SectionFlags.Read | SectionFlags.Execute));
            for (int i = 0; i < code.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i * 4), code[i]);
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(0x800), 0xD4200000);
            FunctionTable.Add(new FunctionRange(0x1000, 0x1000 + (ulong)code.Length * 4, 0));
            FunctionTable.Add(new FunctionRange(0x1800, 0x1804, 0));
        }
    }

    private sealed class Fixture
    {
        public readonly bool Tail12, Forward, Prefix;
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner, Value;
        public readonly MethodDef Run, Consume;
        public readonly ProgramAnalysis Analysis;

        public Fixture(bool tail12, bool forward, bool prefix)
        {
            Tail12 = tail12; Forward = forward; Prefix = prefix;
            int highRegister = prefix ? 2 : 1;
            uint[] code = forward
                ? prefix
                    ? [0xA9BF7BFD, 0xAA0103E0, 0xAA0203E1, 0x940001FD, 0xA8C17BFD, 0xD65F03C0]
                    : [0xA9BF7BFD, 0x940001FF, 0xA8C17BFD, 0xD65F03C0]
                : [tail12 ? 0x93407C00U | ((uint)highRegister << 5) : 0xAA0003E0U | ((uint)highRegister << 16), 0xD65F03C0];
            // Direct: return the second argument word (sign-extend the 12-byte struct's final int).
            // Forward: move both words when preceded by a scalar, then call the known struct consumer.
            var image = new Image(code);
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            string name = "AggregateParameterFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" }; Model.Assemblies = [Assembly];
            TypeDef NewType(int index, string typeName, bool value)
            {
                var t = new TypeDef { Index = index, Assembly = Assembly, Name = typeName, Namespace = "Fixture",
                    Token = 0x02000001U + (uint)index, IsValueType = value,
                    Flags = TypeDef.Sealed | 1 | (value ? TypeDef.SequentialLayout : 0) };
                t.Sig = Model.Sigs.TypeDef(t); Assembly.Types.Add(t); return t;
            }
            Owner = NewType(0, "Operations", false); Value = NewType(1, tail12 ? "Triple" : "Pair", true);
            TypeSig i4 = Model.Sigs.Primitive(Il2CppTypeEnum.I4), i8 = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            TypeSig u8 = Model.Sigs.Primitive(Il2CppTypeEnum.U8);
            Value.Fields = (tail12
                ? new[] { ("A", i4, 0), ("B", i4, 4), ("C", i4, 8) }
                : new[] { ("Low", u8, 0), ("High", u8, 8) })
                .Select((f, i) => new FieldDef { Index = i, DeclaringType = Value, Name = f.Item1, Type = f.Item2,
                    Offset = f.Item3 + 16, Attrs = 6, Token = 0x04000001U + (uint)i }).ToArray();
            TypeSig[] runArgs = prefix ? [i8, Value.Sig] : [Value.Sig];
            MethodDef Method(int index, string methodName, ulong address, TypeSig[] args) => new()
            {
                Index = index, DeclaringType = Owner, Name = methodName, Address = address,
                Token = 0x06000001U + (uint)index, Flags = MethodDef.Static | 6, ImplFlags = 8, Slot = MethodDef.InvalidSlot,
                ReturnType = tail12 ? i8 : u8,
                Parameters = args.Select((t, i) => new ParamDef { Index = index * 3 + i, Position = i, Name = "v" + i, Type = t }).ToArray(),
            };
            Run = Method(0, "Run", 0x1000, runArgs); Consume = Method(1, "Consume", 0x1800, [Value.Sig]);
            Owner.Methods = [Run, Consume]; Model.Types = [Owner, Value]; Model.Fields = Value.Fields; Model.Methods = Owner.Methods;
            Model.MethodsByAddress[Run.Address] = [Run]; Model.MethodsByAddress[Consume.Address] = [Consume];
            Analysis = new ProgramAnalysis(Model, new Helpers());
        }

        public (MethodInfo Run, Type Value) Compile()
        {
            MethodAbi abi = Analysis.Abi.For(Run, [], []);
            AbiParam value = abi.Params.Single(p => p.Role == ParamRole.Argument && p.Type == Value.Sig);
            Check(abi.Known && value.Pass == PassKind.IntegerPair && value.Count == 2 &&
                value.Size == (Tail12 ? 12 : 16) && value.Position == (Prefix ? 1 : 0),
                "The actual ABI assigns both physical registers to the closed 12/16-byte value parameter");
            HMethod hir = new MethodPipeline(Analysis).Recover(Run);
            Console.WriteLine($"tail12={Tail12}, forward={Forward}, prefix={Prefix}");
            Console.WriteLine(HirPrinter.Print(hir));
            Check(hir.Problems.Count == 0, "The complete aggregate parameter has no recovery gaps: " + string.Join("; ", hir.Problems));
            var emitter = new AssemblyEmitter(Model);
            void Stage(string name, params object[] arguments) =>
                typeof(AssemblyEmitter).GetMethod(name, All)!.Invoke(emitter, arguments);
            Stage("CreateAssemblies"); Stage("CreateTypeShells"); Stage("MarkPrimitives");
            foreach (TypeDef type in Model.Types)
                emitter[type].BaseType = emitter[type].Module.ImportReference(type.IsValueType ? typeof(ValueType) : typeof(object));
            foreach (TypeDef type in Model.Types) Stage("DefineHierarchy", type);
            foreach (TypeDef type in Model.Types) Stage("DefineMembers", type);
            foreach (TypeDef type in Model.Types) Stage("DefineOverrides", type);
            Stage("DefineAttributes");
        using var coreLibrary = EmissionCoreLibrary.Attach(Model, emitter);
            string? issue = new BodyEmitter(emitter, Model).Emit(Run, hir);
            Check(issue == null, "Emitted CLR accepts the actual recovered parameter fields: " + issue);
            foreach (var instruction in emitter[Run].Body.Instructions) Console.WriteLine(instruction);

            // Independent callee: read the real fields, so forwarding must preserve both words.
            var body = new Mono.Cecil.Cil.MethodBody(emitter[Consume]); emitter[Consume].Body = body;
            var il = body.GetILProcessor();
            for (int i = 0; i < Value.Fields.Length; i++)
            {
                il.Append(il.Create(OpCodes.Ldarga, emitter[Consume].Parameters[0]));
                il.Append(il.Create(OpCodes.Ldfld, emitter[Value.Fields[i]]));
                if (Tail12) il.Append(il.Create(OpCodes.Conv_I8));
                if (i > 0) il.Append(il.Create(Tail12 ? OpCodes.Add : OpCodes.Xor));
            }
            il.Append(il.Create(OpCodes.Ret));
            using var stream = new MemoryStream(); emitter.Assemblies[Assembly].Write(stream);
            var assembly = System.Reflection.Assembly.Load(stream.ToArray());
            return (assembly.GetType("Fixture.Operations", true)!.GetMethod("Run")!,
                assembly.GetType("Fixture." + Value.Name, true)!);
        }
    }

    private static void AggregateParameterClr()
    {
        foreach (bool tail12 in new[] { false, true })
        foreach (bool forward in new[] { false, true })
        foreach (bool prefix in new[] { false, true })
        {
            var fixture = new Fixture(tail12, forward, prefix);
            var compiled = fixture.Compile();
            foreach (long high in new[] { 1L, -1L, 0L, (long)int.MinValue, (long)int.MaxValue, 0x12345678L })
            {
                object value = Activator.CreateInstance(compiled.Value)!;
                if (tail12)
                {
                    int a = unchecked((int)0x89ABCDEF), b = 0x13579BDF, c = (int)high;
                    compiled.Value.GetField("A")!.SetValue(value, a); compiled.Value.GetField("B")!.SetValue(value, b);
                    compiled.Value.GetField("C")!.SetValue(value, c);
                    long expected = forward ? (long)a + b + c : c;
                    long actual = (long)compiled.Run.Invoke(null, prefix ? [0x1122334455667788L, value] : [value])!;
                    Check(actual == expected, $"The final int survives the two-register parameter (forward={forward}, prefix={prefix}, actual={actual}, expected={expected})");
                }
                else
                {
                    ulong low = 0xFEDCBA9876543210UL, last = unchecked((ulong)high);
                    compiled.Value.GetField("Low")!.SetValue(value, low); compiled.Value.GetField("High")!.SetValue(value, last);
                    ulong expected = forward ? low ^ last : last;
                    ulong actual = (ulong)compiled.Run.Invoke(null, prefix ? [0x1122334455667788L, value] : [value])!;
                    Check(actual == expected, $"Both native words survive the value parameter (forward={forward}, prefix={prefix}, actual={actual}, expected={expected})");
                }
            }
        }
        PhysicalSlotBoundaries();
    }

    private static void PhysicalSlotBoundaries()
    {
        static (Function Function, Func<Node, bool> Leftover) Classify(RegisterModel regs, MethodAbi abi)
        {
            var fn = new Function { Regs = regs };
            for (int r = 0; r < 80; r++) { Node n = fn.NewNode(Op.Param, VT.I64, null); n.Imm = r; fn.Params[r] = n; }
            var predicate = (Func<Node, bool>)typeof(MethodPipeline).GetMethod("Leftovers", All)!.Invoke(null, [fn, abi])!;
            return (fn, predicate);
        }
        var pairAtEnd = new MethodAbi { Params = [new AbiParam(ParamRole.Argument, 0, null, PassKind.IntegerPair, 6, false, 12, 2)] };
        var end = Classify(RegisterModel.Arm64, pairAtEnd);
        Check(!end.Leftover(end.Function.Params[6]) && !end.Leftover(end.Function.Params[7]),
            "An aggregate occupying the last two argument registers keeps its trailing register");
        Check(end.Leftover(end.Function.Params[0]) && end.Leftover(end.Function.Params[8]) &&
            end.Leftover(end.Function.Params[9]) && end.Leftover(end.Function.Params[19]) && !end.Leftover(end.Function.Params[31]),
            "Unused arguments and scratch/saved entry values remain leftovers while the stack pointer does not");
        var withBuffer = new MethodAbi { Params =
            [new AbiParam(ParamRole.ReturnBuffer, -1, null, PassKind.Integer, 8, false, 8),
             new AbiParam(ParamRole.Argument, 0, null, PassKind.FloatAggregate, 16, false, 16, 4)] };
        var buffer = Classify(RegisterModel.Arm64, withBuffer);
        Check(!buffer.Leftover(buffer.Function.Params[8]) && buffer.Leftover(buffer.Function.Params[0]),
            "The dedicated return-buffer register is retained and floating slots do not reserve general registers");
        var stack = Classify(RegisterModel.Arm64, new MethodAbi { Params =
            [new AbiParam(ParamRole.Argument, 0, null, PassKind.IntegerPair, 32, false, 16, 2)] });
        Check(stack.Leftover(stack.Function.Params[0]) && stack.Leftover(stack.Function.Params[1]),
            "A stack-passed aggregate does not claim unrelated register arguments");
        var unknown = Classify(RegisterModel.Arm64, new MethodAbi { Known = false });
        Check(!unknown.Leftover(unknown.Function.Params[0]) && !unknown.Leftover(unknown.Function.Params[7]) &&
            unknown.Leftover(unknown.Function.Params[9]), "Unknown signatures preserve argument registers while retaining scratch classification");
        var shared = Classify(RegisterModel.Win64, new MethodAbi { Params =
            [new AbiParam(ParamRole.Argument, 0, null, PassKind.Integer, 0, false, 8),
             new AbiParam(ParamRole.Argument, 1, null, PassKind.Float, 1, false, 4),
             new AbiParam(ParamRole.Argument, 2, null, PassKind.Indirect, 2, false, 16)] });
        Check(!shared.Leftover(shared.Function.Params[1]) && !shared.Leftover(shared.Function.Params[8]) &&
            shared.Leftover(shared.Function.Params[2]) && shared.Leftover(shared.Function.Params[9]),
            "Win64 keeps its original shared-position integer/float/indirect classification");
    }

    private static int Main(string[] args)
    {
        string group = "aggregate-parameter-clr"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group aggregate-parameter-clr and/or --report <file>");
        }
        if (group != "aggregate-parameter-clr") throw new ArgumentException("Unknown group " + group);
        try { AggregateParameterClr(); passed.Add(group); }
        catch (Exception e) { failed.Add(group + ": " + e.Message); Console.Error.WriteLine(e); }
        string json = JsonSerializer.Serialize(new { suite = "aggregate-parameter-slots", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "New ARM64 parameter-slot group only: 12/16-byte structs, direct tail-word reads and known-callee forwarding, shifted arguments, signed values, and physical-slot boundaries." },
            new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
