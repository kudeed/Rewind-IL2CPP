using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using System.Buffers.Binary;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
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
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static void Check(bool ok, string label)
    {
        assertions++;
        if (!ok) throw new InvalidOperationException(label);
    }
    private static void Set(object target, string field, object value) => target.GetType().GetField(field, All)!.SetValue(target, value);
    private static void Invoke(MethodInfo method, object target, params object?[] args)
    {
        try { method.Invoke(target, args); }
        catch (TargetInvocationException e) when (e.InnerException != null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw();
        }
    }
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static ulong Mask(int bits) => bits == 64 ? ulong.MaxValue : uint.MaxValue;

    // Independent bit-at-a-time oracle, deliberately unlike the production parallel group exchanges.
    private static ulong Reverse(ulong value, int bits)
    {
        ulong answer = 0;
        for (int k = 0; k < bits; k++) { answer = (answer << 1) | (value & 1); value >>= 1; }
        return answer;
    }
    // Independent byte oracle: the platform's specified endian readers, not the production mask formula.
    private static ulong Swap(ulong value, int bits)
    {
        Span<byte> data = stackalloc byte[8];
        if (bits == 32)
        {
            BinaryPrimitives.WriteUInt32LittleEndian(data, (uint)value);
            return BinaryPrimitives.ReadUInt32BigEndian(data);
        }
        BinaryPrimitives.WriteUInt64LittleEndian(data, value);
        return BinaryPrimitives.ReadUInt64BigEndian(data);
    }
    private static IEnumerable<ulong> Samples(int bits)
    {
        var values = new List<ulong> { 0, 1, Mask(bits), 1UL << (bits - 1), (1UL << (bits - 1)) - 1,
            0xAAAAAAAAAAAAAAAA & Mask(bits), 0x5555555555555555 & Mask(bits),
            0xFEDCBA9876543210 & Mask(bits), 0x0123456789ABCDEF & Mask(bits) };
        for (int i = 0; i < bits; i++) values.Add(1UL << i);
        var random = new Random(3741 + bits);
        for (int i = 0; i < 12; i++)
        {
            byte[] bytes = new byte[8]; random.NextBytes(bytes);
            values.Add(BinaryPrimitives.ReadUInt64LittleEndian(bytes) & Mask(bits));
        }
        return values.Distinct();
    }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => Arch == CpuArch.X64 ? ImageFormat.PE : ImageFormat.Elf;
        public Image(CpuArch arch, byte[]? code = null)
        {
            Arch = arch; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            code?.CopyTo(Memory, 0);
            Sections.Add(new ImageSection("fixture", MemoryBase, (ulong)(code?.Length ?? 0x100), SectionFlags.Read | SectionFlags.Execute));
        }
    }
    private static byte[] Words(params uint[] words)
    {
        var bytes = new byte[4 * words.Length];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(4 * i, 4), words[i]);
        return bytes;
    }

    private sealed record Compiled(MethodInfo Run, Mono.Cecil.MethodDefinition Body);
    private static Compiled Compile(CpuArch arch, int bits, bool reverse, bool signed, bool byRef = false)
    {
        byte[] code;
        if (arch == CpuArch.Arm64)
        {
            uint word = reverse ? (bits == 64 ? 0xDAC00000U : 0x5AC00000U)
                                : (bits == 64 ? 0xDAC00C00U : 0x5AC00800U);
            code = byRef ? Words(bits == 64 ? 0xF9400000U : 0xB9400000U, word, 0xD65F03C0U)
                         : Words(word, 0xD65F03C0U);
        }
        else
        {
            if (reverse || byRef) throw new ArgumentException("Unsupported fixture combination.");
            code = bits == 64 ? [0x48, 0x89, 0xC8, 0x48, 0x0F, 0xC8, 0xC3]
                              : [0x89, 0xC8, 0x0F, 0xC8, 0xC3];
        }
        var image = new Image(arch, code);
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
        var model = new Il2CppModel(image, metadata, binary);
        string name = "ScalarBitFixture" + Guid.NewGuid().ToString("N");
        var assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
        model.Assemblies = [assembly];
        var owner = new TypeDef { Index = 0, Assembly = assembly, Namespace = "Fixture", Name = "Bits",
            Token = 0x02000001, Flags = TypeDef.Sealed | 1 };
        owner.Sig = model.Sigs.TypeDef(owner); assembly.Types.Add(owner); model.Types = [owner];
        TypeSig type = model.Sigs.Primitive(bits == 64
            ? (signed ? Il2CppTypeEnum.I8 : Il2CppTypeEnum.U8)
            : (signed ? Il2CppTypeEnum.I4 : Il2CppTypeEnum.U4));
        var method = new MethodDef { Index = 0, DeclaringType = owner, Name = "Run", Address = 0x1000,
            ReturnType = type, Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot, Token = 0x06000001,
            Parameters = [new ParamDef { Name = "value", Position = 0, Type = byRef ? model.Sigs.ByRef(type) : type }] };
        owner.Methods = [method]; model.Methods = [method]; model.MethodsByAddress[method.Address] = [method];
        var program = new ProgramAnalysis(model, new Helpers());
        HMethod recovered = new MethodPipeline(program).Recover(method);
        Check(recovered.Problems.Count == 0, $"{arch}/{bits}/{reverse}/{signed}/{byRef} full recovery: " + string.Join("; ", recovered.Problems));
        var emitter = new AssemblyEmitter(model); emitter.Build();
        emitter[owner].BaseType = emitter[owner].Module.ImportReference(typeof(object));
        using var coreLibrary = EmissionCoreLibrary.Attach(model, emitter);
        string? issue = new BodyEmitter(emitter, model).Emit(method, recovered);
        Check(issue == null, "Real BodyEmitter accepts recovered bit operations: " + issue);
        Mono.Cecil.MethodDefinition emitted = emitter[method];
        Check(!emitted.Body.Instructions.Any(i => i.OpCode.Code is Code.Call or Code.Callvirt),
            "Scalar arithmetic introduces no runtime-helper dependency or duplicated source call");
        using var stream = new MemoryStream(); emitter.Assemblies[assembly].Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Bits", true)!;
        return new Compiled(loaded.GetMethod("Run")!, emitted);
    }

    private static object Argument(ulong value, int bits, bool signed) => bits == 64
        ? (signed ? (object)unchecked((long)value) : value)
        : (signed ? (object)unchecked((int)value) : (uint)value);
    private static ulong Result(object value) => value switch
    {
        uint v => v, int v => unchecked((uint)v), ulong v => v, long v => unchecked((ulong)v),
        _ => throw new InvalidOperationException("Unexpected CLR return type: " + value.GetType())
    };

    private static void ScalarClr()
    {
        foreach (var (arch, reverse) in new[] { (CpuArch.Arm64, true), (CpuArch.Arm64, false), (CpuArch.X64, false) })
        foreach (int bits in new[] { 32, 64 })
        foreach (bool signed in new[] { false, true })
        {
            Compiled f = Compile(arch, bits, reverse, signed);
            foreach (ulong value in Samples(bits))
            {
                ulong observed = Result(f.Run.Invoke(null, [Argument(value, bits, signed)])!);
                ulong expected = reverse ? Reverse(value, bits) : Swap(value, bits);
                Check(observed == expected, $"Actual CLR {arch}/{bits}/reverse={reverse}/signed={signed}: {value:X} -> {observed:X}, wanted {expected:X}");
            }
        }
        // A single native memory read must remain one read after expansion and the actual HIR/IL cleanup.
        foreach (var (bits, reverse) in new[] { (32, true), (64, false) })
        {
            Compiled f = Compile(CpuArch.Arm64, bits, reverse, false, byRef: true);
            int reads = f.Body.Body.Instructions.Count(i => i.OpCode.Name.StartsWith("ldind", StringComparison.Ordinal) || i.OpCode.Code == Code.Ldobj);
            Check(reads == 1, "One native source read stays one emitted CLR read");
            ulong value = 0xFEDCBA9876543210 & Mask(bits);
            object?[] args = [Argument(value, bits, false)];
            Check(Result(f.Run.Invoke(null, args)!) == (reverse ? Reverse(value, bits) : Swap(value, bits)),
                "By-ref source is correctly transformed by emitted CLR");
            Check(Result(args[0]!) == value, "Bit reversal leaves the source storage unchanged");
        }
    }

    private sealed class Context : ILiftContext
    {
        public NativeImage Image { get; } = new Image(CpuArch.Arm64);
        public bool IsFunctionStart(ulong address) => address == 0x1000;
        public ulong NextFunctionStart(ulong address) => 0x1100;
        public bool IsNoReturn(ulong address) => false;
        public CallShape? ShapeOf(ulong address) => null;
    }
    private sealed class State
    {
        public readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000 };
        public readonly Block Block = new() { Start = 0x1000 };
        public readonly IrBuilder Builder;
        public readonly SsaBuilder Ssa;
        public readonly A64Lifter Lifter = new(new Context());
        public readonly Dictionary<ulong, ulong> Memory = [];
        private ulong next = 0x100000;
        public State()
        {
            Function.Blocks.Add(Block); Builder = new IrBuilder(Function) { Current = Block, CurrentAddr = 0x1000 };
            Ssa = new SsaBuilder(Function, (VT[])typeof(A64Lifter).GetField("VarTypes", All)!.GetValue(null)!); Ssa.Seal(Block);
            Set(Lifter, "_fn", Function); Set(Lifter, "_b", Builder); Set(Lifter, "_ssa", Ssa); Set(Lifter, "_block", Block);
            for (int r = 0; r < 32; r++) Ssa.Write(r, Block, Builder.Const(VT.I64, 0xABC000 + r));
            Ssa.Write(A64Lifter.VarFlags, Block, Builder.Raw(Op.Flags, VT.Flags));
        }
        public Node Register(int r) => Ssa.Read(r, Block);
        public void Input(int r, ulong value)
        {
            ulong at = next; next += 8; Memory[at] = value;
            Ssa.Write(r, Block, Builder.Raw(Op.Load, VT.I64, Builder.Const(VT.I64, (long)at)));
        }
        public void Execute(uint word) => Invoke(typeof(A64Lifter).GetMethod("LiftInstruction", All)!, Lifter, A64Decoder.Decode(word, 0x1000));
    }
    private sealed class Evaluator(Dictionary<ulong, ulong> memory)
    {
        private readonly Dictionary<Node, ulong> cache = [];
        public int Reads;
        public ulong Value(Node node)
        {
            if (cache.TryGetValue(node, out ulong held)) return held;
            ulong A() => Value(node.In[0]);
            ulong B() => Value(node.In[1]);
            ulong result = node.Op switch
            {
                Op.Const => unchecked((ulong)node.Imm),
                Op.Load => Read(A()),
                Op.Trunc or Op.ZExt => A(),
                Op.Shl => A() << (int)B(),
                Op.ShrU => A() >> (int)B(),
                Op.And => A() & B(),
                Op.Or => A() | B(),
                _ => throw new InvalidOperationException("Unexpected observed operation " + node.Op)
            };
            result &= node.Type.Mask(); cache[node] = result; return result;
        }
        private ulong Read(ulong at) { Reads++; return memory[at]; }
    }
    private static void InstructionState()
    {
        foreach (bool wide in new[] { false, true })
        foreach (var (rn, rd) in new[] { (0, 0), (16, 16), (9, 12), (31, 4), (5, 31) })
        {
            var f = new State(); const ulong value = 0xFEDCBA9876543210;
            if (rn != 31) f.Input(rn, value);
            Node[] before = Enumerable.Range(0, 33).Select(f.Register).ToArray();
            uint word = 0x5AC00000U | (wide ? 1U << 31 : 0) | ((uint)rn << 5) | (uint)rd;
            A64Instruction decoded = A64Decoder.Decode(word, 0x1000);
            Check(decoded.Op == A64Op.Rbit && decoded.Rn == rn && decoded.Rd == rd && decoded.Is64 == wide,
                "Real decoder retains RBIT registers and width");
            f.Execute(word);
            Check(f.Lifter.UnsupportedCounts.Count == 0, "Allocated scalar RBIT is supported");
            Check(Enumerable.Range(0, 33).Where(r => r != rd || rd == 31).All(r => ReferenceEquals(before[r], f.Register(r))),
                "RBIT does not change NZCV, SP, or unrelated registers; zero destination is discarded");
            if (rd != 31)
            {
                var eval = new Evaluator(f.Memory);
                Check(eval.Value(f.Register(rd)) == Reverse(rn == 31 ? 0 : value, wide ? 64 : 32),
                    "Destination bit order and W-register high-half zeroing");
                Check(eval.Reads == (rn == 31 ? 0 : 1), "Shared SSA source read is evaluated once");
            }
        }
        Check(A64Decoder.Decode(0x5AC00210, 0x1000).Op == A64Op.Rbit, "Original CRC table word is included");
    }
    private static void Rejections()
    {
        foreach (uint word in new[] { 0x7AC00000U, 0xFAC00000U })
        {
            var f = new State(); Node before = f.Register(0); bool rejected = false;
            try { f.Execute(word); } catch (NotSupportedException) { rejected = true; }
            Check(rejected && f.Lifter.UnsupportedCounts.Count != 0, "Reserved S-bit encoding remains unsupported");
            Check(ReferenceEquals(before, f.Register(0)), "Rejected encoding cannot fabricate a changed result");
        }
        foreach (VT type in new[] { VT.I1, VT.I8, VT.I16, VT.F32, VT.F64, VT.None, VT.Flags })
        foreach (bool bits in new[] { false, true })
        {
            var fn = new Function(); var block = new Block(); fn.Blocks.Add(block);
            var b = new IrBuilder(fn) { Current = block }; Node source = b.Const(type, 1); bool rejected = false;
            try { _ = bits ? b.ReverseBits(source) : b.ReverseBytes(source); }
            catch (ArgumentException) { rejected = true; }
            Check(rejected && block.Nodes.Count == 0, "Unsupported scalar width rejected before adding operations");
        }
    }

    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group <scalar-clr|instruction-state|rejections|all> and/or --report <file>.");
        }
        var groups = new Dictionary<string, Action> { ["scalar-clr"] = ScalarClr, ["instruction-state"] = InstructionState, ["rejections"] = Rejections };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception e) { failed.Add(name + ": " + e.Message); Console.Error.WriteLine(e); }
        }
        string json = JsonSerializer.Serialize(new { suite = "scalar-bit-operations", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(A64Lifter).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "New scalar permutation groups only. Actual machine decoding/lifting, full recovery, BodyEmitter and CLR execution; independent bit/byte oracles." },
            new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
