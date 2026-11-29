using System.Collections.Concurrent;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using HostRuntime = System.Runtime.CompilerServices.RuntimeHelpers;

internal static class Program
{
    private static int assertions;
    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
    private static void Check(bool ok, string why) { assertions++; if (!ok) throw new InvalidOperationException(why); }
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static void Backing(object target, string name, object value) => Set(target, "<" + name + ">k__BackingField", value);
    private static void Set(object target, string name, object? value)
    {
        for (Type? t = target.GetType(); t != null; t = t.BaseType)
            if (t.GetField(name, All | BindingFlags.DeclaredOnly) is { } field) { field.SetValue(target, value); return; }
        throw new MissingFieldException(target.GetType().FullName, name);
    }

    private static int Main(string[] args)
    {
        string? report = null;
        var selected = new HashSet<string>(StringComparer.Ordinal);
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 >= args.Length) throw new ArgumentException("Missing option value");
            if (args[i] == "--group") selected.UnionWith(args[i + 1].Split(','));
            else if (args[i] == "--report") report = args[i + 1];
            else throw new ArgumentException("--group hash-isolation,arm64-pages --report file");
        }
        (string Id, Action Run)[] groups = [("hash-isolation", HashIsolation), ("arm64-pages", Arm64Pages)];
        if (selected.Except(groups.Select(g => g.Id)).Any()) throw new ArgumentException("Unknown group");
        var results = new List<object>();
        bool failed = false;
        foreach (var group in groups)
        {
            if (selected.Count != 0 && !selected.Contains(group.Id)) continue;
            int before = assertions; string? error = null;
            try { group.Run(); } catch (Exception e) { failed = true; error = e.ToString(); }
            var result = new { group = group.Id, status = error == null ? "pass" : "fail", assertions = assertions - before, error };
            results.Add(result); Console.WriteLine(JsonSerializer.Serialize(result));
        }
        string summary = JsonSerializer.Serialize(new
        {
            suite = "copy-matcher-delta", assertions, groups = results,
            analysis_binary_sha256 = Hash(typeof(CopyMatcher).Assembly.Location),
            core_binary_sha256 = Hash(typeof(Il2CppModel).Assembly.Location), fixture_binary_sha256 = Hash(typeof(Program).Assembly.Location),
            scope = "Actual CopyMatcher.Find on bounded ARM64/x64 fixtures. No game model, MakeProgram, Lift/Recover or historical suite."
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(summary); if (report != null) File.WriteAllText(report, summary + Environment.NewLine);
        return failed ? 1 : 0;
    }

    private sealed class CopyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public CopyImage(CpuArch arch)
        {
            Arch = arch; PointerSize = 8; Os = TargetOs.Android;
            MemoryBase = 0; Memory = new byte[0xA000];
            Sections.Add(new ImageSection(".text", 0x1000, 0x6000, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new ImageSection(".rodata", 0x8000, 0x2000, SectionFlags.Read));
        }
        public void Bytes(ulong at, byte[] bytes) => bytes.CopyTo(Memory, (int)at);
        public void Word(ulong at, uint word) => Bytes(at, BitConverter.GetBytes(word));
        public void Pointer(ulong at, ulong word) => Bytes(at, BitConverter.GetBytes(word));
    }

    private sealed class Fixture(CpuArch arch)
    {
        public readonly CopyImage Image = new(arch);
        private readonly List<(ulong Address, bool Listed)> functions = [];
        public void Function(ulong at, byte[] code, bool listed)
        {
            Image.Bytes(at, code); Image.FunctionTable.Add(new FunctionRange(at, at + (ulong)code.Length, 0));
            functions.Add((at, listed));
        }
        public ProgramAnalysis Analysis()
        {
            var model = (Il2CppModel)HostRuntime.GetUninitializedObject(typeof(Il2CppModel));
            var sigs = new SigFactory();
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null, [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Backing(model, "Image", Image); Backing(model, "Binary", binary); Backing(model, "Sigs", sigs);
            var type = new TypeDef { Index = 0, Name = "CopiedFunctions", Assembly = new AssemblyModel { Name = "Fixture" } };
            type.Sig = sigs.TypeDef(type);
            MethodDef[] methods = functions.Where(f => f.Listed).Select((f, i) => new MethodDef
            {
                Index = i, Name = "Function" + i, Address = f.Address, DeclaringType = type,
                ReturnType = sigs.Primitive(Il2CppTypeEnum.U8), Flags = 0x16, Slot = MethodDef.InvalidSlot
            }).ToArray();
            type.Methods = methods;
            model.Types = [type]; model.Methods = methods; model.MethodInsts = []; model.Fields = []; model.Parameters = [];
            model.GenericParams = []; model.Assemblies = [type.Assembly];
            Backing(model, "MethodsByAddress", methods.ToDictionary(m => m.Address, m => new List<MethodDef> { m }));
            Backing(model, "InstsByAddress", new Dictionary<ulong, List<MethodInst>>());
            Set(model, "_usageCache", new ConcurrentDictionary<ulong, MetadataUsage?>());
            var analysis = (ProgramAnalysis)HostRuntime.GetUninitializedObject(typeof(ProgramAnalysis));
            Backing(analysis, "Model", model); Backing(analysis, "Context", new ModelCodeContext(model));
            Backing(analysis, "Helpers", new Rewind.Analysis.Runtime.RuntimeHelpers());
            return analysis;
        }
    }

    private static byte[] Words(params uint[] words) => words.SelectMany(BitConverter.GetBytes).ToArray();
    private static byte[] Constant(CpuArch arch, int value) => arch == CpuArch.Arm64
        ? Words(0x52800000U | ((uint)value << 5), 0xD65F03C0)
        : [0xB8, (byte)value, 0, 0, 0, 0xC3];

    private static void HashIsolation()
    {
        foreach (CpuArch arch in new[] { CpuArch.Arm64, CpuArch.X64 })
        {
            var fixture = new Fixture(arch);
            byte[] good = Constant(arch, 1);
            // Major encoding 0001 is unallocated and stays Invalid. 0xFFFFFFFF enters the decoder's
            // broad SIMD fallback (Vector), so it cannot exercise DescribeArm64's early-null boundary.
            byte[] bad = arch == CpuArch.Arm64 ? Words(0x52800020, 0x02000000) : [0xB8, 1, 0, 0, 0, 0x0F, 0x04];
            fixture.Function(0x1000, good, true);
            fixture.Function(0x1100, good, true); // equal listed twins force a subsequent round with cached Bodies
            fixture.Function(0x2000, bad, true); // failed descriptor after hashing a nonempty prefix
            fixture.Function(0x3000, good, false);
            fixture.Function(0x4000, bad, false); // failure before both the next body and later cached KeyOf calls
            fixture.Function(0x5000, good, false);
            fixture.Function(0x6000, Constant(arch, 2), false);
            ProgramAnalysis analysis = fixture.Analysis();
            bool rejectedPrefix;
            if (arch == CpuArch.Arm64)
            {
                var instructions = A64Cfg.Build(analysis.Context, 0x2000).Blocks.SelectMany(b => b.Instructions).ToList();
                rejectedPrefix = instructions.Count > 1 && !instructions[0].IsInvalid && instructions.Any(i => i.IsInvalid);
            }
            else
            {
                var instructions = X64Cfg.Build(analysis.Context, 0x2000).Blocks.SelectMany(b => b.Instructions).ToList();
                rejectedPrefix = instructions.Count > 1 && !instructions[0].IsInvalid && instructions.Any(i => i.IsInvalid);
            }
            Check(rejectedPrefix, arch + ": the actual decoder must reject only after a hashed valid prefix");
            CopyMatcher.Result result = CopyMatcher.Find(analysis);
            Check(result.Rounds >= 2, arch + ": the real matcher revisits cached descriptors in another refinement round");
            foreach (ulong copy in new ulong[] { 0x3000, 0x5000 })
                Check(result.Copies.TryGetValue(copy, out ulong[]? originals) && originals.Order().SequenceEqual(new ulong[] { 0x1000, 0x1100 }),
                    arch + ": an invalid predecessor cannot poison an exact copy or a cached class key");
            Check(!result.Copies.ContainsKey(0x4000), arch + ": the invalid native body itself is not accepted");
            Check(!result.Copies.ContainsKey(0x6000), arch + ": a changed observable return constant is not an alias");
        }
    }

    private static uint Adrp(byte register, ulong at, ulong page)
    {
        long pages = ((long)(page & ~0xFFFUL) - (long)(at & ~0xFFFUL)) >> 12;
        return 0x90000000U | ((uint)pages & 3) << 29 | (((uint)pages >> 2) & 0x7FFFF) << 5 | register;
    }
    private static byte[] ReadGlobal(ulong at, ulong page, int offset, int shape) => shape switch
    {
        0 => Words(Adrp(8, at, page), 0xF9400108U | ((uint)(offset / 8) << 10), 0xAA0803E0, 0xD65F03C0),
        1 => Words(Adrp(8, at, page), 0x91000108U | ((uint)offset << 10), 0xF9400100, 0xD65F03C0),
        2 => Words(Adrp(8, at, page), 0x14000001, 0xF9400100U | ((uint)(offset / 8) << 10), 0xD65F03C0),
        3 => Words(Adrp(0, at, page), 0xD65F03C0),
        _ => throw new ArgumentOutOfRangeException(nameof(shape))
    };

    // Executes only the tiny documented fixture instruction set, independently of matcher normalization.
    private static (ulong Value, string Reads) Execute(CopyImage image, ulong start)
    {
        var registers = new ulong[31]; var reads = new List<ulong>(); ulong pc = start;
        for (int guard = 0; guard < 16; guard++)
        {
            A64Instruction ins = A64Decoder.Decode(image.U32(pc), pc); pc += 4;
            switch (ins.Op)
            {
                case A64Op.Adrp: registers[ins.Rd] = ins.Target; break;
                case A64Op.AddImm when ins.Is64 && !ins.SetFlags:
                    registers[ins.Rd] = registers[ins.Rn] + (ulong)ins.Imm; break;
                case A64Op.Ldr when !ins.Vector && ins.Size == 8 && ins.Mode == A64Mode.Offset:
                    ulong address = registers[ins.Rn] + (ulong)ins.Imm; reads.Add(address); registers[ins.Rd] = image.U64(address); break;
                case A64Op.Orr when ins.Is64 && ins.Rn == A64Instruction.Zr && ins.Amount == 0:
                    registers[ins.Rd] = registers[ins.Rm]; break;
                case A64Op.B: pc = ins.Target; break;
                case A64Op.Ret: return (registers[0], string.Join(',', reads.Select(a => a.ToString("X"))));
                default: throw new NotSupportedException("native fixture instruction " + ins.Op);
            }
        }
        throw new InvalidOperationException("native fixture did not return");
    }

    private static void Arm64Pages()
    {
        string[] names = ["closed load overwrite", "closed address overwrite", "page crossing a basic block", "page escaping as the return value"];
        for (int shape = 0; shape < names.Length; shape++)
        {
            var fixture = new Fixture(CpuArch.Arm64);
            fixture.Image.Pointer(0x8010, 0x1111222233334444); fixture.Image.Pointer(0x9010, 0x5555666677778888);
            fixture.Image.Pointer(0x8018, 0x9999AAAABBBBCCCC);
            fixture.Function(0x1000, ReadGlobal(0x1000, 0x8000, 16, shape), true);
            fixture.Function(0x2000, ReadGlobal(0x2000, 0x8000, 16, shape), false);
            fixture.Function(0x3000, ReadGlobal(0x3000, 0x9000, 16, shape), false);
            if (shape != 3) fixture.Function(0x4000, ReadGlobal(0x4000, 0x8000, 24, shape), false);
            CopyMatcher.Result result = CopyMatcher.Find(fixture.Analysis());
            Check(result.Copies.TryGetValue(0x2000, out ulong[]? original) && original.SequenceEqual(new ulong[] { 0x1000 }), names[shape] + ": relocation to the same referenced data remains an exact copy");
            Check(!result.Copies.ContainsKey(0x3000), names[shape] + ": a different absolute page is not silently equated");
            if (shape != 3) Check(!result.Copies.ContainsKey(0x4000), names[shape] + ": a different offset within the same page is not equated");
            var expected = Execute(fixture.Image, 0x1000);
            Check(Execute(fixture.Image, 0x2000) == expected, names[shape] + ": accepted alias reads the same address and returns the same value");
            Check(Execute(fixture.Image, 0x3000) != expected, names[shape] + ": the rejected alias would change an observable read or returned address");
        }
    }
}
