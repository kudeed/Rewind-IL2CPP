using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Reflection;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ManagedOutlineCopyCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private const int Original = 0x2000, Copy = 0x3000, FromException = 0x4000, FromCanceled = 0x5000, None = 0x6000;
    private const int Header = 0x1000, Cie = 0x1200, Fdes = 0x1240, SectionTable = 0x10000;
    private const int Meta = 0x7000, ClassInit = 0x7040, NewObject = 0x7080, Lookup = 0x70C0, BeforeAt = 0x7100;
    private static int _checks, _negative, _clr;
    private static JsonElement _fixture;
    private static void Check(bool condition, string reason)
    { if (!condition) throw new InvalidOperationException(reason); _checks++; }

    internal static void Run()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "managed-outline-native.json")));
        _fixture = json.RootElement;
        foreach (JsonElement f in _fixture.GetProperty("functions").EnumerateArray())
        {
            byte[] bytes = Convert.FromHexString(f.GetProperty("bytes").GetString()!);
            Check(bytes.Length == f.GetProperty("length").GetInt32() &&
                Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == f.GetProperty("sha256").GetString(),
                "complete original native fixture hash");
        }
        var valid = new Fixture();
        var proof = new Arm64ManagedOutlineCopies(valid.Analysis);
        Check(ReferenceEquals(proof.Resolve(Copy), valid.Getter), "complete clone identifies existing managed getter");
        Check(proof.EvidenceOfCopies[Copy] is { InitializationSlots.Length: 2, IgnoredMethodInfoWrites.Length: 1 },
            "exact init ordering and independently unread hidden write are recorded");
        Check(valid.Image.TryGetLsdaFreeUnwindRange(Original, out var original) &&
            original.End == Original + 244 && valid.Image.TryGetLsdaFreeUnwindRange(Copy, out var copy) && copy.End == Copy + 248,
            "both native extents have positive parsed zR/no-LSDA evidence");
        Check(valid.Analysis.Resolve(Copy).Methods.Single() == valid.Getter &&
            !valid.Analysis.ShouldInline(Copy) && !valid.Analysis.ShouldInline(Original),
            "resolved clone remains a call; neither clone nor managed getter is pasted again");
        Check(proof.Resolve(Copy + 4) == null, "interior PC is not a copy entry");
        Check(proof.Resolve(Original) == null, "registered method is not relabelled as an unlisted clone");

        void Rejected(string reason, Action<byte[]>? edit = null, Action<Fixture>? modelEdit = null)
        {
            var f = new Fixture(edit, modelEdit);
            Check(new Arm64ManagedOutlineCopies(f.Analysis).Resolve(Copy) == null, reason); _negative++;
        }
        for (int n = 0; n < 62; n++)
        {
            int word = n;
            Rejected("every candidate instruction bound " + n, b => W32(b, Copy + word * 4, 0));
        }
        Rejected("metadata latch is zero-filled", b => b[0xB3E1] = 2);
        Rejected("generated flag may not be a named public global", modelEdit: f => f.Image.Exports["foreign-global"] = 0xB3E1);
        Rejected("metadata latch writes Boolean one", b => W32(b, Copy + 48, 0x52800048));
        Rejected("low-bit test may only use bit zero", b => W32(b, Original + 20, U32(b, Original + 20) | (1U << 19)));
        Rejected("extra cold-arm effect is retained", b => W32(b, Copy + 28, 0xF9000000));
        Rejected("initializer target is part of equality", b => W32(b, Copy + 32, Branch(Copy + 32, ClassInit)));
        Rejected("initializer order is part of equality", b =>
        {
            uint first = U32(b, Copy + 28), second = U32(b, Copy + 40);
            W32(b, Copy + 28, second); W32(b, Copy + 40, first);
        });
        Rejected("neither clone entry may depend on incoming MethodInfo", b =>
        {
            W32(b, Original + 16, 0xAA0103F4); W32(b, Copy + 16, 0xAA0103F4);
        });
        Rejected("bookkeeping byte cannot flow down the nonnull payload arm", b =>
        {
            W32(b, Original + 0x40, 0xAA0803EA); W32(b, Copy + 0x40, 0xAA0803EA);
        });
        Rejected("bookkeeping byte cannot flow down the null payload arm", b =>
        {
            W32(b, Original + 0x90, 0xAA0803F3); W32(b, Copy + 0x90, 0xAA0803F3);
        });
        Rejected("untouched incoming x1 cannot become the pair result", b => W32(b, FromException, 0xD65F03C0));
        Rejected("hidden argument actually read by callee", b => W32(b, FromException, 0xAA0103E9));
        Rejected("hidden argument observed on nested cancel path", b => W32(b, FromCanceled, 0xAA0103E9));
        Rejected("recursive ignored callee must not read the input", b => W32(b, None, 0xAA0103E0));
        Rejected("visible argument cannot be called MethodInfo", modelEdit: f =>
            f.ExceptionFactory.Parameters = [..f.ExceptionFactory.Parameters,
                new ParamDef { Name = "visible", Position = 1, Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8) }]);
        Rejected("metadata helper ABI must match", modelEdit: f =>
            f.Helpers.Add(Meta, new HelperInfo(HelperKind.MetadataInit, 2, false, false, "fixture-two-input")));
        Rejected("missing metadata identity is not guessed", modelEdit: f =>
            f.Usages[0xF000] = null);
        Rejected("ambiguous native extent is not a prefix", modelEdit: f =>
            f.Image.FunctionTable.Add(new FunctionRange(Copy, Copy + 244, 0)));
        Rejected("interior callable entry rejected", modelEdit: f => f.Image.Symbols[Copy + 4] = "interior");
        Rejected("writable overlap rejected", modelEdit: f =>
            f.Image.Sections.Add(new ImageSection("mutable-alias", Copy + 4, 4, SectionFlags.Read | SectionFlags.Write)));
        Rejected("ordinary data global cannot be renamed", modelEdit: f =>
        {
            int index = f.Image.Sections.FindIndex(s => s.Name == ".bss");
            f.Image.Sections[index] = f.Image.Sections[index] with { Flags = SectionFlags.Read | SectionFlags.Write };
        });
        Rejected("unknown CIE augmentation is not absence of LSDA", b => b[Cie + 10] = (byte)'L');
        Rejected("missing unwind search evidence", b => W32(b, Header + 8, 0));
        Rejected("noncanonical CIE alignment rejected", b => b[Cie + 13] = 0x80);
        Rejected("nonzero FDE augmentation rejected", b =>
        {
            int fde = FdeFor(b, Copy); b[fde + 16] = 1;
        });
        Rejected("FDE must prove whole candidate extent", b => W32(b, FdeFor(b, Copy) + 12, 244));
        Rejected("pointer must name the unique managed method", modelEdit: f =>
            f.Model.MethodsByAddress[Original].Add(f.ExceptionFactory));

        HMethod h = valid.BuildCaller();
        HCall[] calls = Expressions(h).OfType<HCall>().ToArray();
        Check(h.UnidentifiedNativeCalls.Count == 0 && !Expressions(h).OfType<HOpaque>().Any(),
            "caller has no invented native effect or result");
        Check(calls.Count(c => ReferenceEquals(c.Method, valid.Getter)) == 1,
            "caller retains exactly one original managed dependency");
        Check(calls.Count(c => ReferenceEquals(c.Method, valid.Before)) == 1,
            "prior managed effect remains once");
        _clr = EmitAndRun(valid, h);
        Console.WriteLine($"ARM64_MANAGED_OUTLINE_COPY_SMOKE_PASS checks={_checks} negative={_negative} hir=1 clr={_clr}");
    }

    private static IEnumerable<HExpr> Expressions(HMethod h) =>
        h.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
        {
            HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
            HReturn { Value: { } v } => Walk(v), HThrow { Exception: { } v } => Walk(v),
            HBranch b => Walk(b.Condition), _ => []
        });
    private static IEnumerable<HExpr> Walk(HExpr e)
    {
        yield return e;
        IEnumerable<HExpr> children = e switch
        {
            HField { Object: { } o } => [o], HDeref d => [d.Pointer], HAddressOf a => [a.Target],
            HCall c => (c.This == null ? [] : new[] { c.This }).Concat(c.Arguments),
            HNewObject n => n.Arguments, HOpaque o => o.Operands, HConv c => [c.Operand],
            HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right], _ => []
        };
        foreach (HExpr child in children)
            foreach (HExpr nested in Walk(child)) yield return nested;
    }

    private static void W16(byte[] b, int p, ushort n) => BinaryPrimitives.WriteUInt16LittleEndian(b.AsSpan(p, 2), n);
    private static void W32(byte[] b, int p, uint n) => BinaryPrimitives.WriteUInt32LittleEndian(b.AsSpan(p, 4), n);
    private static void W64(byte[] b, int p, ulong n) => BinaryPrimitives.WriteUInt64LittleEndian(b.AsSpan(p, 8), n);
    private static uint U32(byte[] b, int p) => BinaryPrimitives.ReadUInt32LittleEndian(b.AsSpan(p, 4));
    private static uint Branch(int at, int target) => 0x94000000 | ((uint)((target - at) >> 2) & 0x3FFFFFF);
    private static int FdeFor(byte[] b, int function)
    {
        int count = (int)U32(b, Header + 8);
        for (int n = 0; n < count; n++)
            if (Header + (int)U32(b, Header + 12 + n * 8) == function)
                return Header + (int)U32(b, Header + 16 + n * 8);
        throw new InvalidOperationException("missing fixture FDE");
    }

    // Compact parsed ELF built from the original complete instruction sequences, never executed.
    // Only PC-relative operands relocate; their original hashes are checked separately above.
    private static byte[] ElfBytes()
    {
        byte[] bytes = new byte[0x12000];
        var functions = new List<(ulong Old, int At, byte[] Bytes)>();
        foreach (JsonElement f in _fixture.GetProperty("functions").EnumerateArray())
            functions.Add((f.GetProperty("address").GetUInt64(), f.GetProperty("relocated_address").GetInt32(),
                Convert.FromHexString(f.GetProperty("bytes").GetString()!)));
        var external = new Dictionary<ulong, ulong>
        {
            [0x1F2D754] = Meta, [0x1F2D8CC] = ClassInit, [0x1F2D9E0] = NewObject, [0x1F4D06C] = Lookup,
            [0x4F99000] = 0xA000, [0x4F8C000] = 0xB000,
            [0x4C7F000] = 0xC000, [0x4CD7000] = 0xD000, [0x4C7C000] = 0xE000,
        };
        ulong Relocate(ulong target)
        {
            foreach (var f in functions)
                if (target >= f.Old && target < f.Old + (ulong)f.Bytes.Length)
                    return (ulong)f.At + target - f.Old;
            return external.GetValueOrDefault(target, target);
        }
        var extents = new List<(int At, int Size)>();
        foreach (var f in functions)
        {
            for (int n = 0; n < f.Bytes.Length; n += 4)
            {
                uint word = U32(f.Bytes, n);
                A64Instruction i = A64Decoder.Decode(word, f.Old + (ulong)n);
                ulong at = (ulong)(f.At + n), target = Relocate(i.Target);
                if (i.Op is A64Op.B or A64Op.Bl)
                    word = (word & 0xFC000000) | ((uint)(((long)target - (long)at) >> 2) & 0x3FFFFFF);
                else if (i.Op is A64Op.BCond or A64Op.Cbz or A64Op.Cbnz)
                    word = (word & 0xFF00001F) | (((uint)(((long)target - (long)at) >> 2) & 0x7FFFF) << 5);
                else if (i.Op is A64Op.Tbz or A64Op.Tbnz)
                    word = (word & 0xFFF8001F) | (((uint)(((long)target - (long)at) >> 2) & 0x3FFF) << 5);
                else if (i.Op is A64Op.Adr or A64Op.Adrp)
                {
                    long displacement = i.Op == A64Op.Adrp ? ((long)target - (long)(at & ~0xFFFUL)) >> 12 :
                        (long)target - (long)at;
                    uint encoded = (uint)displacement & 0x1FFFFF;
                    word = (word & 0x9F00001F) | ((encoded & 3) << 29) | ((encoded >> 2) << 5);
                }
                W32(bytes, f.At + n, word);
            }
            extents.Add((f.At, f.Bytes.Length));
            W32(bytes, f.At + f.Bytes.Length, 0xD65F03C0);
            extents.Add((f.At + f.Bytes.Length, 4)); // exact next function boundary
        }
        foreach (int at in new[] { Meta, ClassInit, NewObject, Lookup, BeforeAt })
        { W32(bytes, at, 0xD65F03C0); extents.Add((at, 4)); }
        extents.Sort((a, b) => a.At.CompareTo(b.At));
        W64(bytes, 0xC398, 0xF000); W64(bytes, 0xC390, 0xF008);

        bytes[0] = 0x7F; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        W16(bytes, 16, 3); W16(bytes, 18, 183); W32(bytes, 20, 1);
        W64(bytes, 32, 0x40); W64(bytes, 40, SectionTable);
        W16(bytes, 52, 64); W16(bytes, 54, 56); W16(bytes, 56, 2);
        W16(bytes, 58, 64); W16(bytes, 60, 8); W16(bytes, 62, 7);
        W32(bytes, 0x40, 1); W32(bytes, 0x44, 7);
        W64(bytes, 0x60, (ulong)bytes.Length); W64(bytes, 0x68, (ulong)bytes.Length); W64(bytes, 0x70, 0x1000);
        W32(bytes, 0x78, 0x6474E552); W32(bytes, 0x7C, 4);
        W64(bytes, 0x80, 0xC000); W64(bytes, 0x88, 0xC000);
        W64(bytes, 0x98, 0x3000); W64(bytes, 0xA0, 0x3000);

        var names = new List<byte> { 0 };
        uint Name(string text)
        { uint n = (uint)names.Count; names.AddRange(Encoding.ASCII.GetBytes(text)); names.Add(0); return n; }
        void Section(int index, string name, uint type, ulong flags, ulong va, ulong size)
        {
            int p = SectionTable + index * 64;
            W32(bytes, p, Name(name)); W32(bytes, p + 4, type); W64(bytes, p + 8, flags);
            W64(bytes, p + 16, va); W64(bytes, p + 24, va); W64(bytes, p + 32, size); W64(bytes, p + 48, 8);
        }
        Section(1, ".text", 1, 6, Original, 0x6000);
        Section(2, ".eh_frame_hdr", 1, 2, Header, (ulong)(12 + extents.Count * 8));
        Section(3, ".eh_frame", 1, 2, Cie, 0x400);
        Section(4, ".bss", 8, 3, 0xA000, 0x2000);
        Section(5, ".got", 1, 3, 0xC000, 0x3000);
        Section(6, ".data", 1, 3, 0xF000, 0x100);
        Section(7, ".shstrtab", 3, 0, 0x11000, 0x200); names.CopyTo(bytes, 0x11000);
        bytes[Header] = 1; bytes[Header + 1] = 0x1B; bytes[Header + 2] = 3; bytes[Header + 3] = 0x3B;
        W32(bytes, Header + 4, Cie - Header - 4); W32(bytes, Header + 8, (uint)extents.Count);
        W32(bytes, Cie, 16); W32(bytes, Cie + 4, 0);
        byte[] cie = [1, (byte)'z', (byte)'R', 0, 1, 0x7C, 30, 1, 0x1B, 0x0C, 31, 0];
        cie.CopyTo(bytes, Cie + 8);
        for (int n = 0; n < extents.Count; n++)
        {
            var f = extents[n]; int at = Fdes + n * 32;
            W32(bytes, Header + 12 + n * 8, (uint)(f.At - Header));
            W32(bytes, Header + 16 + n * 8, (uint)(at - Header));
            W32(bytes, at, 16); W32(bytes, at + 4, (uint)(at + 4 - Cie));
            W32(bytes, at + 8, (uint)(f.At - at - 8)); W32(bytes, at + 12, (uint)f.Size);
        }
        return bytes;
    }

    private sealed class Fixture
    {
        internal readonly ElfImage Image;
        internal readonly Il2CppModel Model;
        internal readonly Helpers Helpers = new();
        internal readonly ProgramAnalysis Analysis;
        internal readonly TypeDef Owner, Pair, Probe, ObjectRoot, ValueRoot;
        internal readonly MethodDef Getter, ExceptionFactory, Caller, Before;
        internal readonly ConcurrentDictionary<ulong, MetadataUsage?> Usages;
        internal Fixture(Action<byte[]>? edit = null, Action<Fixture>? modelEdit = null)
        {
            byte[] bytes = ElfBytes(); edit?.Invoke(bytes); Image = new ElfImage(bytes, "managed-outline-fixture.so");
            var meta = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
            var binary = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
            Model = new Il2CppModel(Image, (MetadataFile)meta.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
                (Il2CppBinary)binary.Invoke([Image, MetaVersion.V31_1]));
            var assembly = new AssemblyModel { Name = "OutlineFixture" };
            TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object), nothing = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            ObjectRoot = new TypeDef { Index = 1, Namespace = "System", Name = "Object",
                Assembly = new AssemblyModel { Name = "System.Private.CoreLib" }, Flags = 1, Sizes = new RawTypeSizes(16, 16, 0, 0) };
            ObjectRoot.Sig = Model.Sigs.TypeDef(ObjectRoot);
            ValueRoot = new TypeDef { Index = 2, Namespace = "System", Name = "ValueType",
                Assembly = ObjectRoot.Assembly, Flags = 1, BaseType = obj, Sizes = new RawTypeSizes(16, 16, 0, 0) };
            ValueRoot.Sig = Model.Sigs.TypeDef(ValueRoot);
            TypeDef Type(int index, string name, bool value)
            {
                var t = new TypeDef { Index = index, Namespace = "Fixture", Name = name, Assembly = assembly,
                    IsValueType = value, Flags = value ? TypeDef.SequentialLayout | 1 : 1,
                    BaseType = value ? ValueRoot.Sig : obj, Sizes = new RawTypeSizes(32, value ? 16 : 32, 0, 0) };
                t.Sig = Model.Sigs.TypeDef(t); return t;
            }
            Owner = Type(3, "Builder", true); Pair = Type(4, "Task", true); Probe = Type(5, "Probe", false);
            Owner.Fields = [new FieldDef { Index = 0, Name = "Runner", DeclaringType = Owner, Type = obj, Attrs = 6, Offset = 16 },
                new FieldDef { Index = 1, Name = "Error", DeclaringType = Owner, Type = obj, Attrs = 6, Offset = 24 }];
            Pair.Fields = [new FieldDef { Index = 2, Name = "Source", DeclaringType = Pair, Type = obj, Attrs = 6, Offset = 16 },
                new FieldDef { Index = 3, Name = "Token", DeclaringType = Pair, Type = Model.Sigs.Primitive(Il2CppTypeEnum.U2), Attrs = 6, Offset = 24 }];
            Getter = new MethodDef { Index = 0, Name = "get_Task", DeclaringType = Owner, Flags = 6, Address = Original, ReturnType = Pair.Sig };
            ExceptionFactory = new MethodDef { Index = 1, Name = "FromException", DeclaringType = Pair, Flags = MethodDef.Static | 6,
                Address = FromException, ReturnType = Pair.Sig,
                Parameters = [new ParamDef { Position = 0, Name = "error", Type = obj }] };
            Caller = new MethodDef { Index = 2, Name = "Run", DeclaringType = Probe, Flags = MethodDef.Static | 6, ReturnType = Pair.Sig,
                Parameters = [new ParamDef { Position = 0, Name = "builder", Type = Model.Sigs.ByRef(Owner.Sig) }] };
            Before = new MethodDef { Index = 3, Name = "Before", DeclaringType = Probe, Flags = MethodDef.Static | 6, Address = BeforeAt, ReturnType = nothing };
            Owner.Methods = [Getter]; Pair.Methods = [ExceptionFactory]; Probe.Methods = [Caller, Before];
            Model.Types = [ObjectRoot, ValueRoot, Owner, Pair, Probe]; Model.Methods = [Getter, ExceptionFactory, Caller, Before];
            Model.MethodsByAddress[Original] = [Getter]; Model.MethodsByAddress[FromException] = [ExceptionFactory];
            Model.MethodsByAddress[BeforeAt] = [Before];
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Model)!;
            foreach (TypeDef type in Model.Types) names[type.ReflectionName] = type;
            Usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Private)!.GetValue(Model)!;
            Usages[0xF000] = new MetadataUsage(UsageKind.TypeInfo, 3) { Type = Owner.Sig };
            Usages[0xF008] = new MetadataUsage(UsageKind.TypeInfo, 4) { Type = Pair.Sig };
            Helpers.Add(Meta, new HelperInfo(HelperKind.MetadataInit, 1, false, false, "fixture-metadata-init"));
            Helpers.Add(ClassInit, new HelperInfo(HelperKind.ClassInit, 1, false, false, "fixture-class-init"));
            Helpers.Add(NewObject, new HelperInfo(HelperKind.ObjectNew, 1, false, true, "fixture-new-object"));
            modelEdit?.Invoke(this);
            Analysis = new ProgramAnalysis(Model, Helpers);
        }
        internal HMethod BuildCaller()
        {
            var f = new Function { Regs = RegisterModel.Arm64, Address = 0x9000, End = 0x9040 };
            var b = new Block { Id = 0, Start = f.Address, End = f.End }; f.Blocks.Add(b);
            Node Add(Op op, VT type, params Node[] inputs)
            { Node n = f.NewNode(op, type, b, inputs); n.Addr = f.Address + (ulong)b.Nodes.Count * 4; b.Nodes.Add(n); return n; }
            Node p = Add(Op.Param, VT.I64); p.Imm = 0; f.Params[0] = p;
            Node zero = Add(Op.Const, VT.I64);
            Node before = Add(Op.Call, VT.None, zero);
            before.Aux = new CallInfo { Target = BeforeAt, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node call = Add(Op.Call, VT.None, p, zero);
            call.Aux = new CallInfo { Target = Copy, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            Node low = Add(Op.Proj, VT.I64, call); low.Imm = CallResult.IntReturn;
            Node high = Add(Op.Proj, VT.I64, call); high.Imm = CallResult.IntReturn2;
            Add(Op.Return, VT.None, low, high);
            return new HirBuilder(Analysis, new LiftedMethod { Method = Caller, Abi = Analysis.Abi.For(Caller, [], []),
                Function = f, Normalization = new NormalizeResult() }).Build();
        }
    }

    private static int EmitAndRun(Fixture f, HMethod h)
    {
        string name = "OutlineDependency_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition m = assembly.MainModule;
        var owner = new TypeDefinition("Fixture", "Builder", Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.SequentialLayout | Mono.Cecil.TypeAttributes.Sealed, m.ImportReference(typeof(ValueType)));
        var pair = new TypeDefinition("Fixture", "Task", Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.SequentialLayout | Mono.Cecil.TypeAttributes.Sealed, m.ImportReference(typeof(ValueType)));
        var probe = new TypeDefinition("Fixture", "Probe", Mono.Cecil.TypeAttributes.Public, m.TypeSystem.Object);
        m.Types.Add(owner); m.Types.Add(pair); m.Types.Add(probe);
        var runner = new FieldDefinition("Runner", Mono.Cecil.FieldAttributes.Public, m.TypeSystem.Object);
        var error = new FieldDefinition("Error", Mono.Cecil.FieldAttributes.Public, m.ImportReference(typeof(Exception)));
        var source = new FieldDefinition("Source", Mono.Cecil.FieldAttributes.Public, m.TypeSystem.Object);
        var token = new FieldDefinition("Token", Mono.Cecil.FieldAttributes.Public, m.TypeSystem.UInt16);
        var order = new FieldDefinition("Order", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, m.TypeSystem.Int32);
        owner.Fields.Add(runner); owner.Fields.Add(error); pair.Fields.Add(source); pair.Fields.Add(token); probe.Fields.Add(order);
        var before = new MethodDefinition("Before", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, m.TypeSystem.Void);
        probe.Methods.Add(before); var bi = before.Body.GetILProcessor(); bi.Emit(OpCodes.Ldc_I4, 10); bi.Emit(OpCodes.Stsfld, order); bi.Emit(OpCodes.Ret);
        var getter = new MethodDefinition("get_Task", Mono.Cecil.MethodAttributes.Public, pair); owner.Methods.Add(getter);
        getter.Body.InitLocals = true; var value = new VariableDefinition(pair); getter.Body.Variables.Add(value);
        var gi = getter.Body.GetILProcessor();
        gi.Emit(OpCodes.Ldsfld, order); gi.Emit(OpCodes.Ldc_I4_1); gi.Emit(OpCodes.Add); gi.Emit(OpCodes.Stsfld, order);
        var success = Instruction.Create(OpCodes.Ldloca, value);
        gi.Emit(OpCodes.Ldarg_0); gi.Emit(OpCodes.Ldfld, error); gi.Emit(OpCodes.Brfalse, success);
        gi.Emit(OpCodes.Ldarg_0); gi.Emit(OpCodes.Ldfld, error); gi.Emit(OpCodes.Throw);
        gi.Append(success); gi.Emit(OpCodes.Initobj, pair);
        gi.Emit(OpCodes.Ldloca, value); gi.Emit(OpCodes.Ldarg_0); gi.Emit(OpCodes.Ldfld, runner); gi.Emit(OpCodes.Stfld, source);
        gi.Emit(OpCodes.Ldloca, value); gi.Emit(OpCodes.Ldc_I4, 0xBEEF); gi.Emit(OpCodes.Stfld, token);
        gi.Emit(OpCodes.Ldloc, value); gi.Emit(OpCodes.Ret);
        var caller = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, pair);
        caller.Parameters.Add(new ParameterDefinition("builder", Mono.Cecil.ParameterAttributes.None, new ByReferenceType(owner))); probe.Methods.Add(caller);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        types[f.Owner] = owner; types[f.Pair] = pair; types[f.Probe] = probe;
        types[f.ObjectRoot] = core.MainModule.GetType("System.Object"); types[f.ValueRoot] = core.MainModule.GetType("System.ValueType");
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!;
        methods[f.Getter] = getter; methods[f.Before] = before; methods[f.Caller] = caller;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        fields[f.Pair.Fields[0]] = source; fields[f.Pair.Fields[1]] = token; fields[f.Owner.Fields[0]] = runner; fields[f.Owner.Fields[1]] = error;
        Check(new BodyEmitter(emitter, f.Model).Emit(f.Caller, h) == null, "typed caller emits with external managed dependency");
        MethodReference[] calls = caller.Body.Instructions.Where(i => i.OpCode.Code is Code.Call or Code.Callvirt).Select(i => (MethodReference)i.Operand).ToArray();
        Check(calls.Length == 2 && calls[0].Name == "Before" && calls[1].Name == "get_Task",
            "IL retains original call ordering and exactly one getter invocation");
        using var stream = new MemoryStream(); assembly.Write(stream); Assembly loaded = Assembly.Load(stream.ToArray());
        Type ot = loaded.GetType(owner.FullName, true)!, pt = loaded.GetType(probe.FullName, true)!;
        object builder = Activator.CreateInstance(ot)!; object reference = new();
        ot.GetField("Runner")!.SetValue(builder, reference);
        object result = pt.GetMethod("Run")!.Invoke(null, [builder])!;
        Check(ReferenceEquals(result.GetType().GetField("Source")!.GetValue(result), reference) &&
            (ushort)result.GetType().GetField("Token")!.GetValue(result)! == 0xBEEF &&
            (int)pt.GetField("Order")!.GetValue(null)! == 11, "CLR preserves pair reference/token and prior effect");
        var failure = new InvalidOperationException("dependency remains observable"); ot.GetField("Error")!.SetValue(builder, failure);
        try { pt.GetMethod("Run")!.Invoke(null, [builder]); throw new Exception("missing dependency failure"); }
        catch (TargetInvocationException ex) when (ReferenceEquals(ex.InnerException, failure))
        { Check((int)pt.GetField("Order")!.GetValue(null)! == 11, "dependency exception propagates after prior effect"); }
        return 2;
    }
}
