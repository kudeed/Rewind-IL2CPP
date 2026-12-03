using System.Collections.Concurrent;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static partial class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static | BindingFlags.Instance;
    private static readonly Type ProofType = typeof(CopyMatcher).Assembly.GetType("Rewind.Analysis.Runtime.StrictNativeAliases", true)!;
    private static int assertions;
    private static void Check(bool condition, string explanation)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(explanation);
    }
    private static object? Invoke(string method, params object?[] args) => ProofType.GetMethod(method, All)!.Invoke(null, args);
    private static bool Prove(Fixture f, out string reason)
    {
        object?[] args = [f.Analysis, f.Method, 0x2000UL, null];
        bool answer = (bool)Invoke("TryProve", args)!;
        reason = (string)args[3]!;
        return answer;
    }
    private static bool Equal(Function a, Function b, IReadOnlyList<FrameObject>? af = null, IReadOnlyList<FrameObject>? bf = null)
    {
        object?[] args = [a, b, af ?? Array.Empty<FrameObject>(), bf ?? Array.Empty<FrameObject>(), null];
        return (bool)Invoke("SameGraph", args)!;
    }
    private static bool Private(Fixture f, Function fn, List<FrameObject> frame)
    {
        object?[] args = [f.Analysis, fn, frame, null];
        return (bool)Invoke("FrameIsPrivateAndInitialized", args)!;
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; Os = TargetOs.Android;
            MemoryBase = 0; Memory = new byte[0xB000];
            Sections.Add(new ImageSection(".text", 0x1000, 0x7000, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new ImageSection(".rodata", 0x8000, 0x1000, SectionFlags.Read));
            Sections.Add(new ImageSection(".bss", 0x9000, 0x1000, SectionFlags.Read | SectionFlags.Write | SectionFlags.ZeroFill));
        }
        public void Function(ulong at, uint[] words)
        {
            for (int i = 0; i < words.Length; i++) BitConverter.GetBytes(words[i]).CopyTo(Memory, (int)at + i * 4);
            ulong end = at + (ulong)words.Length * 4;
            FunctionTable.Add(new FunctionRange(at, end, 0));
            // Make the code boundary explicit; an unwind range's end is not itself a FunctionStarts entry.
            BitConverter.GetBytes(0xD65F03C0U).CopyTo(Memory, (int)end);
            FunctionTable.Add(new FunctionRange(end, end + 4, 0));
        }
        public void Byte(ulong at, byte value) => Memory[(int)at] = value;
        public void Word64(ulong at, ulong value) => BitConverter.GetBytes(value).CopyTo(Memory, (int)at);
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly MethodDef Method;
        public readonly ProgramAnalysis Analysis;
        public Fixture(uint[]? original = null, uint[]? candidate = null, string? competitor = null, HelperInfo? classHelper = null)
        {
            Image.Function(0x1000, original ?? [Add(0, 0, 1), Ret]);
            Image.Function(0x2000, candidate ?? [Add(9, 0, 1), Mov(0, 9), Ret]);
            if (competitor != null)
                Image.Function(0x3000, competitor switch
                {
                    "inputs" => [0x9E660000, Ret], // fmov x0,d0: closed double input, integer bits result
                    "match" => [Add(0, 0, 1), Ret],
                    "graph" => [Add(0, 0, 2), Ret],
                    "unknown" => [0x02000000, Ret],
                    _ => throw new ArgumentException("Unknown competitor fixture")
                });
            Image.Function(0x7000, [Ret]);
            Image.Function(0x7100, [Ret]);
            Image.Function(0x7300, [Ret]);
            Image.Function(0x7400, [Ret]);
            Image.Function(0x7500, [Ret]);
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "StrictAliasFixture" };
            var type = new TypeDef { Index = 0, Name = "NumericFunctions", Assembly = assembly };
            type.Sig = Model.Sigs.TypeDef(type);
            TypeSig u8 = Model.Sigs.Primitive(Il2CppTypeEnum.U8);
            Method = new MethodDef { Index = 0, DeclaringType = type, Name = "Increment", Address = 0x1000,
                Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot, ReturnType = u8,
                Parameters = [new ParamDef { Index = 0, Position = 0, Name = "value", Type = u8 }] };
            var definitions = new List<MethodDef> { Method };
            if (competitor != null)
                definitions.Add(new MethodDef { Index = 1, DeclaringType = type, Name = "Competitor", Address = 0x3000,
                    Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot, ReturnType = u8,
                    Parameters = [new ParamDef { Index = 1, Position = 0, Name = "value",
                        Type = competitor == "inputs" ? Model.Sigs.Primitive(Il2CppTypeEnum.R8) : u8 }] });
            type.Methods = definitions.ToArray(); assembly.Types.Add(type);
            Model.Types = [type]; Model.Methods = type.Methods;
            Model.Parameters = definitions.SelectMany(d => d.Parameters).ToArray(); Model.Assemblies = [assembly];
            // The public model owns real initialized caches; only the address table is populated directly.
            typeof(Il2CppModel).GetField("<MethodsByAddress>k__BackingField", All)!.SetValue(Model,
                definitions.ToDictionary(d => d.Address, d => new List<MethodDef> { d }));
            var helpers = new Helpers();
            helpers.Add(0x7000, new HelperInfo(HelperKind.Modf, 2, false, true, "modf") { FloatArgs = 1, IsDouble = true });
            helpers.Add(0x7100, new HelperInfo(HelperKind.MetadataInit, 1, false, false, "metadata"));
            helpers.Add(0x7300, classHelper ?? new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "classinit"));
            helpers.Add(0x7400, new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "alternate-slow"));
            helpers.Add(0x7500, new HelperInfo(HelperKind.ClassInit, 1, false, false, "alternate-void"));
            Analysis = new ProgramAnalysis(Model, helpers);
            Analysis.Defaults.Slots[0x8000] = type;
            Analysis.Defaults.Slots[0x8008] = type;
            Analysis.Klass.CctorFinished = 4;
        }
    }

    private const uint Ret = 0xD65F03C0;
    private static uint Add(int rd, int rn, int value) => 0x91000000U | ((uint)value << 10) | ((uint)rn << 5) | (uint)rd;
    private static uint SubSp(int bytes) => 0xD10003FFU | ((uint)bytes << 10);
    private static uint AddSp(int bytes) => Add(31, 31, bytes);
    private static uint Mov(int rd, int rn) => 0xAA0003E0U | ((uint)rn << 16) | (uint)rd;
    private static uint Str(int register, int offset) => 0xF90003E0U | ((uint)(offset / 8) << 10) | (uint)register;
    private static uint Ldr(int register, int offset) => 0xF94003E0U | ((uint)(offset / 8) << 10) | (uint)register;
    private static uint Bl(ulong at, ulong target) => 0x94000000U | ((uint)(((long)target - (long)at) >> 2) & 0x03FFFFFF);
    private static uint[] Saved(int saved, int allocation, int offset) =>
        [SubSp(allocation), Str(saved, offset), Mov(saved, 0), Add(0, saved, 1), Ldr(saved, offset), AddSp(allocation), Ret];

    // Independent execution of the fixture's integer/save/restore instruction subset. The matcher never
    // consults these concrete observations; they make the positive ABI cases executable rather than textual.
    private static (ulong Result, ulong Sp, ulong[] Registers) Execute(Image image, ulong start, ulong input)
    {
        ulong[] registers = Enumerable.Range(0, 31).Select(x => 0xC000000000000000UL + (ulong)x).ToArray();
        registers[0] = input;
        ulong sp = 0x100000, pc = start;
        var memory = new Dictionary<ulong, ulong>();
        for (int step = 0; step < 64; step++)
        {
            A64Instruction ins = A64Decoder.Decode(image.U32(pc), pc); pc += 4;
            ulong Read(byte r) => r == A64Instruction.Sp ? sp : r == A64Instruction.Zr ? 0UL : registers[r];
            void Write(byte r, ulong value) { if (r == A64Instruction.Sp) sp = value; else if (r != A64Instruction.Zr) registers[r] = value; }
            switch (ins.Op)
            {
                case A64Op.AddImm: Write(ins.Rd, Read(ins.Rn) + (ulong)ins.Imm); break;
                case A64Op.SubImm: Write(ins.Rd, Read(ins.Rn) - (ulong)ins.Imm); break;
                case A64Op.Orr when ins.Rn == A64Instruction.Zr: Write(ins.Rd, Read(ins.Rm)); break;
                case A64Op.Str when ins.Size == 8 && !ins.Vector:
                    memory[Read(ins.Rn) + (ulong)ins.Imm] = Read(ins.Rd); break;
                case A64Op.Ldr when ins.Size == 8 && !ins.Vector:
                    Write(ins.Rd, memory[Read(ins.Rn) + (ulong)ins.Imm]); break;
                case A64Op.Ret: return (registers[0], sp, registers);
                default: throw new NotSupportedException("fixture evaluator: " + ins.Op);
            }
        }
        throw new InvalidOperationException("fixture did not return");
    }

    private static void PhysicalAbi()
    {
        foreach (var bodies in new[]
        {
            (A: new uint[] { Add(0, 0, 1), Ret }, B: new uint[] { Add(9, 0, 1), Mov(0, 9), Ret }),
            (A: Saved(19, 16, 0), B: Saved(20, 32, 16))
        })
        {
            var fixture = new Fixture(bodies.A, bodies.B);
            Check(Prove(fixture, out string why), "Physical proof accepts renamed registers/private saves: " + why);
            foreach (ulong value in new ulong[] { 0, 1, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, ulong.MaxValue })
            {
                var a = Execute(fixture.Image, 0x1000, value);
                var b = Execute(fixture.Image, 0x2000, value);
                Check(a.Result == unchecked(value + 1) && a.Result == b.Result, "Observable integer result agrees for wraparound inputs");
                Check(a.Sp == 0x100000 && b.Sp == a.Sp, "Both stack pointers restored");
                Check(Enumerable.Range(19, 12).All(r => a.Registers[r] == 0xC000000000000000UL + (ulong)r &&
                    b.Registers[r] == a.Registers[r]), "All saved integer registers and LR preserved");
            }
        }
        var floatingSave = new Fixture(candidate:
            [SubSp(16), 0xFD0003E8, 0x1E604008, Add(0, 0, 1), 0xFD4003E8, AddSp(16), Ret]);
        Check(Prove(floatingSave, out string fpWhy), "Actual scalar FP save/clobber/restore preserves both incoming d8 lanes: " + fpWhy);
        var shortRestore = new Fixture(candidate:
            [SubSp(16), 0xFD0003E8, 0x1E604008, Add(0, 0, 1), 0xBD4003E8, AddSp(16), Ret]);
        Check(!Prove(shortRestore, out _), "A scalar single-precision restore cannot preserve the saved high d8 lane");
        var lanes = new Function { Regs = RegisterModel.Arm64 };
        var lb = new Block { Id = 0 }; lanes.Blocks.Add(lb);
        Node lo = Parameter(lanes, 66, VT.I32), hi = Parameter(lanes, 67, VT.I32);
        Node packed = N(lanes, lb, Op.Concat, VT.I64, hi, lo);
        Node low = N(lanes, lb, Op.Trunc, VT.I32, packed);
        Node shift = N(lanes, lb, Op.ShrU, VT.I64, packed, Leaf(lanes, Op.Const, VT.I8, 32));
        Node high = N(lanes, lb, Op.Trunc, VT.I32, shift);
        bool Incoming(Node value, Node expected) => (bool)Invoke("SameIncoming", value, expected, new HashSet<Node>())!;
        Check(Incoming(low, lo) && Incoming(high, hi), "Only exact low/high bit projections identify the corresponding saved lanes");
        Check(!Incoming(low, hi) && !Incoming(high, lo), "Swapped saved lanes are not restoration");
        shift.In[1].Imm = 31;
        Check(!Incoming(high, hi), "A nearby right-shift count is not an exact saved high lane");
        shift.In[1].Imm = 32; packed.In[0].Type = VT.I64;
        Check(!Incoming(low, lo), "A concat with a malformed lane width cannot prove restoration");
        var plain = new Fixture();
        Function ordinary = new A64Lifter(plain.Analysis.Context).Lift(0x1000);
        var proofLifter = (A64Lifter)typeof(A64Lifter).GetConstructor(All, null, [typeof(ILiftContext), typeof(bool)], null)!
            .Invoke([plain.Analysis.Context, true]);
        Function observed = proofLifter.Lift(0x1000);
        Check(ordinary.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Return).In.Length == 10,
            "Default public constructor keeps the original ten return observations");
        Check(observed.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Return).In.Length == 39,
            "Proof mode adds SP, x19..x30 and v8..v15 low lanes");
        Check(!ordinary.Params.ContainsKey(21) && observed.Params.ContainsKey(21),
            "Default Lift does not create proof-only entry reads");
        Check(ordinary.Problems.Count == 0 && observed.Problems.Count == 0, "Proof capture introduces no default side effects");

        var negatives = new List<(string Name, uint[] Code)>
        {
            ("different argument register", [Add(0, 1, 1), Ret]),
            ("different return value", [Add(0, 0, 2), Ret]),
            ("unbalanced SP", [SubSp(16), Add(0, 0, 1), Ret]),
            ("callee-saved integer clobber", [Mov(19, 0), Add(0, 0, 1), Ret]),
            ("platform x18 clobber", [Mov(18, 0), Add(0, 0, 1), Ret]),
            ("unused external load must not disappear in DCE", [0xF9400009, Add(0, 0, 1), Ret]),
            ("callee-saved FP clobber", [0x1E204008, Add(0, 0, 1), Ret]),
            ("unknown helper", [Bl(0x2000, 0x7200), Ret]),
            ("invalid opcode", [0x02000000, Ret]),
            ("CFG cycle", [0x14000000]),
            ("foreign return register", [Add(0, 0, 1), 0xD65F0260]),
            ("escaped SP numeric value", [SubSp(16), Add(0, 31, 0), AddSp(16), Ret])
        };
        foreach (var (name, code) in negatives)
        {
            var fixture = new Fixture(candidate: code);
            Check(!Prove(fixture, out _), "Reject " + name);
        }
        var noRestore = Saved(20, 32, 16); noRestore[4] = 0xD503201F;
        Check(!Prove(new Fixture(Saved(19, 16, 0), noRestore), out _), "Reject a saved register whose actual restore is missing");
    }

    private static Node Leaf(Function f, Op op, VT type, long imm)
    {
        Node n = f.NewNode(op, type, null); n.Imm = imm; return n;
    }
    private static Node Parameter(Function f, int number, VT type)
    {
        Node n = Leaf(f, Op.Param, type, number); f.Params.Add(number, n); return n;
    }
    private static Node N(Function f, Block b, Op op, VT type, params Node[] inputs)
    {
        Node n = f.NewNode(op, type, b, inputs); b.Nodes.Add(n); return n;
    }
    private static void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
    private static Function Diamond(bool reversePreds = false)
    {
        var f = new Function { Regs = RegisterModel.Arm64 };
        Block entry = new() { Id = 0 }, yes = new() { Id = 1 }, no = new() { Id = 2 }, join = new() { Id = 3 };
        f.Blocks.AddRange([entry, yes, no, join]);
        Node p = Parameter(f, 0, VT.I64), zero = Leaf(f, Op.Const, VT.I64, 0), one = Leaf(f, Op.Const, VT.I64, 1);
        Node test = N(f, entry, Op.CmpEq, VT.I1, p, zero);
        N(f, entry, Op.Branch, VT.None, test); Edge(entry, yes); Edge(entry, no);
        Node call = N(f, yes, Op.Call, VT.None, p);
        call.Aux = new CallInfo { Target = 0x7000, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node result = N(f, yes, Op.Proj, VT.I64, call); result.Imm = 0;
        N(f, yes, Op.Jump, VT.None);
        Node other = N(f, no, Op.Add, VT.I64, p, one); N(f, no, Op.Jump, VT.None);
        if (reversePreds) { Edge(no, join); Edge(yes, join); }
        else { Edge(yes, join); Edge(no, join); }
        Node phi = f.NewNode(Op.Phi, VT.I64, join, reversePreds ? [other, result] : [result, other]);
        join.Phis.Add(phi); N(f, join, Op.Return, VT.None, phi);
        return f;
    }

    private static void CompleteGraph()
    {
        Check(Equal(Diamond(), Diamond(true)), "Phi values match corresponding predecessor edges even when predecessor storage order differs");
        void Reject(string name, Action<Function> mutate)
        {
            Function a = Diamond(), b = Diamond(); mutate(b);
            Check(!Equal(a, b), "Full graph proof rejects " + name);
        }
        Reject("different opaque direct target", f => ((CallInfo)f.Blocks[1].Nodes[0].Aux!).Target++);
        Reject("different physical call slot", f => ((CallInfo)f.Blocks[1].Nodes[0].Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("duplicate/captured slot mismatch", f => ((CallInfo)f.Blocks[1].Nodes[0].Aux!).Slots.Add(new(ArgSlotKind.IntReg, 0)));
        Reject("different indirect bit", f => ((CallInfo)f.Blocks[1].Nodes[0].Aux!).Indirect = true);
        Reject("different intrinsic identity", f => ((CallInfo)f.Blocks[1].Nodes[0].Aux!).Intrinsic = "unknown");
        Reject("different noreturn bit", f => ((CallInfo)f.Blocks[1].Nodes[0].Aux!).NoReturn = true);
        Reject("unknown auxiliary payload", f => f.Blocks[2].Nodes[0].Aux = new object());
        Reject("wrong arithmetic literal", f => f.Blocks[2].Nodes[0].In[1].Imm = 2);
        Reject("wrong operation immediate", f => f.Blocks[2].Nodes[0].Imm = 7);
        Reject("wrong projection lane", f => f.Blocks[1].Nodes[1].Imm = 5);
        Reject("swapped phi values without predecessor remapping", f => Array.Reverse(f.Blocks[3].Phis[0].In));
        Reject("wrong phi type", f => f.Blocks[3].Phis[0].Type = VT.I32);
        Reject("missing phi input", f => f.Blocks[3].Phis[0].In = f.Blocks[3].Phis[0].In.Take(1).ToArray());
        Reject("broken reciprocal edge", f => f.Blocks[3].Preds.RemoveAt(0));
        Reject("unreachable body", f => f.Blocks.Add(new Block { Id = 4 }));
        Reject("different exception scope", f => f.Blocks[1].Scope = 0);
        Reject("function Problems", f => f.Problems.Add("unmodeled instruction"));
        Reject("physical input substituted", f => { f.Params[0].Imm = 1; Node p = f.Params[0]; f.Params.Clear(); f.Params.Add(1, p); });
        Reject("undefined return value", f => f.Blocks[3].Nodes[^1].In[0] = Leaf(f, Op.Undef, VT.I64, 0));
        Reject("blockless load", f => f.Blocks[3].Nodes[^1].In[0] = f.NewNode(Op.Load, VT.I64, null, Leaf(f, Op.Const, VT.I64, 0x9000)));
        Reject("blockless projection", f => f.Blocks[1].Nodes[1].Block = null);
        Reject("blockless arithmetic", f => f.Blocks[2].Nodes[0].Block = null);
        Reject("extra ordered memory effect", f =>
        {
            Block b = f.Blocks[2]; Node store = f.NewNode(Op.Store, VT.None, b, Leaf(f, Op.Const, VT.I64, 0x9000), f.Params[0]);
            b.Nodes.Insert(0, store);
        });
        Reject("cycle instead of returning", f =>
        {
            Block join = f.Blocks[3]; join.Nodes[^1].Op = Op.Jump; join.Nodes[^1].In = [];
            Edge(join, f.Blocks[0]);
        });
        Reject("different IEEE NaN payload", f =>
        {
            f.Blocks[2].Nodes[0].In[1].Type = VT.F64; f.Blocks[2].Nodes[0].In[1].Imm = unchecked((long)0x7FF8000000000001UL);
        });
    }

    private static Function FrameFunction(int offset = -16, bool readFirst = false)
    {
        var f = new Function { Regs = RegisterModel.Arm64 };
        var b = new Block { Id = 0 }; f.Blocks.Add(b);
        Node sp = Parameter(f, 31, VT.I64), lo = Parameter(f, 34, VT.I32), hi = Parameter(f, 35, VT.I32);
        Node address = N(f, b, Op.Add, VT.I64, sp, Leaf(f, Op.Const, VT.I64, offset));
        Node? first = readFirst ? N(f, b, Op.Load, VT.I64, address) : null;
        Node call = N(f, b, Op.Call, VT.None, lo, hi, address); call.Addr = 0x1010;
        call.Aux = new CallInfo { Target = 0x7000, Slots = [new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.FloatReg, 1), new(ArgSlotKind.IntReg, 0)] };
        Node load = first ?? N(f, b, Op.Load, VT.I64, address);
        N(f, b, Op.Return, VT.None, load);
        return f;
    }
    private static List<FrameObject> OneFrame(int offset = -16) => [new FrameObject { Offset = offset, Size = 8 }];

    private static void PrivateFrame()
    {
        var fixture = new Fixture();
        Check(Private(fixture, FrameFunction(), OneFrame()), "Known complete Modf write initializes the eight-byte private output");
        Check(Private(fixture, FrameFunction(-32), OneFrame(-32)), "A second physically allocated location has the same private extent");
        Check(Equal(FrameFunction(), FrameFunction(-32), OneFrame(), OneFrame(-32)), "Only a private frame object's location may be alpha-renamed");
        Check(!Private(fixture, FrameFunction(readFirst: true), OneFrame()), "Reject load before the helper writes the local");
        void Reject(string name, Action<Function> mutate)
        {
            Function f = FrameFunction(); mutate(f);
            Check(!Private(fixture, f, OneFrame()), "Private frame proof rejects " + name);
        }
        Reject("returned pointer", f => f.Blocks[0].Nodes[^1].In[0] = f.Blocks[0].Nodes[0]);
        Reject("numeric stack address use", f =>
        {
            Block b = f.Blocks[0]; Node value = f.NewNode(Op.Xor, VT.I64, b, b.Nodes[0], Leaf(f, Op.Const, VT.I64, 1));
            b.Nodes.Insert(b.Nodes.Count - 1, value); b.Nodes[^1].In[0] = value;
        });
        Reject("pointer stored as data", f =>
        {
            Block b = f.Blocks[0]; Node store = f.NewNode(Op.Store, VT.None, b, b.Nodes[0], b.Nodes[0]);
            b.Nodes.Insert(b.Nodes.Count - 1, store);
        });
        Reject("unknown call retaining a pointer", f => ((CallInfo)f.Blocks[0].Nodes[1].Aux!).Target = 0x7200);
        Reject("wrong output register", f => ((CallInfo)f.Blocks[0].Nodes[1].Aux!).Slots[2] = new(ArgSlotKind.IntReg, 1));
        Reject("missing FP lane", f =>
        {
            Node call = f.Blocks[0].Nodes[1]; call.In = [call.In[0], call.In[2]];
            ((CallInfo)call.Aux!).Slots.RemoveAt(1);
        });
        Reject("extra captured slot", f => ((CallInfo)f.Blocks[0].Nodes[1].Aux!).Slots.Add(new(ArgSlotKind.IntReg, 1)));
        Reject("direct incoming SP escape", f => f.Blocks[0].Nodes[^1].In[0] = f.Params[31]);
        Check(!Private(fixture, FrameFunction(), [new() { Offset = -16, Size = 8 }, new() { Offset = -12, Size = 8 }]),
            "Overlapping frame objects are not independent names");
        Check(!Private(fixture, FrameFunction(), [new() { Offset = -16, Size = 4 }]), "A helper output wider than the frame is refused");
        Check(!Private(fixture, FrameFunction(0), [new() { Offset = 0, Size = 8 }]), "Caller memory is never renamed as a private local");

        Function branch = FrameFunction();
        Block entry = branch.Entry;
        Node address = entry.Nodes[0], callNode = entry.Nodes[1], loadNode = entry.Nodes[2], returnNode = entry.Nodes[3];
        entry.Nodes.RemoveRange(1, 3);
        Block writes = new() { Id = 1 }, skips = new() { Id = 2 }, join = new() { Id = 3 };
        branch.Blocks.AddRange([writes, skips, join]);
        Node condition = N(branch, entry, Op.CmpEq, VT.I1, branch.Params[34], Leaf(branch, Op.Const, VT.I32, 0));
        N(branch, entry, Op.Branch, VT.None, condition); Edge(entry, writes); Edge(entry, skips);
        callNode.Block = writes; writes.Nodes.Add(callNode); N(branch, writes, Op.Jump, VT.None);
        N(branch, skips, Op.Jump, VT.None); Edge(writes, join); Edge(skips, join);
        loadNode.Block = join; returnNode.Block = join; join.Nodes.AddRange([loadNode, returnNode]);
        Check(!Private(fixture, branch, OneFrame()), "A write on only one predecessor does not initialize the join");
    }

    private static Function Initialization(Fixture fixture, bool lowBit, bool extraStore = false, ulong slot = 0x8000)
    {
        var f = new Function { Regs = RegisterModel.Arm64 };
        Block guard = new() { Id = 0 }, slow = new() { Id = 1 }, ready = new() { Id = 2 };
        f.Blocks.AddRange([guard, slow, ready]);
        Node value = Parameter(f, 0, VT.I64);
        Node flag = Leaf(f, Op.Const, VT.I64, 0x9000);
        Node load = N(f, guard, Op.Load, VT.I8, flag);
        Node bits = N(f, guard, Op.ZExt, VT.I32, load);
        if (lowBit) bits = N(f, guard, Op.And, VT.I32, bits, Leaf(f, Op.Const, VT.I32, 1));
        Node condition = N(f, guard, Op.CmpNe, VT.I1, bits, Leaf(f, Op.Const, VT.I32, 0));
        N(f, guard, Op.Branch, VT.None, condition); Edge(guard, ready); Edge(guard, slow);
        Node call = N(f, slow, Op.Call, VT.None, Leaf(f, Op.Const, VT.I64, (long)slot));
        call.Aux = new CallInfo { Target = 0x7100, Slots = [new(ArgSlotKind.IntReg, 0)] };
        if (extraStore) N(f, slow, Op.Store, VT.None, Leaf(f, Op.Const, VT.I64, 0x9010), value);
        N(f, slow, Op.Store, VT.None, flag, Leaf(f, Op.Const, VT.I8, 1));
        N(f, slow, Op.Jump, VT.None); Edge(slow, ready);
        N(f, ready, Op.Return, VT.None, value);
        return f;
    }
    private static Function ClassInitialization(Fixture fixture, bool wrongArgument = false)
    {
        var f = new Function { Regs = RegisterModel.Arm64 };
        Block guard = new() { Id = 0 }, slow = new() { Id = 1 }, ready = new() { Id = 2 };
        f.Blocks.AddRange([guard, slow, ready]);
        Node value = Parameter(f, 0, VT.I64);
        Node klass = N(f, guard, Op.Load, VT.I64, Leaf(f, Op.Const, VT.I64, 0x8000));
        Node state = N(f, guard, Op.Add, VT.I64, klass, Leaf(f, Op.Const, VT.I64, 4));
        Node load = N(f, guard, Op.Load, VT.I32, state);
        Node condition = N(f, guard, Op.CmpNe, VT.I1, load, Leaf(f, Op.Const, VT.I32, 0));
        N(f, guard, Op.Branch, VT.None, condition); Edge(guard, ready); Edge(guard, slow);
        Node argument = wrongArgument ? N(f, slow, Op.Load, VT.I64, Leaf(f, Op.Const, VT.I64, 0x8008)) : klass;
        Node call = N(f, slow, Op.Call, VT.None, argument);
        call.Aux = new CallInfo { Target = 0x7300, Slots = [new(ArgSlotKind.IntReg, 0)] };
        N(f, slow, Op.Jump, VT.None); Edge(slow, ready);
        N(f, ready, Op.Return, VT.None, value);
        return f;
    }

    private static object? Normalize(Fixture fixture, Function fn)
    {
        DeadCode.Run(fn);
        return typeof(Normalizer).GetMethod("NormalizeAliasInitialization", All)!.Invoke(new Normalizer(fixture.Analysis), [fn, new HashSet<Node>()]);
    }
    private static bool HasCall(Function fn) => fn.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead && n.Op == Op.Call);
    private static void InitializationProof()
    {
        var fixture = new Fixture();
        foreach (bool lowBit in new[] { false, true })
        {
            Function fn = Initialization(fixture, lowBit);
            object? proof = Normalize(fixture, fn);
            Check(proof is System.Collections.IList { Count: 1 } && !HasCall(fn),
                "The existing complete metadata-init path proof permits " + (lowBit ? "low-bit" : "nonzero") + " guard normalization");
            Check(!fn.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op is Op.Store or Op.Load),
                "Only the proved private guard state disappeared");
        }
        Function klass = ClassInitialization(fixture);
        Check(Normalize(fixture, klass) is System.Collections.IList { Count: 1 } && !HasCall(klass),
            "A complete class-init guard uses the same actual class pointer and metadata identity");
        Function wrongClass = ClassInitialization(fixture, wrongArgument: true);
        Normalize(fixture, wrongClass);
        Check(HasCall(wrongClass), "A different class argument cannot justify dropping class initialization");
        Function reordered = Initialization(fixture, false);
        Node earlier = reordered.NewNode(Op.Call, VT.F64, reordered.Entry, Leaf(reordered, Op.Const, VT.F64, 0));
        earlier.Aux = new CallInfo { Intrinsic = "math.Floor" }; reordered.Entry.Nodes.Insert(0, earlier);
        Check(Normalize(fixture, reordered) == null, "Initialization may not be normalized across an earlier numeric call");
        Function extra = Initialization(fixture, false, extraStore: true);
        Normalize(fixture, extra);
        Check(HasCall(extra) && extra.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Store),
            "An additional observable store prevents initializer-path removal");
        Function unknown = Initialization(fixture, false, slot: 0x8020);
        Normalize(fixture, unknown);
        Check(HasCall(unknown), "Unknown metadata slot cannot justify ignoring a helper");
        fixture.Image.Byte(0x9000, 1);
        Function nonzero = Initialization(fixture, false); Normalize(fixture, nonzero);
        Check(HasCall(nonzero), "Guard private storage must actually be zero-filled/zero initialized");
        fixture.Image.Byte(0x9000, 0);
        Function used = Initialization(fixture, false);
        Block slow = used.Blocks[1], ready = used.Blocks[2];
        Node call = slow.Nodes[0], output = used.NewNode(Op.Proj, VT.I64, slow, call); output.Imm = 0;
        slow.Nodes.Insert(1, output);
        Node phi = used.NewNode(Op.Phi, VT.I64, ready, used.Params[0], output); ready.Phis.Add(phi); ready.Nodes[^1].In[0] = phi;
        Check(Normalize(fixture, used) == null, "An initializer result used as data cannot be silently removed");
    }

    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static int Main(string[] args)
    {
        string groupsText = "physical-abi,complete-graph,private-frame,initialization-proof"; string? report = null;
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            if (args[i] == "--group") groupsText = args[i + 1];
            else if (args[i] == "--report") report = args[i + 1];
            else throw new ArgumentException("--group names --report file");
        }
        var groups = new Dictionary<string, Action> { ["physical-abi"] = PhysicalAbi, ["complete-graph"] = CompleteGraph,
            ["private-frame"] = PrivateFrame, ["initialization-proof"] = InitializationProof, ["nomination"] = Nomination,
            ["class-init-void"] = ClassInitVoid, ["unwind-evidence"] = UnwindEvidence,
            ["static-entry-forwarding"] = StaticEntryForwarding };
        var rows = new List<object>(); bool failed = false;
        foreach (string id in groupsText.Split(',').Distinct())
        {
            int before = assertions; string? error = null;
            try { groups[id](); } catch (Exception e) { failed = true; error = e.ToString(); }
            var row = new { group = id, status = error == null ? "pass" : "fail", assertions = assertions - before, error };
            rows.Add(row); Console.WriteLine(JsonSerializer.Serialize(row));
        }
        string json = JsonSerializer.Serialize(new { suite = "strict-native-aliases", assertions, groups = rows,
            analysis_sha256 = Hash(typeof(CopyMatcher).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            scope = "New bounded proof only. Actual ARM64 lifting and independent small-opcode execution, complete graph rejection boundaries, private-frame initialization, and exact initializer proof. No original game model or historical suite." },
            new JsonSerializerOptions { WriteIndented = true });
        if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        Console.WriteLine(json); return failed ? 1 : 0;
    }
}
