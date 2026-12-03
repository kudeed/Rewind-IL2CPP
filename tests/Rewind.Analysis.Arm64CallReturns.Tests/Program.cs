using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static void Check(bool value, string reason)
    {
        assertions++;
        if (!value) throw new InvalidOperationException(reason);
    }
    private static void Set(object target, string name, object value) => target.GetType().GetField(name, All)!.SetValue(target, value);
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static byte[] Words(params uint[] words)
    {
        byte[] bytes = new byte[words.Length * 4];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(4 * i, 4), words[i]);
        return bytes;
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image(byte[]? code = null)
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            code?.CopyTo(Memory, 0);
            Sections.Add(new ImageSection("synthetic", 0x1000, 0x1000, SectionFlags.Read | SectionFlags.Execute));
            if (code != null) FunctionTable.Add(new FunctionRange(0x1000, 0x1000 + (ulong)code.Length, 0));
        }
        public void WriteCode(ulong address, byte[] code) => code.CopyTo(Memory, checked((int)(address - MemoryBase)));
    }
    private sealed class Context(CallShape? shape = null, CallReturn fallback = CallReturn.Unknown, byte[]? code = null) : ILiftContext
    {
        public NativeImage Image { get; } = new Image(code);
        public bool IsFunctionStart(ulong address) => address is 0x1000 or 0x1800;
        public ulong NextFunctionStart(ulong address) => address < 0x1800 ? 0x1800UL : 0;
        public bool IsNoReturn(ulong address) => false;
        public CallShape? ShapeOf(ulong address) => shape;
        public CallReturn ReturnOf(ulong address) => fallback;
    }

    // Exercise the real decoder and EmitCall, while observing all register lanes immediately after
    // the call, before RET/normalization discards values not used by a particular managed signature.
    private sealed class State
    {
        public readonly Function Function = new() { Address = 0x1000, Regs = RegisterModel.Arm64 };
        public readonly Block Block = new() { Start = 0x1000, End = 0x1004 };
        public readonly IrBuilder Builder;
        public readonly SsaBuilder Ssa;
        public readonly A64Lifter Lifter;
        public readonly Node[] Before;
        public State(CallShape? shape, CallReturn fallback)
        {
            Function.Blocks.Add(Block);
            Builder = new IrBuilder(Function) { Current = Block, CurrentAddr = 0x1000 };
            var types = (VT[])typeof(A64Lifter).GetField("VarTypes", All)!.GetValue(null)!;
            Ssa = new SsaBuilder(Function, types); Ssa.Seal(Block);
            Lifter = new A64Lifter(new Context(shape, fallback));
            Set(Lifter, "_fn", Function); Set(Lifter, "_b", Builder);
            Set(Lifter, "_ssa", Ssa); Set(Lifter, "_block", Block);
            for (int r = 0; r < A64Lifter.VarCount; r++)
                Ssa.Write(r, Block, types[r] == VT.Flags ? Builder.Raw(Op.Flags, VT.Flags) : Builder.Const(types[r], 0xA50100 + r));
            Before = Enumerable.Range(0, A64Lifter.VarCount).Select(Read).ToArray();
        }
        public Node Read(int variable) => Ssa.Read(variable, Block);
        public Node Call(bool indirect)
        {
            A64Instruction instruction = A64Decoder.Decode(indirect ? 0xD63F0200U : 0x94000200U, 0x1000); // BLR x16 / BL 0x1800
            Check(instruction.Op == (indirect ? A64Op.Blr : A64Op.Bl), "Allocated branch-and-link instruction decodes");
            try { typeof(A64Lifter).GetMethod("EmitCall", All)!.Invoke(Lifter, [instruction, false, false]); }
            catch (TargetInvocationException e) when (e.InnerException != null)
            {
                System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw();
            }
            Node call = Block.Nodes.Single(n => n.Op == Op.Call);
            Check(call.Aux is CallInfo info && info.Indirect == indirect, "Call records the actual dispatch form");
            Check(Lifter.UnsupportedCounts.Count == 0, "No unsupported instruction hides a clobber");
            return call;
        }
    }
    private static readonly int[] Low = [CallResult.FloatLane0, CallResult.Float1Lane0, CallResult.Float2Lane0, CallResult.Float3Lane0];
    private static readonly int[] High = [CallResult.FloatLane1, CallResult.Float1Lane1, CallResult.Float2Lane1, CallResult.Float3Lane1];
    private static bool IsProjection(Node n, Node call, int id) => n.Op == Op.Proj && n.Type == VT.I32 && n.Imm == id && n.In.Length == 1 && ReferenceEquals(n.In[0], call);

    private static void Inspect(State state, Node call, CallReturn returns, int floats, int ints)
    {
        bool unknown = returns == CallReturn.Unknown;
        bool floating = unknown || returns is CallReturn.Float or CallReturn.Double;
        bool wide = unknown || returns == CallReturn.Double;
        for (int v = 0; v < 4; v++)
        {
            Node lo = state.Read(A64Lifter.VarV + 4 * v), hi = state.Read(A64Lifter.VarV + 4 * v + 1);
            bool expected = floating && v < floats;
            Check(expected ? IsProjection(lo, call, Low[v]) : lo.Op == Op.Undef, "Low FP lane has exactly its own result or an explicit clobber");
            Check(expected && wide ? IsProjection(hi, call, High[v]) : hi.Op == Op.Undef, "High FP lane is fresh for double/unknown returns only");
            Check(!ReferenceEquals(lo, state.Before[A64Lifter.VarV + 4 * v]) && !ReferenceEquals(hi, state.Before[A64Lifter.VarV + 4 * v + 1]),
                "No possible result retains a pre-call argument");
        }
        Check(Enumerable.Range(4, 28).All(v => Enumerable.Range(0, 2).All(l =>
            v is >= 8 and < 16
                ? ReferenceEquals(state.Read(A64Lifter.VarV + 4 * v + l), state.Before[A64Lifter.VarV + 4 * v + l])
                : state.Read(A64Lifter.VarV + 4 * v + l).Op == Op.Undef)),
            "Only v8-v15 low 64 bits are preserved; v4-v7 and v16-v31 are clobbered");
        Check(Enumerable.Range(0, 32).All(v => state.Read(A64Lifter.VarV + 4 * v + 2).Op == Op.Undef &&
            state.Read(A64Lifter.VarV + 4 * v + 3).Op == Op.Undef), "All upper 64-bit SIMD lanes are clobbered");
        for (int r = 0; r < 2; r++)
        {
            Node n = state.Read(r); bool expected = unknown || returns == CallReturn.Integer && r < ints;
            Check(expected ? n.Op == Op.Proj && n.Imm == (r == 0 ? CallResult.IntReturn : CallResult.IntReturn2) &&
                n.Type == VT.I64 && ReferenceEquals(n.In[0], call) : n.Op == Op.Undef, "Integer result/clobber convention remains independent");
        }
        Check(Enumerable.Range(2, 17).All(r => state.Read(r).Op == Op.Undef) && state.Read(30).Op == Op.Undef &&
            state.Read(A64Lifter.VarFlags).Op == Op.Undef, "Caller-saved GPRs, LR and NZCV remain clobbered");
        Check(Enumerable.Range(19, 11).Append(A64Lifter.VarSp).Append(A64Lifter.VarTpidr)
            .All(r => ReferenceEquals(state.Read(r), state.Before[r])), "Preserved GPRs, stack and thread pointer are unchanged");
        int expectedProjections = (unknown ? 2 : returns == CallReturn.Integer ? ints : 0) + (floating ? floats * (wide ? 2 : 1) : 0);
        Check(state.Block.Nodes.Count(n => n.Op == Op.Proj) == expectedProjections, "No result projections beyond the proved or possible return registers");
    }

    private static void UnknownState()
    {
        foreach (bool indirect in new[] { false, true })
        {
            var state = new State(null, CallReturn.Unknown);
            Node call = state.Call(indirect); Inspect(state, call, CallReturn.Unknown, 4, 2);
            var info = (CallInfo)call.Aux!;
            Check(info.Slots.Count == 29 + (indirect ? 1 : 0) && call.In.Length == info.Slots.Count,
                "Speculative input capture is unchanged by return capture");
            if (indirect)
                Check(info.Slots[0].Kind == ArgSlotKind.Target && ReferenceEquals(call.In[0], state.Before[16]),
                    "The indirect target is the pre-call x16, not a result");
        }
        // An input-only shape still has no proof of the return width; its default FloatResults=1
        // cannot truncate a result whose managed signature will be recovered later.
        var inputOnly = new State(new CallShape { Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] }, CallReturn.Unknown);
        Node inputCall = inputOnly.Call(false); Inspect(inputOnly, inputCall, CallReturn.Unknown, 4, 2);
        Check(((CallInfo)inputCall.Aux!).Slots.Count == 1, "Exact input slots do not imply an exact return convention");

        // The public whole-function path has a real LR-save/restore pair and a BLR whose signature
        // cannot be supplied by ShapeOf. Its raw RET must carry all four independent result members.
        var context = new Context(code: Words(0xA9BF7BFDU, 0xD63F0200U, 0xA8C17BFDU, 0xD65F03C0U));
        var lifter = new A64Lifter(context); Function fn = lifter.Lift(0x1000);
        Node nativeCall = fn.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Call);
        Node ret = fn.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Return);
        int[] positions = [1, 4, 6, 8];
        Check(fn.Problems.Count == 0 && lifter.UnsupportedCounts.Count == 0, "Public native lift accepts the complete indirect-call function");
        Check(Enumerable.Range(0, 4).All(v => IsProjection(ret.In[positions[v]], nativeCall, Low[v]) &&
            IsProjection(ret.In[positions[v] + 1], nativeCall, High[v])), "Raw RET observes all possible HFA components from the actual BLR");
    }

    private static void KnownState()
    {
        var cases = new List<(CallReturn Returns, int Floats, int Ints)>
        {
            (CallReturn.Void, 1, 1), (CallReturn.Integer, 1, 1), (CallReturn.Integer, 1, 2)
        };
        foreach (var result in new[] { CallReturn.Float, CallReturn.Double })
            for (int count = 1; count <= 4; count++) cases.Add((result, count, 1));
        foreach (var test in cases)
        {
            var state = new State(new CallShape { Slots = [], Returns = test.Returns, FloatResults = test.Floats, IntResults = test.Ints }, CallReturn.Unknown);
            Node call = state.Call(false); Inspect(state, call, test.Returns, test.Floats, test.Ints);
            Check(call.In.Length == 0, "Known no-argument shape stays exact");
        }
        foreach (var result in new[] { CallReturn.Float, CallReturn.Double, CallReturn.Void, CallReturn.Integer })
        {
            var state = new State(null, result);
            Inspect(state, state.Call(false), result, 1, 1);
        }
    }

    private sealed record Compiled(Type Aggregate, MethodInfo Run, FieldInfo Expected, FieldInfo Calls);
    private static Compiled Compile(bool wide, int count)
    {
        // Callee's signature is in the model but deliberately unavailable to the raw lifter.
        // This isolates late signature discovery, the same AfterCall path used by BLR. The callee
        // body is an explicit CLR test stub; only the caller goes through native recovery.
        var image = new Image(Words(0xA9BF7BFDU, 0x940001FFU, 0xA8C17BFDU, 0xD65F03C0U));
        image.WriteCode(0x1800, Words(0xD4200000U));
        image.FunctionTable.Add(new FunctionRange(0x1800, 0x1804, 0));
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null, [typeof(byte[]), typeof(int), typeof(int)], null)!
            .Invoke([new byte[32], 39, 3900]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null, [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
        var model = new Il2CppModel(image, metadata, binary);
        string name = "LateHfaFixture" + Guid.NewGuid().ToString("N");
        var assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
        model.Assemblies = [assembly];
        var aggregate = new TypeDef { Index = 0, Assembly = assembly, Namespace = "Fixture", Name = "Aggregate",
            Token = 0x02000001, IsValueType = true, Flags = TypeDef.SequentialLayout | TypeDef.Sealed | 1 };
        aggregate.Sig = model.Sigs.TypeDef(aggregate);
        var owner = new TypeDef { Index = 1, Assembly = assembly, Namespace = "Fixture", Name = "Caller", Token = 0x02000002,
            Flags = TypeDef.Sealed | 1 };
        owner.Sig = model.Sigs.TypeDef(owner);
        model.Types = [aggregate, owner]; assembly.Types.AddRange(model.Types);
        TypeSig scalar = model.Sigs.Primitive(wide ? Il2CppTypeEnum.R8 : Il2CppTypeEnum.R4);
        aggregate.Fields = Enumerable.Range(0, count).Select(i => new FieldDef { Index = i, DeclaringType = aggregate,
            Name = "v" + i, Type = scalar, Offset = 16 + i * (wide ? 8 : 4), Attrs = 6, Token = (uint)(0x04000001 + i) }).ToArray();
        var expected = new FieldDef { Index = count, DeclaringType = owner, Name = "Expected", Type = aggregate.Sig,
            Attrs = 6 | 0x10, Token = (uint)(0x04000001 + count) };
        var calls = new FieldDef { Index = count + 1, DeclaringType = owner, Name = "Calls", Type = model.Sigs.Primitive(Il2CppTypeEnum.I4),
            Attrs = 6 | 0x10, Token = (uint)(0x04000002 + count) };
        owner.Fields = [expected, calls]; model.Fields = [.. aggregate.Fields, expected, calls];
        MethodDef Make(int index, string methodName, ulong address) => new() { Index = index, DeclaringType = owner,
            Name = methodName, Address = address, ReturnType = aggregate.Sig, Token = (uint)(0x06000001 + index),
            Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot, ImplFlags = 8 };
        MethodDef caller = Make(0, "Run", 0x1000), callee = Make(1, "Get", 0x1800);
        owner.Methods = [caller, callee]; model.Methods = owner.Methods;
        model.MethodsByAddress[caller.Address] = [caller]; model.MethodsByAddress[callee.Address] = [callee];
        var program = new ProgramAnalysis(model, new Helpers());
        var known = program.Context.ShapeProvider;
        program.Context.ShapeProvider = address => address == callee.Address ? null : known?.Invoke(address);
        MethodAbi abi = program.Abi.For(caller, [], []);
        Check(abi.Return == ReturnKind.FloatAggregate && abi.ReturnCount == count && abi.ReturnIsDouble == wide,
            "Model classifies the synthetic aggregate using actual AAPCS64 layouts");
        HMethod recovered = new MethodPipeline(program).Recover(caller);
        Check(recovered.Problems.Count == 0, "Complete caller recovery has no hidden problems: " + string.Join("; ", recovered.Problems));
        var emitter = new AssemblyEmitter(model); emitter.Build();
        var module = emitter[owner].Module;
        emitter[owner].BaseType = module.ImportReference(typeof(object));
        emitter[aggregate].BaseType = module.ImportReference(typeof(ValueType));
        using var coreLibrary = EmissionCoreLibrary.Attach(model, emitter);
        string? issue = new BodyEmitter(emitter, model).Emit(caller, recovered);
        Check(issue == null, "Actual BodyEmitter accepts the recovered late-bound HFA caller: " + issue);
        Check(emitter[caller].Body.Instructions.Count(i => i.OpCode.Code is Code.Call or Code.Callvirt) == 1,
            "The recovered caller invokes its callee exactly once");
        // Independent managed callee produces caller-controlled components and an observable count.
        var body = new Mono.Cecil.Cil.MethodBody(emitter[callee]);
        emitter[callee].Body = body; var il = body.GetILProcessor();
        il.Append(il.Create(OpCodes.Ldsfld, emitter[calls])); il.Append(il.Create(OpCodes.Ldc_I4_1)); il.Append(il.Create(OpCodes.Add));
        il.Append(il.Create(OpCodes.Stsfld, emitter[calls])); il.Append(il.Create(OpCodes.Ldsfld, emitter[expected])); il.Append(il.Create(OpCodes.Ret));
        using var stream = new MemoryStream(); emitter.Assemblies[assembly].Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type loadedOwner = loaded.GetType("Fixture.Caller", true)!;
        return new Compiled(loaded.GetType("Fixture.Aggregate", true)!, loadedOwner.GetMethod("Run")!,
            loadedOwner.GetField("Expected")!, loadedOwner.GetField("Calls")!);
    }
    private static void LateHfaClr()
    {
        foreach (bool wide in new[] { false, true })
        foreach (int count in new[] { 2, 3, 4 })
        {
            Compiled compiled = Compile(wide, count);
            ulong[][] samples = wide
                ? [[0x3ff4000000000000, 0xc004000000000000, 0x400e000000000000, 0xc011000000000000],
                   [0x8000000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x0000000000000001],
                   [0x7ff8000000000042, 0x3fefffffffffffff, 0x0010000000000000, 0x7fefffffffffffff]]
                : [[0x3fa00000, 0xc0200000, 0x40700000, 0xc0880000],
                   [0x80000000, 0x7f800000, 0xff800000, 0x00000001],
                   [0x7fc00042, 0x3f7fffff, 0x00800000, 0x7f7fffff]];
            foreach (ulong[] sample in samples)
            {
                object expected = Activator.CreateInstance(compiled.Aggregate)!;
                for (int k = 0; k < count; k++)
                    compiled.Aggregate.GetField("v" + k)!.SetValue(expected, wide
                        ? (object)BitConverter.UInt64BitsToDouble(sample[k]) : BitConverter.UInt32BitsToSingle((uint)sample[k]));
                compiled.Expected.SetValue(null, expected); compiled.Calls.SetValue(null, 0);
                object actual = compiled.Run.Invoke(null, null)!;
                Check((int)compiled.Calls.GetValue(null)! == 1, "HFA recovery preserves one observable callee execution");
                for (int k = 0; k < count; k++)
                {
                    object component = compiled.Aggregate.GetField("v" + k)!.GetValue(actual)!;
                    ulong bits = wide ? BitConverter.DoubleToUInt64Bits((double)component) : BitConverter.SingleToUInt32Bits((float)component);
                    Check(bits == sample[k], "Emitted CLR preserves each independent HFA component, including exact special-value bits");
                }
            }
        }
    }
    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group <unknown-fp-state|known-fp-state|late-hfa-clr|all> and/or --report <file>.");
        }
        var groups = new Dictionary<string, Action> { ["unknown-fp-state"] = UnknownState, ["known-fp-state"] = KnownState, ["late-hfa-clr"] = LateHfaClr };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception e) { failed.Add(name + ": " + e); Console.Error.WriteLine(e); }
        }
        string json = JsonSerializer.Serialize(new { suite = "arm64-call-returns", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(A64Lifter).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "New call-result groups only. Actual BL/BLR decoding and raw state; complete native caller recovery, BodyEmitter and CLR execution with an explicit synthetic managed callee stub." },
            new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
