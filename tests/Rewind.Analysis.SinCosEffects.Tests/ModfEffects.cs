using System.Diagnostics;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    private const ulong ModF = 0x1100, ModD = 0x1110, ModUnknownPrecision = 0x1120;

    private static Node ModfCall(Effects effects, bool wide, Node whole, bool reverse = false, ulong target = 0)
    {
        var pieces = new List<(ArgSlot Slot, Node Value)>
        {
            (new(ArgSlotKind.FloatReg, 0), new() { Op = Op.Const, Type = VT.I32, Imm = wide ? 0 : 0x3f000000 }),
            (new(ArgSlotKind.IntReg, effects.Abi.Sine), whole)
        };
        if (wide) pieces.Add((new(ArgSlotKind.FloatReg, 1), new() { Op = Op.Const, Type = VT.I32, Imm = 0x3fe00000 }));
        if (reverse) pieces.Reverse();
        return new Node { Op = Op.Call, Type = VT.None, In = pieces.Select(p => p.Value).ToArray(),
            Aux = new CallInfo { Target = target != 0 ? target : wide ? ModD : ModF, Slots = pieces.Select(p => p.Slot).ToList() } };
    }

    private static int ModfOutput(Node call) => ((CallInfo)call.Aux!).Slots.FindIndex(s => s.Kind == ArgSlotKind.IntReg);

    private static void ModfEffects()
    {
        ModfLifterSlots();
        foreach (AbiCase abi in Abis)
            foreach (bool wide in new[] { false, true })
                foreach (bool reverse in new[] { false, true })
                {
                    var e = new Effects(abi); Node call = ModfCall(e, wide, Address(Param(), -56), reverse);
                    int output = ModfOutput(call), bytes = wide ? 8 : 4;
                    Check(e.Size(call, output) == bytes, abi.Registers.Name + " modf output has exact scalar extent");
                    Check(e.Write(call, output), "modf output is assigned before any read of its old contents");
                    Check(!e.Read(call, output), "modf output is not read-only");
                    Check(!e.CanRemove(call, output), "unused modf output never makes the call removable");
                    Check(((CallInfo)call.Aux!).Slots.Select((s, i) => (s, i)).Where(p => p.s.Kind == ArgSlotKind.FloatReg)
                        .All(p => e.Size(call, p.i) < 0 && !e.Write(call, p.i)), "floating lanes are not output pointers");
                }
        ModfStackLifetime();
        ModfRejectedShapes();
        ModfDisabled();
    }

    // Capture through the actual shape builder and machine lifters, independent of ModfCall's hand-written IR.
    private sealed class ModfCodeImage : NativeImage
    {
        public const ulong Start = 0x5000;
        public ulong End { get; }
        public override ImageFormat Format => Arch == CpuArch.Arm64 ? ImageFormat.Elf : ImageFormat.PE;
        public ModfCodeImage(CpuArch arch, ulong target)
        {
            Arch = arch; PointerSize = 8; MemoryBase = 0; Memory = new byte[0x6000];
            byte[] code = arch == CpuArch.Arm64
                ? BitConverter.GetBytes(0x94000000U | ((uint)(((long)target - (long)Start) >> 2) & 0x03ffffffU))
                    .Concat(BitConverter.GetBytes(0xd65f03c0U)).ToArray()
                : new byte[] { 0xe8 }.Concat(BitConverter.GetBytes(checked((int)((long)target - (long)Start - 5)))).Append((byte)0xc3).ToArray();
            code.CopyTo(Memory, (int)Start); End = Start + (ulong)code.Length;
            Sections.Add(new ImageSection(".text", Start, (ulong)code.Length, SectionFlags.Read | SectionFlags.Execute));
        }
    }
    private sealed class ModfLiftContext(ModfCodeImage image, ProgramAnalysis analysis, ulong target) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong at) => at == ModfCodeImage.Start || at == target;
        public ulong NextFunctionStart(ulong at) => at < image.End ? image.End : 0;
        public bool IsNoReturn(ulong at) => false;
        public CallShape? ShapeOf(ulong at) => analysis.ShapeOf(at);
    }
    private static void ModfLifterSlots()
    {
        foreach (AbiCase abi in Abis)
            foreach (bool wide in new[] { false, true })
            {
                var e = new Effects(abi); ulong target = wide ? ModD : ModF;
                var image = new ModfCodeImage(abi.Registers == RegisterModel.Arm64 ? CpuArch.Arm64 : CpuArch.X64, target);
                var context = new ModfLiftContext(image, e.Analysis, target);
                IMachineLifter lifter = abi.Registers == RegisterModel.Arm64 ? new A64Lifter(context) : new X64Lifter(context);
                Function fn = lifter.Lift(ModfCodeImage.Start);
                Node call = fn.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Call && n.Aux is CallInfo i && i.Target == target);
                var info = (CallInfo)call.Aux!;
                ArgSlot[] expected = wide
                    ? [new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.FloatReg, 1), new(ArgSlotKind.IntReg, abi.Sine)]
                    : [new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.IntReg, abi.Sine)];
                Check(fn.Problems.Count == 0 && info.Slots.SequenceEqual(expected), "real lifter captures the literal ABI scalar slots");
                Check(call.In.Length == expected.Length && call.In.Where((_, i) => i < expected.Length - 1).All(n => n.Type == VT.I32) &&
                    call.In[^1].Type == VT.I64, "real float/double lanes and pointer have the proven widths");
                int output = ModfOutput(call);
                Check(e.Size(call, output) == (wide ? 8 : 4) && e.Write(call, output) && !e.CanRemove(call, output),
                    "actual captured call receives only the scalar output effect");
            }
    }

    private sealed class ModfStackFixture
    {
        public readonly Function Function;
        public readonly Effects Effects;
        public readonly Node Helper, Result, Return;
        public readonly List<Node> SavedStores = [];
        public readonly int Bytes, Offset;
        public ModfStackFixture(AbiCase abi, bool wide)
        {
            Effects = new Effects(abi); Bytes = wide ? 8 : 4; Offset = -48 - Bytes;
            Function = new Function { Regs = abi.Registers, Address = 0x6000 };
            var entry = new Block { Id = 0 }; Function.Blocks.Add(entry);
            var ir = new IrBuilder(Function) { Current = entry };
            Node sp = Function.NewNode(Op.Param, VT.I64, null); Function.Params[Function.Regs.StackPointer] = sp;
            Node At(int offset) => ir.Add(sp, ir.Const(VT.I64, offset));
            for (int i = 0; i < 4; i++)
                SavedStores.Add(ir.Raw(Op.Store, VT.None, At(-48 + 8 * i), ir.Const(VT.I64, 0x12340000 + i)));
            Helper = ModfCall(Effects, wide, At(Offset));
            Helper.Block = entry; Helper.Id = Function.NextId++; entry.Nodes.Add(Helper);
            Result = ir.Raw(Op.Load, VTExtensions.IntOfBytes(Bytes), At(Offset));
            var saved = Enumerable.Range(0, 4).Select(i => ir.Raw(Op.Load, VT.I64, At(-48 + i * 8))).ToArray();
            Return = ir.Raw(Op.Return, VT.None, [Result, .. saved]);
        }
        public List<FrameObject> Run(bool precise) => StackPromotion.Run(Function, (call, input) => precise ? Effects.Size(call, input) : -1);
    }
    private static void ModfStackLifetime()
    {
        foreach (AbiCase abi in Abis)
            foreach (bool wide in new[] { false, true })
            {
                var old = new ModfStackFixture(abi, wide); List<FrameObject> oldFrame = old.Run(false);
                Check(oldFrame.Count == 1 && oldFrame[0].Offset == old.Offset && oldFrame[0].Size == old.Bytes + 32,
                    "unbounded output reproduces the false escape of four adjacent saved registers");
                Check(old.SavedStores.All(n => !n.Dead), "baseline keeps the saved-register memory");
                var fixedCase = new ModfStackFixture(abi, wide); List<FrameObject> frame = fixedCase.Run(true);
                Check(frame.Count == 1 && frame[0].Offset == fixedCase.Offset && frame[0].Size == fixedCase.Bytes,
                    "bounded output retains only its 4/8-byte local");
                Check(fixedCase.SavedStores.All(n => n.Dead), "unrelated saved registers promote back to values");
                Check(fixedCase.Return.In.Skip(1).Select((n, i) => n.IsConst && n.Imm == 0x12340000 + i).All(x => x),
                    "all four restored values survive promotion exactly");
                Check(!fixedCase.Helper.Dead && !fixedCase.Result.Dead && ReferenceEquals(fixedCase.Return.In[0], fixedCase.Result),
                    "the helper and the read of its output remain in their original order");
            }
    }

    private static void ModfRejectedShapes()
    {
        foreach (AbiCase abi in Abis)
            foreach (bool wide in new[] { false, true })
            {
                var e = new Effects(abi);
                void Reject(string reason, Action<Node, CallInfo> change)
                {
                    Node call = ModfCall(e, wide, Param()); var info = (CallInfo)call.Aux!; change(call, info);
                    Check(Enumerable.Range(0, call.In.Length).All(i => e.Size(call, i) < 0 && !e.Write(call, i)), reason);
                }
                Reject("the other ABI's integer position is not an output", (n, i) => i.Slots[ModfOutput(n)] = new(ArgSlotKind.IntReg, abi.Sine == 0 ? 1 : 0));
                Reject("stack position is not the scalar output register", (n, i) => i.Slots[ModfOutput(n)] = new(ArgSlotKind.Stack, 0));
                Reject("narrow pointer cannot bound output memory", (n, _) => n.In[ModfOutput(n)] = new() { Op = Op.Const, Type = VT.I32 });
                Reject("default helper precision is not a scalar signature", (_, i) => i.Target = ModUnknownPrecision);
                Reject("unknown helper has no output proof", (_, i) => i.Target = UnknownKind);
                Reject("unknown target has no output proof", (_, i) => i.Target = UnknownTarget);
                Reject("indirect target cannot borrow helper effects", (_, i) => i.Indirect = true);
                Reject("intrinsic cannot borrow direct helper effects", (_, i) => i.Intrinsic = "unknown");
                Reject("missing captured input rejects the full mapping", (n, _) => n.In = n.In[..^1]);
                Reject("missing slot rejects the full mapping", (_, i) => i.Slots.RemoveAt(i.Slots.Count - 1));
                Reject("duplicate output slot is ambiguous", (_, i) => i.Slots[0] = new(ArgSlotKind.IntReg, abi.Sine));
                Reject("contradictory float/double precision is unknown", (_, i) => i.Target = wide ? ModF : ModD);
                Reject("unrelated floating register is not the input scalar", (_, i) => i.Slots[0] = new(ArgSlotKind.FloatReg, 4));
                Reject("whole 64-bit float is not a captured 32-bit lane", (n, _) => n.In[0] = new() { Op = Op.Const, Type = VT.I64 });
                Reject("extra unproven integer input is conservative", (n, i) =>
                    { n.In = [.. n.In, Param()]; i.Slots.Add(new(ArgSlotKind.IntReg, 7)); });
                if (wide) Reject("duplicate low double lane cannot supply its high lane", (_, i) => i.Slots[^1] = new(ArgSlotKind.FloatReg, 0));
                Node valid = ModfCall(e, wide, Param());
                Check(e.Size(valid, -1) < 0 && !e.Write(valid, -1), "negative input index is conservative");
                Check(e.Size(valid, valid.In.Length) < 0 && !e.Write(valid, valid.In.Length), "past-end input index is conservative");
            }
    }

    private static int ModfGuardChild()
    {
        try
        {
            Check(Environment.GetEnvironmentVariable("REWIND_NO_HELPER_EXTENTS") != null, "guard is set before type initialization");
            foreach (AbiCase abi in Abis)
                foreach (bool wide in new[] { false, true })
                {
                    var e = new Effects(abi); Node call = ModfCall(e, wide, Param()); int output = ModfOutput(call);
                    Check(e.Size(call, output) < 0 && !e.Write(call, output), "NoHelperExtents disables modf extent and write-only claims");
                }
            Console.WriteLine(JsonSerializer.Serialize(new { modf_disabled_child = true, assertions }));
            return 0;
        }
        catch (Exception e) { Console.Error.WriteLine(e); return 1; }
    }
    private static void ModfDisabled()
    {
        string executable = Environment.ProcessPath ?? throw new InvalidOperationException("No current executable");
        var start = new ProcessStartInfo(executable) { UseShellExecute = false, RedirectStandardOutput = true, RedirectStandardError = true };
        if (Path.GetFileNameWithoutExtension(executable).Equals("dotnet", StringComparison.OrdinalIgnoreCase))
            start.ArgumentList.Add(typeof(Program).Assembly.Location);
        start.ArgumentList.Add("--modf-guard-child"); start.Environment["REWIND_NO_HELPER_EXTENTS"] = "1";
        using Process child = Process.Start(start) ?? throw new InvalidOperationException("No modf guard child");
        Task<string> output = child.StandardOutput.ReadToEndAsync(), error = child.StandardError.ReadToEndAsync();
        if (!child.WaitForExit(30000)) { child.Kill(); throw new TimeoutException("modf guard child exceeded 30 seconds"); }
        string stdout = output.GetAwaiter().GetResult(), stderr = error.GetAwaiter().GetResult();
        Check(child.ExitCode == 0, "isolated modf guard result: " + stderr);
        using JsonDocument result = JsonDocument.Parse(stdout);
        Check(result.RootElement.GetProperty("modf_disabled_child").GetBoolean(), "modf guard actually ran");
        assertions += result.RootElement.GetProperty("assertions").GetInt32();
    }
}
