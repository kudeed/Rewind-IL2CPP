using System.Buffers.Binary;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal static class RuntimeCastInterfaceReceiverCases
{
    internal const ulong CastHelper = 0x7800, CastAddress = 0xFF8C;
    internal sealed record Case(Fixture Fixture, CastImage Image, Node Cast, Node Result, Block Source);

    internal static void Run()
    {
        int before = Program.Checks, negative = 0;
        Case c = Create(); HirBuilder builder = Build(c, out HMethod first);
        HTypeExpr cast = CastExpression(first);
        Program.Check(builder.ChosenCalls.ContainsKey(c.Fixture.Dispatch) &&
            builder.TypedInterfaceSearchCollapses.Count == 1 && cast.Op == HTypeOp.RuntimeIsInst,
            "only the retained certified runtime-cast result supplies the original Dispose receiver");
        Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function, builder.TypedInterfaceSearchCollapses,
            c.Fixture.Analysis.Klass, c.Fixture.Analysis.Helpers.KindAt) == 1,
            "the independent original interface-search proof, not the cast helper, authorizes collapse");
        DeadCode.Run(c.Fixture.Function); HMethod body = c.Fixture.Build();
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any() &&
            Program.Expressions(body).OfType<HTypeExpr>().Count(t => t.Op == HTypeOp.RuntimeIsInst) == 1 &&
            Program.Expressions(body).OfType<HCall>().Count(x => ReferenceEquals(x.Method, c.Fixture.Invoke)) == 1,
            "the entire rebuilt method keeps exactly one effectful runtime cast and one original Dispose call");
        int runtime = RuntimeCastInterfaceReceiverRuntime.Verify(c, body);

        foreach (var (name, change) in new (string, Action<Case>)[]
        {
            ("missing-full-helper-effect-certificate", x => x.Fixture.Analysis.Helpers.Add(CastHelper,
                new HelperInfo(HelperKind.ManagedClassIsInst, 2, false, true, "uncertified fixture helper"))),
            ("different-original-BL-target", x => x.Image.Word(CastAddress, CastImage.Link(CastAddress, CastHelper + 4))),
            ("tail-transfer-is-not-the-original-call", x => x.Image.Word(CastAddress, 0x14000000)),
            ("missing-original-call-bytes", x => x.Cast.Addr = x.Result.Addr = 0x900000),
            ("not-the-original-x0-projection", x => x.Result.Imm = CallResult.IntReturn2),
            ("open-interface-target", x => x.Fixture.Interface.GenericParameters =
                [new GenericParam { Index = 710, Position = 0, Name = "T", OwnerType = x.Fixture.Interface }]),
        })
        {
            Case x = Create(); change(x); string native = x.Fixture.IrSnapshot();
            HirBuilder refused = Build(x, out _);
            Program.Check(!refused.ChosenCalls.ContainsKey(x.Fixture.Dispatch) &&
                refused.TypedInterfaceSearchCollapses.Count == 0 && native == x.Fixture.IrSnapshot(),
                name + ": no guessed interface call or native edit follows a refused result source");
            negative++;
        }

        foreach (var (name, change) in new (string, Action<Case, HMethod>)[]
        {
            ("helper-registry-epoch", (x, _) => x.Fixture.Analysis.Helpers.Add(CastHelper,
                new HelperInfo(HelperKind.ManagedClassIsInst, 2, false, true, "replacement certificate") { RuntimeIsInstEffects = true })),
            ("native-call-word-epoch", (x, _) => x.Image.Word(CastAddress, 0xD503201F)),
            ("original-interface-metadata-epoch", (x, _) => x.Fixture.Model.Types[x.Fixture.Interface.Index] = x.Fixture.Receiver),
            ("cast-capture-address-taken", (_, b) => Capture(b).Local.Variable.AddressTaken = true),
            ("cast-capture-declaration", (x, b) => Capture(b).Local.Variable.Type = x.Fixture.Object.Sig),
            ("cast-capture-target-annotation", (x, b) => Capture(b).Local.Type = x.Fixture.Object.Sig),
            ("cast-expression-annotation", (x, b) => CastExpression(b).Type = x.Fixture.Object.Sig),
            ("second-write-to-captured-value", (_, b) =>
                { var saved = Capture(b); saved.Block.Statements.Add(new HAssign(new HLocal(saved.Local.Variable)
                    { Type = saved.Local.Type }, new HConst(null, saved.Local.Type!)) { Address = CastAddress }); }),
            ("cast-moved-after-the-original-search", (_, b) =>
                { var saved = Capture(b); saved.Block.Statements.Remove(saved.Assignment);
                  b.Blocks.Last().Statements.Add(saved.Assignment); }),
            ("effectful-cast-replaced-by-a-pure-test", (_, b) =>
                { var saved = Capture(b); HTypeExpr old = (HTypeExpr)saved.Assignment.Value;
                  int at = saved.Block.Statements.IndexOf(saved.Assignment);
                  saved.Block.Statements[at] = new HAssign(saved.Local,
                    new HTypeExpr(HTypeOp.IsInst, old.Target, old.Operand) { Type = old.Type }) { Address = CastAddress }; }),
        })
        {
            Case x = Create(); HirBuilder retained = Build(x, out HMethod original);
            Program.Check(retained.TypedInterfaceSearchCollapses.Count == 1,
                name + ": the complete original call is proved before evidence changes");
            change(x, original); string native = x.Fixture.IrSnapshot();
            Program.Check(TypedInterfaceSearchCollapse.Fold(x.Fixture.Function, retained.TypedInterfaceSearchCollapses,
                x.Fixture.Analysis.Klass, x.Fixture.Analysis.Helpers.KindAt) == 0 && native == x.Fixture.IrSnapshot(),
                name + ": stale cast/native/metadata evidence cannot erase the original interface search");
            negative++;
        }

        Case crossed = Create(); AddProtectedConsumer(crossed);
        string crossedNative = crossed.Fixture.IrSnapshot();
        HirBuilder across = Build(crossed, out HMethod crossedBody);
        var recorded = (System.Collections.IDictionary)typeof(HirBuilder)
            .GetField("_runtimeInterfaceCastSources", Fixture.Private)!.GetValue(across)!;
        Program.Check(recorded.Contains(crossed.Result) && crossed.Source.Scope == -1 &&
            crossed.Fixture.Start.Scope == 0 && crossedBody.TryRegions.Count == 1 &&
            !crossedBody.Problems.Any(p => p.StartsWith("lift: ", StringComparison.Ordinal) ||
                p.StartsWith("exception handling not reconstructed", StringComparison.Ordinal)),
            "the original runtime cast is valid outside an independently reconstructed protected consumer");
        Program.Check(!across.ChosenCalls.ContainsKey(crossed.Fixture.Dispatch) &&
            across.TypedInterfaceSearchCollapses.Count == 0 && crossedNative == crossed.Fixture.IrSnapshot(),
            "this source increment refuses a cast result crossing EH scope without moving its original effect");
        negative++;

        Console.WriteLine($"V15_RUNTIME_CAST_INTERFACE_RECEIVER_PASS checks={Program.Checks-before} " +
            $"negative={negative} whole_emitted_runtime={runtime}; original_runtime_cast_preserved_once; actual_game_hits_not_claimed");
    }

    private static (HBlock Block, HAssign Assignment, HLocal Local) Capture(HMethod body)
    {
        HTypeExpr cast = CastExpression(body);
        return body.Blocks.SelectMany(b => b.Statements.OfType<HAssign>()
            .Where(a => ReferenceEquals(a.Value, cast) && a.Target is HLocal)
            .Select(a => (b, a, (HLocal)a.Target))).Single();
    }
    private static HTypeExpr CastExpression(HMethod body) => Program.Expressions(body).OfType<HTypeExpr>()
        .Single(t => t.Op == HTypeOp.RuntimeIsInst);
    private static HirBuilder Build(Case c, out HMethod body)
    {
        Fixture f = c.Fixture;
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        body = builder.Build(); return builder;
    }

    internal static Case Create()
    {
        var image = new CastImage(); var f = new Fixture(Result.Void, image: image);
        f.Interface.Assembly.Types.Remove(f.Interface); f.Interface.Assembly = f.Object.Assembly;
        f.Interface.Assembly.Types.Add(f.Interface); f.Interface.Namespace = "System"; f.Interface.Name = "IDisposable";
        f.Invoke.Name = f.Implementation.Name = "Dispose";
        f.Invoke.Parameters = []; f.Implementation.Parameters = [];
        f.Caller.Parameters[0].Type = f.Object.Sig;
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Fixture.Private)!.GetValue(f.Model)!;
        names.Add(f.Interface.FullName, f.Interface);
        f.Analysis.Helpers.Add(CastHelper, new HelperInfo(HelperKind.ManagedClassIsInst, 2, false, true,
            "fixture's separately certified complete runtime cast") { RuntimeIsInstEffects = true });
        var source = new Block { Id = 6, Start = 0xFF80, End = f.Start.Start, Scope = -1 };
        Node stage = f.Argument.In.Single();
        foreach (Node moved in new[] { stage, f.Argument, f.InterfaceNode })
        { f.Start.Nodes.Remove(moved); moved.Block = source; source.Nodes.Add(moved); }
        stage.Addr = source.Start; f.Argument.Addr = stage.Addr; f.InterfaceNode.Addr = source.Start + 8;
        Node call = f.Add(source, Op.Call, VT.None, f.ReceiverNode, f.InterfaceNode); call.Addr = CastAddress;
        call.Aux = new CallInfo { Target = CastHelper, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Node returned = f.Add(source, Op.Proj, VT.I64, call); returned.Imm = CallResult.IntReturn; returned.Addr = call.Addr;
        Node zero = f.Add(source, Op.Const, VT.I64); zero.Imm = 0;
        Node absent = f.Add(source, Op.CmpEq, VT.I1, returned, zero); f.Add(source, Op.Branch, VT.None, absent);
        var exit = new Block { Id = 7, Start = 0x10300, End = 0x10308, Scope = -1 };
        Node answer = f.Add(exit, Op.Const, VT.I64); answer.Imm = 23; f.Add(exit, Op.Return, VT.None, answer);
        source.Succs.Add(exit); source.Succs.Add(f.Start); exit.Preds.Add(source); f.Start.Preds.Add(source);
        f.Function.Blocks.Insert(0, source); f.Function.Blocks.Add(exit);
        f.Function.Address = source.Start; f.Function.End = exit.End;
        f.Klass.In[0] = returned; f.Lookup.In[0] = returned;
        f.Dispatch.In = [f.Pointer, returned, f.Descriptor];
        var dispatchInfo = (CallInfo)f.Dispatch.Aux!; dispatchInfo.Slots.Clear();
        dispatchInfo.Slots.AddRange([new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)]);
        DeadCode.Run(f.Function);
        return new(f, image, call, returned, source);
    }

    private static void AddProtectedConsumer(Case c)
    {
        Fixture f = c.Fixture;
        var exception = new TypeDef { Index = f.Model.Types.Length, Namespace = "System", Name = "Exception",
            Assembly = f.Object.Assembly, Flags = 1, BaseType = f.Object.Sig };
        exception.Sig = f.Model.Sigs.TypeDef(exception); exception.Assembly.Types.Add(exception);
        f.Model.Types = [.. f.Model.Types, exception];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Fixture.Private)!.GetValue(f.Model)!;
        names.Add(exception.FullName, exception);
        var caught = new MethodDef { Index = f.Model.Methods.Length, Name = "Caught", DeclaringType = f.Host,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = f.Caller.ReturnType,
            Address = 0x7B00, Parameters = [new ParamDef { Position = 0, Name = "exception", Type = exception.Sig }] };
        f.Model.Methods = [.. f.Model.Methods, caught]; f.Model.MethodsByAddress[caught.Address] = [caught];
        f.Host.Methods = [.. f.Host.Methods, caught];
        var gate = new Block { Id = 8, Start = 0xFFB0, End = f.Start.Start, Scope = -1 };
        var handler = new Block { Id = 9, Start = 0x10400, End = 0x10440, Scope = 1 };
        Node enter = f.Add(gate, Op.Idiom, VT.I1); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
        f.Add(gate, Op.Branch, VT.None, enter);
        gate.Succs.Add(handler); gate.Succs.Add(f.Start); handler.Preds.Add(gate);
        gate.Preds.Add(c.Source); c.Source.Succs[1] = gate;
        f.Start.Preds.Remove(c.Source); f.Start.Preds.Add(gate); c.Source.End = gate.Start;
        foreach (Block original in new[] { f.Start, f.Header, f.Latch, f.Fast, f.Slow, f.Join }) original.Scope = 0;
        Node wrapper = f.Add(handler, Op.Idiom, VT.I64); wrapper.Imm = (long)IdiomKind.CaughtWrapper; wrapper.Aux = 0;
        Node error = f.Add(handler, Op.Load, VT.I64, wrapper);
        Node call = f.Add(handler, Op.Call, VT.None, error);
        call.Aux = new CallInfo { Target = caught.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node result = f.Add(handler, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn; result.Addr = call.Addr;
        f.Add(handler, Op.Return, VT.None, result);
        f.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = handler.Start });
        f.Function.Blocks.Insert(1, gate); f.Function.Blocks.Add(handler); f.Function.End = handler.End;
    }

    internal sealed class CastImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal CastImage()
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = 0xFF80; Memory = new byte[0x500];
            Sections.Add(new ImageSection("caller", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
            Word(CastAddress, Link(CastAddress, CastHelper)); Word(Fixture.DispatchAddress, 0xD63F0100);
        }
        internal void Word(ulong address, uint word) =>
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(address-MemoryBase)),4), word);
        internal static uint Link(ulong pc, ulong target) =>
            0x94000000u | ((uint)(((long)target-(long)pc)/4) & 0x03FFFFFFu);
    }
}
