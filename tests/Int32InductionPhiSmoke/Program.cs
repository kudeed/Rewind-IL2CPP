using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private static int checks, positive, negative, builders;
    private static void Main()
    {
        foreach (var (name, reverse, movz, counter) in new[]
        {
            ("zero-based-w25", false, false, 25), ("reverse-predecessor-order", true, false, 25),
            ("movz-zero-w19", false, true, 19), ("callee-saved-w28", false, false, 28)
        })
        {
            var f = new LoopFixture(reverse, movz, counter);
            Check(f.Proof() is { } proof && LoopFixture.Current(proof), name + ": current graph/native witness");
            Accepted(f, name); positive++;
        }
        foreach (var (name, change) in new (string, Action<LoopFixture>)[]
        {
            ("wrong-native-counter-width", f => f.Image.Put(f.Step.Addr, 0x91000739)),
            ("flag-setting-increment", f => f.Image.Put(f.Step.Addr, 0x31000739)),
            ("wrong-native-copy", f => f.Image.Put(f.Physical.Addr, 0xAA1903E1)),
            ("wrong-native-backedge", f => f.Image.Put(f.Step.Addr + 4, CounterImage.Branch(f.Step.Addr + 4, f.Exit.Start))),
            ("direct-native-call", f => f.Image.Put(f.F.Dispatch.Addr, 0x94000000)),
            ("missing-zero-seed", f => f.Image.Put(f.SeedPc, 0xD503201F)),
            ("counter-overwrite-after-zero", f => f.Image.Put(f.SeedPc + 4, 0x52800039)),
            ("writeback-overwrites-counter", f => f.Image.Put(f.SeedPc + 4, 0xF8408723)),
            ("nonzero-initial-value", f => f.Zero.Imm = 1),
            ("increment-is-not-one", f => f.One.Imm = 2),
            ("signed-long-parameter", f => f.F.Invoke.Parameters[0].Type = f.F.Long),
            ("unsigned-parameter", f => f.F.Invoke.Parameters[0].Type = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.U4)),
            ("floating-parameter", f => f.F.Invoke.Parameters[0].Type = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.R4)),
            ("noncanonical-int-parameter", f => f.F.Invoke.Parameters[0].Type = new PrimitiveSig(Il2CppTypeEnum.I4, null)),
            ("enum-is-not-canonical-int", f =>
            {
                var type = new TypeDef { Index = 6, Namespace = "Fixture", Name = "CounterEnum", Assembly = f.F.Host.Assembly,
                    Flags = 1 | TypeDef.Sealed, IsValueType = true, IsEnum = true,
                    EnumUnderlyingType = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4) };
                type.Sig = f.F.Model.Sigs.TypeDef(type); type.Assembly.Types.Add(type);
                f.F.Model.Types = [.. f.F.Model.Types, type]; f.F.Invoke.Parameters[0].Type = type.Sig;
            }),
            ("ambiguous-caller-address", f => f.F.Model.MethodsByAddress[f.F.Caller.Address] = [f.F.Caller, f.F.Stage]),
            ("wrong-caller-address", f => f.F.Caller.Address += 4),
            ("unknown-caller-address", f => f.F.Model.MethodsByAddress.Remove(f.F.Caller.Address)),
            ("extra-latch-call", f =>
            {
                Node call = f.F.Insert(f.Latch.Terminator!, Op.Call, VT.None, f.F.Function.Params[1]);
                call.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            })
        })
        {
            var f = new LoopFixture(); change(f); Rejected(f, name); negative++;
        }
        // Malformed MIR is tested at the proof boundary, never passed to the general builder.
        foreach (var (name, change) in new (string, Action<LoopFixture>)[]
        {
            ("dead-phi", f => f.Phi.Dead = true),
            ("wide-phi", f => f.Phi.Type = VT.I64),
            ("float-phi", f => f.Phi.Type = VT.F32),
            ("narrow-phi", f => f.Phi.Type = VT.I16),
            ("wide-step", f => f.Step.Type = VT.I64),
            ("step-subtraction", f => f.Step.Op = Op.Sub),
            ("computed-seed", f => { f.Zero.Op = Op.Add; f.Zero.In = [f.One, f.One]; }),
            ("mixed-step-source", f => f.Step.In[0] = f.F.Function.Params[1]),
            ("extra-phi-arm", f => f.Phi.In = [f.Zero, f.Step, f.One]),
            ("extra-header-predecessor", f => LoopFixture.Link(f.Exit, f.F.Start)),
            ("unregistered-phi", f => f.F.Start.Phis.Remove(f.Phi)),
            ("noncanonical-phi-block", f => f.Phi.Block = f.F.Header),
            ("physical-copy-in-other-block", f => f.Physical.Block = f.F.Start),
            ("cross-EH", f => f.F.Start.Scope = 0),
            ("foreign-EH-scope", f => f.F.Slow.Scope = 0),
            ("extra-latch-store", f => f.F.Insert(f.Latch.Terminator!, Op.Store, VT.None, f.F.Function.Params[1], f.Zero)),
            ("extra-step-input", f => f.Step.In = [f.Phi, f.One, f.Zero]),
            ("wrong-native-position", f => f.Physical.Addr -= 4),
            ("no-return-call", f => ((CallInfo)f.F.Dispatch.Aux!).NoReturn = true),
            ("wrong-physical-slot", f => ((CallInfo)f.F.Dispatch.Aux!).Slots[2] = new(ArgSlotKind.IntReg, 2)),
            ("wrong-architecture", f => f.Image.WrongArchitecture()),
            ("wrong-register-model", f => f.F.Function.Regs = RegisterModel.Win64),
            ("seed-window-over-budget", f => f.Preheader.Start -= 256),
            ("graph-over-budget", f =>
            {
                for (int i = 0; i < 4097; i++) f.F.Start.Nodes.Add(f.F.Function.NewNode(Op.Const, VT.I64, f.F.Start));
            }),
            ("header-does-not-dominate-call", BypassHeader)
        })
        {
            var f = new LoopFixture(); change(f);
            Check(f.Proof() == null, name + ": no induction witness"); negative++;
        }
        foreach (var (name, change) in new (string, Action<LoopFixture>)[]
        {
            ("changed-post-seed-native-word", f => f.Image.Put(f.SeedPc + 4, 0x90000014)),
            ("changed-call-native-word", f => f.Image.Put(f.F.Dispatch.Addr, 0x94000000)),
            ("changed-physical-address", f => f.Physical.Addr -= 4),
            ("changed-step-address", f => f.Step.Addr += 4),
            ("changed-copy-block", f => f.Physical.Block = f.F.Start),
            ("changed-input-arm", f => f.Phi.In[0] = f.One),
            ("changed-caller-address", f => f.F.Caller.Address += 4),
            ("changed-native-architecture", f => f.Image.WrongArchitecture()),
            ("changed-native-slot", f => ((CallInfo)f.F.Dispatch.Aux!).Slots[2] = new(ArgSlotKind.IntReg, 2)),
            ("changed-block-sequence", f => f.F.Function.Blocks.Reverse()),
            ("changed-call-membership", f => f.F.Slow.Nodes.Add(f.F.Dispatch))
        })
        {
            var f = new LoopFixture(); object proof = f.Proof() ?? throw new Exception(name + ": baseline missing");
            change(f); Check(!LoopFixture.Current(proof), name + ": stale witness refused"); negative++;
        }
        foreach (var (name, change) in new (string, Action<LoopFixture>)[]
        {
            ("address-taken-phi-variable", f => f.Variable.AddressTaken = true),
            ("mutated-phi-variable-type", f => f.Variable.Type = f.F.Long),
            ("mutated-local-expression-type", f => f.Meaning.Type = f.F.Long),
            ("erased-annotation-after-known-type-rebuild", f => f.Meaning.Type = null),
            ("mutated-local-variable-identity", f => ((HLocal)f.Meaning).Variable = new HVar { Type = f.Variable.Type }),
            ("mutated-caller-owner-map", f => f.F.Model.MethodsByAddress[f.F.Caller.Address] = [f.F.Stage])
        })
        {
            var f = new LoopFixture(); f.Build(); builders++;
            Check(f.ArgumentAccepted(), name + ": baseline argument proof available");
            change(f); Check(!f.ArgumentAccepted(), name + ": mutable HIR/metadata annotation refused"); negative++;
        }
        {
            var f = new LoopFixture(); f.Build(); builders++;
            Check(!f.ArgumentAccepted(new PrimitiveSig(Il2CppTypeEnum.I4, null)), "equal-looking but noncanonical expected Int32 refused");
            negative++;
        }
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "int32-induction-interface-argument", pass = true, checks, positive, negative, builders,
            scope = "exact native zero/Add1 W-register loop plus current MIR/CFG/canonical Int32 variable identities",
            actual_game_hits_claimed = 0, whole_method_acceptance_claimed = 0
        }));
        Console.WriteLine($"INT32_INDUCTION_PHI_SMOKE_PASS checks={checks} positive={positive} negative={negative} builders={builders}");
    }

    private static void Accepted(LoopFixture f, string name)
    {
        string before = f.Snapshot(); HMethod body = f.Build(); builders++;
        Check(f.Settled, name + ": existing type refinement settles");
        Check(f.FirstCounterRefinement && f.BuildRounds >= 2 &&
            !Expressions(f.FirstBody).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.F.Invoke)),
            name + ": first pass only requests proven Int32; typed call waits for knownPhiTypes rebuild");
        Check(before == f.Snapshot(), name + ": original MIR, addresses and native bytes unchanged");
        HCall[] calls = Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.F.Invoke)).ToArray();
        Check(calls.Length == 1 && calls[0].Virtual && ReferenceEquals(calls[0].Arguments[0].Type,
            f.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4)), name + ": one typed Int32 interface invocation");
        Check(!Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"), name + ": invocation bound");
        Check(Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.F.Stage)) == 1,
            name + ": original producer call stays in loop");
        Check(Expressions(body).OfType<HBinary>().Any(x => x.Op == HBinaryOp.Add &&
            ReferenceEquals(x.Type, f.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4))), name + ": unchecked Int32 loop increment retained");
        Check(f.Phi.In.Contains(f.Zero) && f.Phi.In.Contains(f.Step) && f.Step.In[0] == f.Phi &&
            f.Step.Type == VT.I32 && f.Zero.Imm == 0 && f.One.Imm == 1, name + ": original loop recurrence retained");
    }
    private static void Rejected(LoopFixture f, string name)
    {
        string before = f.Snapshot(); HMethod body = f.Build(); builders++;
        Check(before == f.Snapshot(), name + ": rejected graph remains intact");
        Check(!Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.F.Invoke)), name + ": no inferred typed invocation");
        Check(Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"), name + ": original call remains explicit");
        Check(Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.F.Stage)), name + ": original producer retained");
    }
    private static void BypassHeader(LoopFixture f)
    {
        var entry = new Block { Id = 100, Start = 0xFF00, End = f.Preheader.Start };
        f.F.Add(entry, Op.Branch, VT.None, f.One);
        LoopFixture.Link(entry, f.Preheader); LoopFixture.Link(entry, f.F.Join);
        f.F.Function.Blocks.Insert(0, entry); f.F.Function.Address = f.F.Caller.Address = entry.Start;
    }
    private static void Check(bool ok, string message)
    { checks++; if (!ok) throw new InvalidOperationException(message); }
    private static IEnumerable<HExpr> Expressions(HMethod body) => body.Blocks.SelectMany(b => b.Statements).SelectMany(Expressions);
    private static IEnumerable<HExpr> Expressions(HStmt statement) => statement switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } e } => Walk(e), HBranch b => Walk(b.Condition),
        HThrow { Exception: { } e } => Walk(e), HSwitch s => Walk(s.Value), _ => []
    };
    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HOpaque o => o.Operands, HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right],
            HConv c => [c.Operand], HUnary u => [u.Operand], HField { Object: { } o } => [o],
            HCall c => c.This is { } receiver ? new[] { receiver }.Concat(c.Arguments) : c.Arguments,
            HAddressOf a => [a.Target], HDeref d => [d.Pointer], HTypeExpr { Operand: { } o } => [o],
            HSelect s => [s.Condition, s.WhenTrue, s.WhenFalse], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}
