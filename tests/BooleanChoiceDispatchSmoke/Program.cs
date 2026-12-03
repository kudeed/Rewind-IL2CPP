using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private static int checks, positive, negative, builders, runtime;
    private static void Main(string[] args)
    {
        if (args.Contains("--epoch-chain-only"))
        {
            var result = ChoiceChainCases.Run();
            Console.WriteLine($"BooleanChoiceDispatchSmoke EPOCH PASS positive={result.Positive} negative={result.Negative} builds={result.Builders} whole_runtime={result.Runtime} checks={checks}");
            return;
        }
        foreach (var (name, reverse, movz, register) in new[] {
            ("w19-zero-orr", false, false, 19), ("reversed-phi-arms", true, false, 19),
            ("w28-callee-saved", false, false, 28), ("movz-zero", false, true, 19) })
        {
            var f = new ChoiceFixture(reverse, movz, register);
            string original = f.Snapshot();
            Check(f.Proven(), name + ": original native two-choice graph proof");
            HMethod body = f.Build(); builders += f.BuildRounds;
            Check(original == f.Snapshot(), name + ": refinement and invocation leave original MIR/native intact");
            Check(f.FirstRefinement && !Expressions(f.FirstBody).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.F.Invoke)),
                name + ": first pass requests canonical Int32 rebuild without mutating a live phi annotation");
            Check(f.Settled && f.BuildRounds >= 2 && Expressions(body).OfType<HCall>().Count(c =>
                ReferenceEquals(c.Method, f.F.Invoke)) == 1, name + ": one real typed Boolean invocation");
            Check(ReferenceEquals(f.Variable.Type, f.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4)) &&
                ReferenceEquals(f.Meaning.Type, f.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4)) &&
                f.Accepted(), name + ": original phi stays exactly Int32");
            Check(Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.F.Stage)) == 1 &&
                Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.After)) == 1,
                name + ": before and after user effects retained");
            HMethod complete = f.Complete(); builders += f.BuildRounds + 1;
            Check(f.F.Start.Phis.Contains(f.Phi) || f.F.Function.Blocks.Any(b => b.Phis.Contains(f.Phi)),
                name + ": original choice is not replaced by a fabricated constant");
            runtime += ChoiceRuntime.Verify(f, complete);
            positive++;
        }
        foreach (var (name, mutate) in new (string, Action<ChoiceFixture>)[] {
            ("noncanonical-true", f => f.One.Imm = 2),
            ("negative-choice", f => f.Zero.Imm = -1),
            ("same-arms", f => f.One.Imm = 0),
            ("wide-choice", f => f.One.Type = VT.I64),
            ("floating-choice", f => f.One.Type = VT.F32),
            ("computed-choice", f => { f.One.Op = Op.Add; f.One.In = [f.Zero, f.Zero]; }),
            ("annotated-choice", f => f.One.Aux = "native-annotation"),
            ("dead-choice", f => f.One.Dead = true),
            ("not-a-phi", f => f.Phi.Op = Op.Select),
            ("long-phi", f => f.Phi.Type = VT.I64),
            ("phi-annotation", f => f.Phi.Aux = "unsupported"),
            ("extra-phi-arm", f => f.Phi.In = [f.Zero, f.One, f.One]),
            ("missing-phi-membership", f => f.F.Start.Phis.Remove(f.Phi)),
            ("wrong-phi-owner", f => f.Phi.Block = f.F.Join),
            ("duplicate-predecessor", f => f.F.Start.Preds[1] = f.F.Start.Preds[0]),
            ("asymmetric-cfg", f => f.ZeroArm.Succs.Clear()),
            ("extra-entry", f => ChoiceFixture.Link(f.Entry, f.F.Join)),
            ("cross-scope", f => f.ZeroArm.Scope = 1),
            ("invalid-scope-chain", f => { f.F.Start.Scope = 1000; f.F.Join.Scope = 1000; }),
            ("seed-side-effect", f => f.F.Insert(f.ZeroArm.Terminator!, Op.Call, VT.None).Aux = new CallInfo()),
            ("wrong-native-zero", f => f.Image.Put(f.ZeroArm.Start, 0x52800053)),
            ("wrong-native-one", f => f.Image.Put(f.OneArm.Start, 0x52800053)),
            ("native-x64-zero", f => f.Image.Put(f.ZeroArm.Start, 0xAA1F03F3)),
            ("native-x64-copy", f => f.Image.Put(f.Physical.Addr, 0xAA1303E1)),
            ("native-orn-copy", f => f.Image.Put(f.Physical.Addr, 0x2A3303E1)),
            ("native-wrong-argument-register", f => f.Image.Put(f.Physical.Addr, 0x2A1303E2)),
            ("wrong-seed-target", f => f.Image.Put(f.ZeroArm.Start + 4, ChoiceImage.Branch(f.ZeroArm.Start + 4, f.F.Join.Start))),
            ("corridor-branch-target-changed", f => f.Image.Put(f.F.Start.End - 4, ChoiceImage.Conditional(f.F.Start.End - 4, f.ZeroArm.Start))),
            ("branch-to-unrecorded-mid-copy", f => f.Image.Put(f.F.Start.End - 4, ChoiceImage.Branch(f.F.Start.End - 4, f.Physical.Addr))),
            ("branch-bypasses-physical-copy", f => f.Image.Put(f.F.Join.Start, ChoiceImage.Branch(f.F.Join.Start, f.F.Dispatch.Addr))),
            ("outside-middle-entry", f => f.Image.Put(f.Entry.Start, ChoiceImage.Branch(f.Entry.Start, f.F.Start.Start + 4))),
            ("outside-seed-middle-entry", f => f.Image.Put(f.Entry.Start, ChoiceImage.Branch(f.Entry.Start, f.ZeroArm.Start + 4))),
            ("unrecorded-entry-to-merge", f => f.Image.Put(f.Entry.Start, ChoiceImage.Branch(f.Entry.Start, f.F.Start.Start))),
            ("wrong-native-fallthrough", f => f.F.Header.End -= 4),
            ("counter-overwrite-in-corridor", f => f.Image.Put(f.F.Start.Start, 0x52800053)),
            ("counter-partial-update", f => f.Image.Put(f.F.Start.Start, 0x72800053)),
            ("counter-writeback", f => f.Image.Put(f.F.Start.Start, 0xF8408668)),
            ("unsupported-native-corridor", f => f.Image.Put(f.F.Start.Start, 0)),
            ("intervening-indirect-call", f => f.Image.Put(f.F.Start.Start, 0xD63F0100)),
            ("native-direct-invocation", f => f.Image.Put(f.F.Dispatch.Addr, 0x94000000)),
            ("wrong-architecture", f => f.Image.WrongArchitecture()),
            ("signed-copy", f => f.Physical.Op = Op.SExt),
            ("wrong-copy-width", f => f.Physical.Type = VT.I32),
            ("copy-annotation", f => f.Physical.Aux = "extra"),
            ("duplicate-physical-use-slot", f => f.F.Dispatch.In[5] = f.Physical),
            ("not-argument-slot", f => ((CallInfo)f.F.Dispatch.Aux!).Slots[2] = new(ArgSlotKind.FloatReg, 0)),
            ("wrong-caller", f => f.F.Caller.Address += 4),
            ("detached-call", f => f.F.Join.Nodes.Remove(f.F.Dispatch)),
            ("copy-after-call", f => { f.F.Join.Nodes.Remove(f.Physical); f.F.Join.Nodes.Add(f.Physical); }),
            ("overlapping-native-entry", f => f.F.Function.Blocks.Add(new Block { Start = f.F.Start.Start + 4, End = f.F.Start.End }))
        })
        {
            var f = new ChoiceFixture();
            Check(f.Proven(), name + ": valid precondition before mutation");
            mutate(f); Check(!f.Proven(), name + ": refuses exact shape/native/CFG mismatch");
            negative++;
        }
        foreach (var (name, mutate) in new (string, Action<ChoiceFixture>)[] {
            ("wrong-native-copy", f => f.Image.Put(f.Physical.Addr, 0xAA1303E1)),
            ("native-overwrite", f => f.Image.Put(f.F.Start.Start, 0x52800053)),
            ("native-one-not-one", f => f.Image.Put(f.OneArm.Start, 0x52800053)),
            ("ambiguous-caller", f => f.F.Model.MethodsByAddress[f.F.Caller.Address] = [f.F.Caller, f.F.Stage])
        })
        {
            var f = new ChoiceFixture(); mutate(f); string before = f.Snapshot();
            HMethod body = f.Build(); builders += f.BuildRounds;
            Check(before == f.Snapshot() && !Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.F.Invoke)),
                name + ": actual builder retains unresolved invocation without graph mutation");
            Check(Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect") &&
                Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.F.Stage)) &&
                Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.After)),
                name + ": refusal keeps original call and both effects");
            negative++;
        }
        foreach (var (name, mutate) in new (string, Action<ChoiceFixture>)[] {
            ("address-taken-phi", f => f.Variable.AddressTaken = true),
            ("stale-variable-type", f => f.Variable.Type = f.F.Long),
            ("stale-expression-annotation", f => f.Meaning.Type = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)),
            ("stale-native-after-build", f => f.Image.Put(f.OneArm.Start, 0x52800053))
        })
        {
            var f = new ChoiceFixture(); f.Build(); builders += f.BuildRounds;
            Check(f.Accepted(), name + ": actual successful binder before mutation");
            mutate(f); Check(!f.Accepted(), name + ": current evidence rechecked, no cached acceptance"); negative++;
        }
        {
            var f = new ChoiceFixture(); f.Build(); builders += f.BuildRounds;
            foreach (TypeSig type in new TypeSig[] { f.F.Long, f.F.Model.Sigs.Primitive(Il2CppTypeEnum.U1),
                f.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4), f.F.Model.Sigs.Primitive(Il2CppTypeEnum.R4),
                new PrimitiveSig(Il2CppTypeEnum.Boolean, null) })
            { Check(!f.Accepted(type), "only the original canonical Boolean parameter"); negative++; }
        }
        foreach (var (name, helper, accepted) in new (string, HelperInfo?, bool)[] {
            ("known-interface-helper", new(HelperKind.InterfaceInvokeDataEntry, 3, false, true, "fixture complete API"), true),
            ("known-class-initializer", new(HelperKind.ClassInit, 1, false, false, "fixture known ABI"), true),
            ("known-mark-only-clobbers", new(HelperKind.WriteBarrier, 1, false, false, "fixture complete writes")
                { ManagedStoreBarrierOnly = true, Arm64Clobbers = new A64CallClobbers(3, 0, false) }, true),
            ("unknown-native-bl", null, false),
            ("wrong-interface-arity", new(HelperKind.InterfaceInvokeDataEntry, 4, false, true, "wrong"), false),
            ("wrong-interface-return", new(HelperKind.InterfaceInvokeDataEntry, 3, false, false, "wrong"), false),
            ("interface-clobbers-choice", new(HelperKind.InterfaceInvokeDataEntry, 3, false, true, "wrong")
                { Arm64Clobbers = new A64CallClobbers(1u << 19, 0, false) }, false),
            ("wrong-class-fp-args", new(HelperKind.ClassInit, 1, false, false, "wrong") { FloatArgs = 1 }, false),
            ("nonreturning-helper", new(HelperKind.ClassInit, 1, true, false, "wrong"), false),
            ("missing-barrier-clobbers", new(HelperKind.WriteBarrier, 1, false, false, "wrong") { ManagedStoreBarrierOnly = true }, false),
            ("barrier-clobbers-choice", new(HelperKind.WriteBarrier, 1, false, false, "wrong")
                { ManagedStoreBarrierOnly = true, Arm64Clobbers = new A64CallClobbers(1u << 19, 0, false) }, false)
        })
        {
            var f = new ChoiceFixture(); const ulong target = 0x8000;
            Check(f.Proven(), name + ": valid native corridor before BL");
            if (helper != null) f.F.Analysis.Helpers.Add(target, helper);
            f.Image.Put(f.F.Start.Start, ChoiceImage.Branch(f.F.Start.Start, target) | 0x80000000u);
            Check(f.Proven() == accepted, name + ": exact registered ABI or complete writes required");
            if (!accepted) negative++;
        }
        foreach (var (name, mutate) in new (string, Action<ChoiceFixture>)[] {
            ("independent-physical-snapshot", f => f.PhysicalMeaning(new HLocal(new HVar { Type = f.F.Long }) { Type = f.F.Long })),
            ("unrelated-physical-constant", f => f.PhysicalMeaning(new HConst(0L, f.F.Long))),
            ("forged-bool-physical-annotation", f => f.PhysicalMeaning(new HConst(false, f.F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)))),
            ("wrong-cached-conversion", f => f.PhysicalMeaning(new HConv(HConvKind.I8, f.Meaning) { Type = f.F.Long })),
            ("wrong-cached-source", f => f.PhysicalMeaning(new HConv(HConvKind.U8,
                new HLocal(new HVar { Type = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4) }))
                { Type = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.U8) })),
            ("independently-materialized-physical", f => f.MaterializePhysical())
        })
        {
            var f = new ChoiceFixture(); f.Build(); builders += f.BuildRounds;
            Check(f.Accepted(), name + ": actual source accepted before cache mutation");
            mutate(f); Check(!f.Accepted(), name + ": physical snapshot cannot replace the original phi"); negative++;
        }
        {
            var f = new ChoiceFixture(); f.Build(); builders += f.BuildRounds;
            f.PhysicalMeaning(new HConv(HConvKind.U8, f.Meaning) { Type = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.U8) });
            Check(f.Accepted(), "already cached U8 of the exact same canonical phi remains valid");
        }
        {
            var f = new ChoiceFixture();
            var outside = new Block { Id = 99, Start = f.ZeroArm.End, End = f.OneArm.Start };
            f.F.Function.Blocks.Add(outside);
            f.F.Add(outside, Op.TailCall, VT.None).Aux = new CallInfo { Target = 0xF000 };
            f.Image.Put(outside.Start, ChoiceImage.Branch(outside.Start, 0xF000));
            Check(f.Proven(), "outside unconditional tail transfer has no fallthrough entry");
            f.Image.Put(outside.Start, 0xD503201F);
            Check(!f.Proven(), "outside B changed to NOP cannot add an unrecorded fallthrough into seed");
            negative++;
        }
        var chain = ChoiceChainCases.Run();
        positive += chain.Positive; negative += chain.Negative; builders += chain.Builders; runtime += chain.Runtime;
        Console.WriteLine($"BooleanChoiceDispatchSmoke PASS positive={positive} negative={negative} builds={builders} whole_runtime={runtime} checks={checks}");
    }
    internal static void Check(bool condition, string message)
    { checks++; if (!condition) throw new InvalidOperationException(message); }
    internal static IEnumerable<HExpr> Expressions(HMethod body) => body.Blocks.SelectMany(b => b.Statements).SelectMany(Expressions);
    private static IEnumerable<HExpr> Expressions(HStmt statement) => statement switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } e } => Walk(e), HBranch b => Walk(b.Condition),
        HThrow { Exception: { } e } => Walk(e), HSwitch s => Walk(s.Value), _ => []
    };
    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch {
            HOpaque o => o.Operands, HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right],
            HConv c => [c.Operand], HUnary u => [u.Operand], HField { Object: { } o } => [o],
            HCall c => c.This is { } receiver ? new[] { receiver }.Concat(c.Arguments) : c.Arguments,
            HAddressOf a => [a.Target], HDeref d => [d.Pointer], HTypeExpr { Operand: { } o } => [o],
            HSelect s => [s.Condition, s.WhenTrue, s.WhenFalse], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}
