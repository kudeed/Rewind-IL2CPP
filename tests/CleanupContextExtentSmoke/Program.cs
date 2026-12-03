using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;
using Rewind.Binary;

internal static class Program
{
    private static int _checks, _positive, _negative, _runtime;
    private static void Check(bool value, string why)
    { _checks++; if (!value) throw new InvalidOperationException(why); }
    private static void Reject(string name, Action<Fixture> mutation, bool after = false)
    {
        var f = new Fixture(); object? proof = f.Capture();
        Check(proof != null && Fixture.Extent(proof, f.Cleanup, 0) == 32, name + ": valid baseline before mutation");
        mutation(f);
        Check(after ? Fixture.Extent(proof, f.Cleanup, 0) < 0 : f.Capture() == null,
            name + (after ? ": stale witness refused" : ": initial capture refused")); _negative++;
    }
    internal static void Main()
    {
        var plain = new Fixture(); object? proof = plain.Capture();
        Check(proof != null, "complete 152B native contract and two-EH caller capture");
        Check(Fixture.Extent(proof, plain.Cleanup, 0) == 32, "root is exactly32 bytes");
        Check(Fixture.Extent(proof, plain.Cleanup, 1) == -1 && Fixture.Extent(proof, plain.Cleanup, 2) == -1,
            "no permission to discard other GP/FP captures");
        Check(plain.Split(null, -144) == 0, "unknown cleanup extent retains the original conflict");
        var pointerValues = plain.PointerStores.Select(n => n.In[1]).ToArray();
        var callObjects = plain.Calls.ToArray(); var callInputs = plain.Cleanup.In.ToArray();
        Check(plain.Split(proof, -144) > 0, "known root extent allows two observed16B local lifetimes to separate");
        Check(plain.PointerStores.Select((n, i) => !n.Dead && ReferenceEquals(n.In[1], pointerValues[i])).All(x => x),
            "all original captured-pointee Store values and escape obligations survive");
        Check(plain.Calls.SequenceEqual(callObjects) && callObjects.All(n => !n.Dead) && plain.Cleanup.In.SequenceEqual(callInputs),
            "every call and every root GP/FP input is retained");
        Check(Fixture.Extent(proof, plain.Cleanup, 0) < 0, "graph changes invalidate old witness; next round must recapture"); _positive++;
        foreach (int at in new[] { -108, -104, -120 })
        {
            var f = new Fixture(); object? p = f.Capture();
            Check(p != null && f.Split(p, at) == 0, "captured pointee remains escaped at" + at); _positive++;
        }
        Reject("missing EH", f => f.Function.TryRegions.Clear());
        Reject("dropped EH diagnostic", f => f.Function.Problems.Add("exception handling not reconstructed"));
        Reject("foreign outer scope", f => f.Function.TryRegions[1].Outer = 1);
        Reject("foreign caught source", f => f.Pending.In[1] = f.Self);
        Reject("caught source in another block", f => f.Pending.In[1].Block = f.Body);
        Reject("missing initial zero", f => f.InitialZero.Dead = true);
        Reject("nonzero initial context", f => f.InitialZero.In[1].Imm = 8);
        Reject("one context pointer missing", f => f.PointerStores[2].Dead = true);
        Reject("malformed store arity", f => f.PointerStores[0].In = [f.PointerStores[0].In[0]]);
        Reject("duplicate context pointer", f => f.PointerStores[2].In[0] = f.PointerStores[1].In[0]);
        Reject("state aliases context", f => f.StateAddress.In[1].Imm = -160);
        Reject("captured cells overlap", f => f.ValueAddress.In[1].Imm = -104);
        Reject("state word misaligned", f => f.StateAddress.In[1].Imm = -107);
        Reject("captured pointer outside frame", f => f.ThisAddress.In[1].Imm = 8);
        Reject("indirect root call", f => ((CallInfo)f.Cleanup.Aux!).Indirect = true);
        Reject("wrong physical argument", f => ((CallInfo)f.Cleanup.Aux!).Slots[0] = new ArgSlot(ArgSlotKind.IntReg, 1));
        Reject("duplicate r0", f => ((CallInfo)f.Cleanup.Aux!).Slots[1] = new ArgSlot(ArgSlotKind.IntReg, 0));
        Reject("noreturn caller assumption", f => ((CallInfo)f.Cleanup.Aux!).NoReturn = true);
        Reject("root used as another call input", f => f.Cleanup.In[1] = f.Cleanup.In[0]);
        Reject("root escapes in stored value", f => f.Store(f.Body, -200, f.Cleanup.In[0], 0x10EC));
        Reject("partial overlapping context store", f => f.Store(f.Body, -180, f.Constant(1), 0x10EC));
        Reject("partial captured reference store", f => f.Store(f.Body, -116, f.Constant(1, VT.I32), 0x10EC));
        Reject("another write to captured this", f => f.Store(f.Body, -104, f.Constant(0), 0x10EC));
        Reject("dynamic frame arithmetic", f => f.Put(f.Body, Op.Add, VT.I64, 0, f.Sp, f.Self));
        Reject("reused context later read", f => f.Put(f.CallBlock, Op.Load, VT.I64, 0x1214, f.Cleanup.In[0]));
        Reject("extra entry bypasses initialize", f => Fixture.Edge(f.Function.Blocks[1], f.CallBlock));
        Reject("malformed CFG predecessor", f => f.CallBlock.Preds.Add(f.Function.Entry));
        Reject("mutable caller field identity", f => f.ValueField.Index = f.StateField.Index);
        Reject("caller ref becomes number", f => f.ValueField.Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("stale cached field offset", f => { _ = f.Analysis.Layouts.Of(f.StateType.Sig); f.ValueField.Offset = 48; });
        Reject("foreign child owner", f => f.Children[2].DeclaringType = f.StateType);
        Reject("child loses original address", f => f.Children[0].Address += 4);
        Reject("child gains hidden return buffer", f => f.Children[1].ReturnType = f.StateType.Sig);
        Reject("child signature integer replaces float", f => f.Children[1].Parameters[0].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4));
        Reject("child becomes static", f => f.Children[0].Flags |= MethodDef.Static);
        Reject("ambiguous child metadata", f => f.Model.MethodsByAddress[f.Children[0].Address].Add(f.Children[1]));
        Reject("unknown interior native instruction", f => f.Image.Word(Fixture.Root + 0x40, 0));
        Reject("call branch becomes register call", f => f.Image.Word(Fixture.Root + 0x54, 0xD63F0100));
        Reject("root load widened beyond four words", f => f.Image.Word(Fixture.Root + 0x58, 0xF9401268));
        Reject("native caller copy address disagrees", f => f.Image.Word(0x1200, Fixture.AddSp(0, 40)));
        Reject("native stored pointer disagrees", f => f.Image.Word(0x1084, Fixture.AddSp(10, 112)));
        Reject("native setup partial width", f => f.Image.Word(0x1090, 0x290227FF));
        Reject("native pending store byte width", f => f.Image.Word(0x1308, 0x390083E8));
        Reject("incompatible call scope", f => f.CallBlock.Scope = 2);
        Reject("native root range truncated", f => f.Image.FunctionTable[1] = new FunctionRange(Fixture.Root, Fixture.Root + 0x90, 0));
        Reject("writable native alias", f => f.Image.Sections.Add(new ImageSection("alias", Fixture.Root, 152,
            SectionFlags.Read | SectionFlags.Write | SectionFlags.Execute)));
        Reject("postcapture register model", f => f.Function.Regs = RegisterModel.Win64, true);
        Reject("postcapture detached NextId", f => _ = f.Function.NewNode(Op.Const, VT.I64, null), true);
        Reject("postcapture function shape", f => f.CallBlock.Succs.Add(f.Body), true);
        Reject("postcapture native tail after RET", f => f.Image.Word(Fixture.Root + 0x94, 0xD65F03C0), true);
        Reject("postcapture caller instruction", f => f.Image.Word(0x1044, 0xD503201F), true);
        Reject("postcapture caller field offset", f => f.ValueField.Offset = 48, true);
        Reject("postcapture caller field index", f => f.ValueField.Index = 0, true);
        Reject("postcapture caller enum", f => f.StateType.IsEnum = true, true);
        Reject("postcapture caller byref-like", f => f.StateType.IsByRefLike = true, true);
        Reject("postcapture selected method", f => f.Lifted.Method = f.Children[0], true);
        Reject("postcapture class arguments", f => f.Lifted.ClassArguments = [f.ValueType.Sig], true);
        Reject("postcapture native child ABI", f => f.Children[0].Parameters[0].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8), true);
        Reject("postcapture captured pointer", f => f.ValueAddress.In[1].Imm -= 8, true);
        foreach (int state in new[] { -1, 0, 7 })
            foreach (bool match in new[] { false, true })
                foreach (string? at in new string?[] { null, "body", "order", "progress", "close" })
                    foreach (int progress in new[] { int.MinValue, -16777217, 16777217, int.MaxValue })
                    {
                        var scenario = new Runtime.Scenario(state, match, at, progress);
                        var before = new Fixture(); var after = new Fixture(); object? p = after.Capture();
                        Check(p != null && after.Split(p, -144) > 0, "whole MIR case must use the actual new extent and production split");
                        var va = new Runtime.View(); var vb = new Runtime.View(); var ra = new Runtime.Request(); var rb = new Runtime.Request();
                        object token = new(); Exception fault = new InvalidOperationException("original effect failure");
                        Runtime.Result a = Runtime.Run(before, scenario, va, ra, token, fault);
                        Runtime.Result b = Runtime.Run(after, scenario, vb, rb, token, fault);
                        Check(ReferenceEquals(a.First, va) && ReferenceEquals(b.First, vb) && ReferenceEquals(a.Second, ra) && ReferenceEquals(b.Second, rb),
                            "both original reference lifetimes preserve identity");
                        Check(a.FirstBits == b.FirstBits && a.SecondBits == b.SecondBits && a.FirstBits == 0xAABBCCDDEEFF0011UL &&
                            a.SecondBits == 0xFFEEDDCCBBAA0099UL, "complete high words remain observed");
                        Check(a.Events.SequenceEqual(b.Events) && a.Captures.SequenceEqual(b.Captures) && a.Order == b.Order && a.A == b.A &&
                            a.B == b.B && BitConverter.SingleToInt32Bits(a.Progress) == BitConverter.SingleToInt32Bits(b.Progress),
                            "original effects, ordering, GP/FP inputs and float conversion remain");
                        Check(ReferenceEquals(a.Caught, b.Caught) && Equals(a.ReturnLow, b.ReturnLow) && ReferenceEquals(a.ReturnHigh, b.ReturnHigh),
                            "original exception identity and both used integer return lanes remain"); _runtime += 2;
                    }
        Console.WriteLine($"PASS positive={_positive} negative={_negative} whole_mir_clr={_runtime} checks={_checks}");
    }
}
