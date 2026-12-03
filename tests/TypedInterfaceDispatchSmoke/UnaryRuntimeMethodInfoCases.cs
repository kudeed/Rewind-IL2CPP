using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal static class UnaryRuntimeMethodInfoCases
{
    private const uint UnclassifiedVector = 0xFFFFFFFF, UnknownInstruction = 0x1AC04000, InvalidInstruction = 0x02000000;

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        Program.Check(A64Decoder.Decode(UnclassifiedVector, 0x2200).Op == A64Op.Vector &&
            A64Decoder.Decode(UnknownInstruction, 0x2200).Op == A64Op.Unknown &&
            A64Decoder.Decode(InvalidInstruction, 0x2200).IsInvalid,
            "rejection fixtures distinguish generic vector, unknown scalar and invalid decode categories");
        foreach (var (pair, alias, cpp) in new[] { (false,false,false), (false,true,true), (true,false,true), (true,true,true) })
        {
            var c = new Case(pair, alias, cpp); Fixture f = c.F;
            Program.Check(c.Native.Image.Exports.TryGetValue(UnaryRuntimeElfFixture.ApiName, out ulong exported) &&
                exported == UnaryRuntimeElfFixture.Public &&
                c.Native.Image.FunctionTable.Count(r => r.Start == UnaryRuntimeElfFixture.Implementation &&
                    r.End == UnaryRuntimeElfFixture.Implementation + 16) == 1 &&
                (!cpp || c.Native.Image.SlotSymbols.TryGetValue(UnaryRuntimeElfFixture.Personality, out string? personality) &&
                    personality == "__gxx_personality_v0"), "real ELF parser supplies the unique API, complete body and personality binding");
            var (builder, before) = c.Build();
            Program.Check(before.Problems.Count != 0 && builder.TypedInterfaceSearchCollapses.Count == 0 &&
                Program.Expressions(before).OfType<HOpaque>().Any(o => o.Text == "unknown_call_return_x1"),
                "original metadata input retains producer secondary-lane diagnostics");
            Program.Check(!Arm64ReceiverProof.IsKilledArgumentThroughCalls(f.Analysis.Context,
                UnaryRuntimeElfFixture.Consumer, UnaryRuntimeElfFixture.Consumer + 64, f.Analysis.RangeOf, 1,
                at => at == UnaryRuntimeElfFixture.Throw), "ordinary private-callee policy still refuses the runtime-preserved input");
            Node[] inputs = c.Consumer.In.ToArray(); Node[]? observed = c.Observer?.In.ToArray();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && UnusedMethodInfoInput.Trim(f.Function, proofs) == 1,
                "raw public API plus exact alias and actual post-call overwrite removes only one metadata input");
            Program.Check(c.Consumer.In.SequenceEqual(inputs[..^1]) && !c.Consumer.Dead && !f.Dispatch.Dead &&
                !f.Argument.In[0].Dead && (observed == null || c.Observer!.In.SequenceEqual(observed) &&
                    c.Low is { Dead: false } && c.High is { Dead: false }),
                "all original calls and both genuine returned value lanes remain live and unchanged");
            Program.Check(UnusedMethodInfoInput.Trim(f.Function, proofs) == 0, "runtime API metadata witness is consumed only once");
            DeadCode.Run(f.Function); var (typed, _) = c.Build();
            Program.Check(f.Second.Dead && typed.TypedInterfaceSearchCollapses.Count == 1 &&
                TypedInterfaceSearchCollapse.Fold(f.Function, typed.TypedInterfaceSearchCollapses,
                    f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 1, "ordinary DCE and unchanged complete interface proof retire only the unused lookup");
            DeadCode.Run(f.Function); var (_, after) = c.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(), "whole method rebuilds without diagnostic suppression");
            HCall[] calls = Program.Expressions(after).OfType<HCall>().ToArray();
            Program.Check(calls.Count(call => ReferenceEquals(call.Method, f.Stage)) == 1 &&
                calls.Count(call => ReferenceEquals(call.Method, f.Invoke)) == 1 &&
                calls.Count(call => ReferenceEquals(call.Method, c.ConsumerMethod)) == 1 &&
                (!pair || calls.Count(call => ReferenceEquals(call.Method, c.ObserverMethod)) == 1),
                "original effectful producer, interface call, consumer and pair observer survive once each");
            runtime += UnaryRuntimeMethodInfoRuntime.Verify(c, after); positive++;
        }
        foreach (var (name, change) in Mutations())
        {
            var c = new Case(); var (builder, _) = c.Build();
            Program.Check(builder.PlanUnusedMethodInfoInputs().Count == 1, name + ": raw and cached state are initially valid");
            change(c); string original = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, builder.PlanUnusedMethodInfoInputs()) == 0 &&
                c.F.IrSnapshot() == original, name + ": a prewarmed cache cannot hide changed original evidence"); negative++;
        }
        foreach (var (name, change) in Mutations().Append(("implementation body changes after its first RET", (Action<Case>)(c =>
            c.Native.Word(UnaryRuntimeElfFixture.Implementation + 8, 0x52800021)))))
        {
            var c = new Case(); var (builder, _) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": complete raw contract was captured");
            change(c); string original = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && c.F.IrSnapshot() == original,
                name + ": changed API evidence invalidates the proof before touching inputs or real returns"); negative++;
        }
        Console.WriteLine($"UNARY_RUNTIME_METHODINFO_SMOKE positive={positive} negative={negative} whole_runtime={runtime} checks={Program.Checks - first}");
    }

    private static IEnumerable<(string, Action<Case>)> Mutations()
    {
        yield return ("raw exported symbol kind", c => c.Native.Byte(UnaryRuntimeElfFixture.Symbols + 28, 0x11));
        yield return ("raw exported symbol visibility", c => c.Native.Byte(UnaryRuntimeElfFixture.Symbols + 29, 2));
        yield return ("undefined exported symbol", c => c.Native.Byte(UnaryRuntimeElfFixture.Symbols + 30, 0));
        yield return ("raw exported symbol value", c => c.Native.Quad(UnaryRuntimeElfFixture.Symbols + 32, UnaryRuntimeElfFixture.Alias));
        yield return ("raw exported symbol extent", c => c.Native.Quad(UnaryRuntimeElfFixture.Symbols + 40, 8));
        yield return ("raw API name", c => c.Native.Byte(UnaryRuntimeElfFixture.Strings + 1, (byte)'X'));
        yield return ("raw duplicate public definition", c =>
        {
            c.Native.Word(UnaryRuntimeElfFixture.Symbols + 72, 1); c.Native.Byte(UnaryRuntimeElfFixture.Symbols + 76, 0x12);
            c.Native.Byte(UnaryRuntimeElfFixture.Symbols + 78, 1); c.Native.Quad(UnaryRuntimeElfFixture.Symbols + 80, UnaryRuntimeElfFixture.Public);
            c.Native.Quad(UnaryRuntimeElfFixture.Symbols + 88, 4);
        });
        yield return ("cached API binding changed", c => c.Native.Image.Exports[UnaryRuntimeElfFixture.ApiName] = UnaryRuntimeElfFixture.Alias);
        yield return ("missing public API cannot be replaced by helper kind", c =>
        {
            c.Native.Image.Exports.Remove(UnaryRuntimeElfFixture.ApiName);
            c.F.Analysis.Helpers.Add(UnaryRuntimeElfFixture.Alias,
                new HelperInfo(HelperKind.RuntimeClassConstructor, 1, false, false, "not an export identity"));
        });
        yield return ("raw dynamic symbol pointer", c => c.Native.Quad(UnaryRuntimeElfFixture.Dynamic + 8, UnaryRuntimeElfFixture.Symbols + 24));
        yield return ("raw dynamic string pointer", c => c.Native.Quad(UnaryRuntimeElfFixture.Dynamic + 24, UnaryRuntimeElfFixture.Strings + 1));
        yield return ("raw dynamic symbol width", c => c.Native.Quad(UnaryRuntimeElfFixture.Dynamic + 56, 16));
        yield return ("raw dynamic string extent", c => c.Native.Quad(UnaryRuntimeElfFixture.Dynamic + 40, 4));
        yield return ("duplicate dynamic symbol tag", c => c.Native.Quad(UnaryRuntimeElfFixture.Dynamic + 64, 6));
        yield return ("public entry is no longer a B-only alias", c => c.Native.Word(UnaryRuntimeElfFixture.Public, 0xD65F03C0));
        yield return ("private alias changed implementation", c => c.Native.Word(UnaryRuntimeElfFixture.Alias,
            UnaryRuntimeElfFixture.B(UnaryRuntimeElfFixture.Alias, UnaryRuntimeElfFixture.Implementation + 4)));
        yield return ("direct implementation is outside B-only alias contract", c => c.Native.Word(UnaryRuntimeElfFixture.Consumer + 16,
            UnaryRuntimeElfFixture.Bl(UnaryRuntimeElfFixture.Consumer + 16, UnaryRuntimeElfFixture.Implementation)));
        yield return ("unclassified vector word in complete API body", c => c.Native.Word(UnaryRuntimeElfFixture.Implementation, UnclassifiedVector));
        yield return ("unknown scalar word in complete API body", c => c.Native.Word(UnaryRuntimeElfFixture.Implementation, UnknownInstruction));
        yield return ("invalid word in complete API body", c => c.Native.Word(UnaryRuntimeElfFixture.Implementation, InvalidInstruction));
        yield return ("writable API code alias", c => c.Native.Image.Sections.Add(new ImageSection("writable-code",
            UnaryRuntimeElfFixture.Implementation, 8, SectionFlags.Read | SectionFlags.Write)));
        yield return ("writable symbol-table alias", c => c.Native.Image.Sections.Add(new ImageSection("writable-symbol",
            UnaryRuntimeElfFixture.Symbols, 96, SectionFlags.Read | SectionFlags.Write)));
        yield return ("raw implementation FDE extent", c => c.Native.Word(c.Native.Fdes[UnaryRuntimeElfFixture.Implementation] + 12, 4));
        yield return ("raw alias FDE extent", c => c.Native.Word(c.Native.Fdes[UnaryRuntimeElfFixture.Alias] + 12, 8));
        yield return ("raw current FDE map", c => c.Native.Word(UnaryRuntimeElfFixture.Header + 16 + 2 * 8,
            unchecked((uint)(c.Native.Fdes[UnaryRuntimeElfFixture.Alias] - UnaryRuntimeElfFixture.Header))));
        yield return ("cached function extent", c =>
        {
            int index = c.Native.Image.FunctionTable.FindIndex(r => r.Start == UnaryRuntimeElfFixture.Implementation);
            c.Native.Image.FunctionTable[index] = c.Native.Image.FunctionTable[index] with { End = UnaryRuntimeElfFixture.Implementation + 4 };
        });
        yield return ("raw CIE personality encoding", c => c.Native.Byte(c.Native.CppCie + 18, 0x1C));
        yield return ("raw LSDA encoding", c => c.Native.Byte(UnaryRuntimeElfFixture.Lsda, 0));
        yield return ("runtime personality identity", c => c.Native.Image.SlotSymbols[UnaryRuntimeElfFixture.Personality] = "unknown_personality");
        yield return ("actual metadata read after known API", c => c.Native.Word(UnaryRuntimeElfFixture.Consumer + 20, 0xAA0103E8));
        yield return ("actual metadata store after known API", c => c.Native.Word(UnaryRuntimeElfFixture.Consumer + 20, 0xF90003E1));
        yield return ("pair RET after API never overwrites incoming x1", c => c.Native.Word(UnaryRuntimeElfFixture.Consumer + 20, 0xD65F03C0));
        yield return ("ordinary private caller C++ EH policy remains rejected", c =>
        {
            ulong fde = c.Native.Fdes[UnaryRuntimeElfFixture.Consumer];
            c.Native.Word(fde + 4, checked((uint)(fde + 4 - c.Native.CppCie)));
        });
    }

    internal sealed class Case
    {
        internal readonly UnaryRuntimeElfFixture Native;
        internal readonly Fixture F;
        internal readonly bool Pair, Generic;
        internal readonly MethodDef ConsumerMethod;
        internal readonly MethodDef? ObserverMethod;
        internal readonly TypeSig Returned;
        internal readonly Node Consumer, Metadata;
        internal readonly Node? Low, High, Observer;
        internal readonly Block Final;

        internal Case(bool pair = true, bool alias = true, bool cpp = true,
            byte[]? apiLsda = null, uint implementationSize = 16)
        {
            Pair = pair; Generic = pair && alias; Native = new(cpp, alias, pair, apiLsda, implementationSize);
            F = new Fixture(Result.Scalar, image: Native.Image); F.Caller.Parameters[0].Type = F.Interface.Sig;
            F.Host.Methods = [F.Caller, F.Stage];
            F.PairFields[0].Name = "Source"; F.PairFields[0].Type = F.Payload.Sig;
            F.PairFields[1].Name = "Token"; F.PairFields[1].Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
            if (Generic)
            {
                F.Pair.Name = "Carrier`1";
                var parameter = new GenericParam { Index = 701, Position = 0, OwnerType = F.Pair, Name = "T" };
                F.Pair.GenericParameters = [parameter]; F.PairFields[0].Type = F.Model.Sigs.GenericParam(parameter);
                Returned = F.Model.Sigs.GenericInst(F.Pair, [F.Payload.Sig]);
            }
            else Returned = F.Pair.Sig;
            ConsumerMethod = new MethodDef
            {
                Index = F.Model.Methods.Length, Name = pair ? Generic ? "ProduceGeneric" : "ProducePair" : "Consume",
                DeclaringType = F.Payload, Flags = 6 | MethodDef.HideBySig, Slot = MethodDef.InvalidSlot,
                ReturnType = pair ? Returned : F.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Address = UnaryRuntimeElfFixture.Consumer,
            };
            F.Payload.Methods = [ConsumerMethod]; F.Model.Methods = [.. F.Model.Methods, ConsumerMethod];
            F.Model.MethodsByAddress[ConsumerMethod.Address] = [ConsumerMethod];
            F.Analysis.Helpers.Add(UnaryRuntimeElfFixture.Throw,
                new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "fixture exact throw"));
            Node returned = F.Join.Terminator!; F.Join.Nodes.Remove(returned);
            Block take = Block(6), bypass = Block(7), merge = Block(8); Final = Block(9);
            Node test = F.Add(F.Join, Op.CmpNe, VT.I1, F.Function.Params[1], F.Constant(F.Join, 0));
            F.Add(F.Join, Op.Branch, VT.None, test); Link(F.Join, take, bypass);
            F.Add(take, Op.Jump, VT.None); F.Add(bypass, Op.Jump, VT.None); Link(take, merge); Link(bypass, merge);
            var incoming = new Node { Id = F.Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = 3 };
            F.Function.Params[3] = incoming;
            Node firstPhi = F.Function.NewNode(Op.Phi, VT.I64, merge, F.Second, incoming); merge.Phis.Add(firstPhi);
            F.Add(merge, Op.Jump, VT.None); Link(merge, Final);
            Metadata = F.Function.NewNode(Op.Phi, VT.I64, Final, firstPhi); Final.Phis.Add(Metadata);
            Consumer = F.Add(Final, Op.Call, VT.None, F.PayloadNode, Metadata);
            Consumer.Aux = new CallInfo { Target = ConsumerMethod.Address, Slots = [new(ArgSlotKind.IntReg,0),new(ArgSlotKind.IntReg,1)] };
            Native.Word(Consumer.Addr, UnaryRuntimeElfFixture.Bl(Consumer.Addr, ConsumerMethod.Address));
            if (pair)
            {
                ObserverMethod = new MethodDef
                {
                    Index = F.Model.Methods.Length, Name = Generic ? "ObserveGeneric" : "ObservePair", DeclaringType = F.Host,
                    Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = F.Long, Address = UnaryRuntimeElfFixture.Observe,
                    Parameters = [new ParamDef { Position = 0, Name = "value", Type = Returned }],
                };
                F.Host.Methods = [.. F.Host.Methods, ObserverMethod]; F.Model.Methods = [.. F.Model.Methods, ObserverMethod];
                F.Model.MethodsByAddress[ObserverMethod.Address] = [ObserverMethod];
                Low = F.Add(Final, Op.Proj, VT.I64, Consumer); Low.Imm = CallResult.IntReturn; Low.Addr = Consumer.Addr;
                High = F.Add(Final, Op.Proj, VT.I64, Consumer); High.Imm = CallResult.IntReturn2; High.Addr = Consumer.Addr;
                Observer = F.Add(Final, Op.Call, VT.None, Low, High, F.Constant(Final, 0));
                Observer.Aux = new CallInfo { Target = ObserverMethod.Address,
                    Slots = [new(ArgSlotKind.IntReg,0),new(ArgSlotKind.IntReg,1),new(ArgSlotKind.IntReg,2)] };
                Native.Word(Observer.Addr, UnaryRuntimeElfFixture.Bl(Observer.Addr, ObserverMethod.Address));
                Node observed = F.Add(Final, Op.Proj, VT.I64, Observer); observed.Imm = CallResult.IntReturn; observed.Addr = Observer.Addr;
                returned.In = [F.Add(Final, Op.Add, VT.I64, returned.In[0], observed)];
            }
            returned.Block = Final; returned.Addr = Final.End - 4; Final.Nodes.Add(returned); F.Function.End = Final.End;
        }

        internal (HirBuilder Builder, HMethod Body) Build()
        {
            var builder = new HirBuilder(F.Analysis, new LiftedMethod
            { Method = F.Caller, Function = F.Function, Abi = F.Analysis.Abi.For(F.Caller, [], []), Normalization = new NormalizeResult() });
            return (builder, builder.Build());
        }
        private Block Block(int id)
        {
            var block = new Block { Id = id, Start = (ulong)(0x10000 + id * 0x80), End = (ulong)(0x10080 + id * 0x80) };
            F.Function.Blocks.Add(block); return block;
        }
        private static void Link(Block from, params Block[] to)
        { foreach (Block block in to) { from.Succs.Add(block); block.Preds.Add(from); } }
    }
}
