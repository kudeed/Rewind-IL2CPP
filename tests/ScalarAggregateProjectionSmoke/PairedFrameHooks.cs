using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class PairedFrameHooks
{
    internal static int Run(Il2CppModel model, ProgramAnalysis program)
    {
        int checks = 0;
        void Case(string name, bool expectConflict, string ownerKind = "incompatible", string nativeChange = "none", string returnChange = "none")
        {
            TypeSig reference = model.Sigs.Primitive(Il2CppTypeEnum.Object);
            TypeSig i2 = model.Sigs.Primitive(Il2CppTypeEnum.I2);
            TypeSig i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            TypeDef returned = ValueHookSupport.Define(model, "ReturnedPair" + checks, true,
                ("source", returnChange == "numeric-source" ? i8 : reference, 0), ("token", i2, 8));
            if (returnChange == "short-layout") returned.Fields[1].Offset = 20;
            if (returnChange == "open")
                returned.GenericParameters = [new GenericParam { Index = 998, Position = 0, Name = "T", OwnerType = returned }];
            TypeDef owner = ownerKind switch
            {
                "same" => returned,
                "wrapper" => ValueHookSupport.Define(model, "Awaiter" + checks, true, ("task", returned.Sig, 0)),
                "overlap" => ValueHookSupport.Define(model, "UnionOwner" + checks, true,
                    ("a", i8, 0), ("alias", i8, 0), ("tail", i8, 8)),
                _ => ValueHookSupport.Define(model, "PriorStruct" + checks, true, ("a", i8, 0), ("b", i8, 8)),
            };
            if (ownerKind == "open")
            {
                var parameter = new GenericParam { Index = 999, Position = 0, Name = "T", OwnerType = owner };
                owner.GenericParameters = [parameter];
            }
            if (ownerKind == "unknown")
            {
                var unresolvedOwner = ValueHookSupport.Define(model, "Unresolved" + checks, true);
                var parameter = new GenericParam { Index = 1000, Position = 0, Name = "T", OwnerType = unresolvedOwner };
                owner.Fields[0].Type = model.Sigs.GenericParam(parameter);
            }
            using var context = new BuilderHooks.Context(model, program, reference, []);
            HirBuilder builder = context.Builder;
            HMethod method = BuilderHooks.Field<HMethod>(builder, "_h");
            Function function = BuilderHooks.Field<Function>(builder, "_fn");
            var frame = BuilderHooks.Field<Dictionary<int, TypeSig>>(builder, "_frameTypes");
            frame.Add(-128, owner.Sig);
            var originalFrame = frame.ToDictionary(p => p.Key, p => p.Value);
            var sp = new Node { Id = 1, Op = Op.Param, Type = VT.I64, Imm = 31 };
            function.Params[function.Regs.StackPointer] = sp;
            var call = new Node { Id = 2, Op = Op.Call, Addr = 0x7100, Aux = new CallInfo { Target = 0xA000 } };
            var foreign = new Node { Id = 12, Op = Op.Call, Addr = 0x7104, Aux = new CallInfo { Target = 0xA004 } };
            var low = new Node { Id = 3, Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn, Addr = call.Addr, In = [call] };
            var high = new Node { Id = 4, Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn2, Addr = call.Addr,
                In = [nativeChange == "mixed-producer" ? foreign : call] };
            var loOffset = new Node { Id = 5, Op = Op.Const, Type = VT.I64, Imm = -128 };
            var hiOffset = new Node { Id = 6, Op = Op.Const, Type = VT.I64, Imm = nativeChange == "noncontiguous" ? -112 : -120 };
            var loAddress = new Node { Id = 7, Op = Op.Add, Type = VT.I64, Addr = 0x7110, In = [sp, loOffset] };
            var hiAddress = new Node { Id = 8, Op = Op.Add, Type = VT.I64, Addr = 0x7110, In = [sp, hiOffset] };
            var first = new Node { Id = 9, Op = Op.Store, Addr = 0x7110, In = [loAddress, low] };
            var second = new Node { Id = 10, Op = Op.Store, Addr = nativeChange == "different-pc" ? 0x7114UL : 0x7110UL, In = [hiAddress, high] };
            var between = new Node { Id = 11, Op = Op.Load, Type = VT.I64, Addr = 0x7112, In = [loAddress] };
            ValueHookSupport.Install(context, nativeChange == "effect-between"
                ? [call, low, high, loAddress, first, between, hiAddress, second]
                : [call, low, high, loAddress, first, hiAddress, second]);
            if (nativeChange == "different-block") second.Block = new Block { Id = 1 };
            if (nativeChange == "dead-word") second.Dead = true;
            if (nativeChange == "zero-pc") first.Addr = second.Addr = 0;
            if (nativeChange == "wrong-width") high.Type = VT.I32;
            var target = new MethodDef { Name = "GetPair", DeclaringType = returned, Flags = MethodDef.Static | 6,
                ReturnType = returned.Sig, Parameters = [] };
            if (returnChange == "declared-mismatch") target.ReturnType = reference;
            var invocation = new HCall { Method = target, Type = returned.Sig };
            HVar result = method.NewLocal(returned.Sig, "returned");
            var assignment = new HAssign(new HLocal(result) { Type = returned.Sig }, invocation) { Address = call.Addr };
            context.Block.Statements.Add(assignment);
            var projections = new Dictionary<int, Node> { [CallResult.IntReturn] = low, [CallResult.IntReturn2] = high };
            if (nativeChange == "missing-word") projections.Remove(CallResult.IntReturn2);
            var nodesBefore = function.Blocks[0].Nodes.Select(n => (n, n.Op, n.Type, n.Addr, Inputs: n.In.ToArray())).ToArray();
            BuilderHooks.Invoke(builder, "RecordPairedAggregateResult", call, invocation, returned.Sig, result, assignment, projections);
            ValueHookSupport.Require(builder.FrameConflicts.SetEquals(expectConflict ? [-128] : Array.Empty<int>()),
                name + ": conflict decision changed.");
            ValueHookSupport.Require(frame.Count == originalFrame.Count && originalFrame.All(p => frame.TryGetValue(p.Key, out TypeSig? now) && ReferenceEquals(now, p.Value)),
                name + ": classifier must not directly retype native storage.");
            ValueHookSupport.Require(context.Block.Statements.Count == 1 && ReferenceEquals(context.Block.Statements[0], assignment),
                name + ": classifier changed or suppressed the native call/store program.");
            ValueHookSupport.Require(nodesBefore.All(saved => ReferenceEquals(saved.n, function.Blocks[0].Nodes[Array.IndexOf(nodesBefore, saved)]) &&
                saved.n.Op == saved.Op && saved.n.Type == saved.Type && saved.n.Addr == saved.Addr && saved.n.In.SequenceEqual(saved.Inputs)),
                name + ": native def-use chain was mutated.");
            string gap = "complete paired aggregate return stored in an incompatible stack object";
            ValueHookSupport.Require(method.Problems.Contains(gap) == expectConflict,
                name + ": unresolved contradiction must remain explicit until lifetime splitting succeeds.");
            checks++;
        }
        Case("closed complete incompatible frame", true);
        Case("same complete value", false, ownerKind: "same");
        Case("compatible Awaiter.task wrapper", false, ownerKind: "wrapper");
        Case("open owner", false, ownerKind: "open");
        Case("unknown field layout", false, ownerKind: "unknown");
        Case("overlapping owner fields", false, ownerKind: "overlap");
        Case("different native PCs", false, nativeChange: "different-pc");
        Case("effect between word stores", false, nativeChange: "effect-between");
        Case("noncontiguous addresses", false, nativeChange: "noncontiguous");
        Case("stores in different blocks", false, nativeChange: "different-block");
        Case("mixed call projections", false, nativeChange: "mixed-producer");
        Case("incomplete pair", false, nativeChange: "missing-word");
        Case("dead second word", false, nativeChange: "dead-word");
        Case("synthesized store address", false, nativeChange: "zero-pc");
        Case("wrong projection width", false, nativeChange: "wrong-width");
        Case("numeric source is not a reference result", false, returnChange: "numeric-source");
        Case("incomplete native return layout", false, returnChange: "short-layout");
        Case("declared return mismatch", false, returnChange: "declared-mismatch");
        Case("open return type", false, returnChange: "open");
        return checks;
    }
}
