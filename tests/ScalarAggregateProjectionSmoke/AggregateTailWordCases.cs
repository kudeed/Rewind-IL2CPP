using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Source fixtures; execution is controlled by the current checkpoint stage plan.
internal static class AggregateTailWordCases
{
    private static int _checks, _nextType = 29500;
    private static ulong _nextTarget = 0xB000;
    private static void Require(bool value, string why)
    {
        _checks++;
        if (!value) throw new InvalidOperationException(why);
    }

    internal static void Run(Il2CppModel model, ProgramAnalysis program)
    {
        _checks = 0;
        TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
        TypeSig voidType = model.Sigs.Primitive(Il2CppTypeEnum.Void);
        TypeSig reference = model.Sigs.Primitive(Il2CppTypeEnum.Object);

        TypeDef Triple(string change)
        {
            var type = ValueHookSupport.Define(model, "Tail" + (++_nextType), true,
                ("First", i4, 0), ("Second", i4, 4), ("Third", i4, 8));
            type.Flags = 1 | TypeDef.SequentialLayout;
            type.Sizes = new RawTypeSizes(change == "size16" ? 32U : 28U,
                change == "size16" ? 16 : 12, 0, 0);
            if (change == "overlap") type.Fields[2].Offset = 20;
            if (change == "reference-field") type.Fields[2].Type = reference;
            if (change == "float-field") type.Fields[2].Type = model.Sigs.Primitive(Il2CppTypeEnum.R4);
            if (change == "explicit") type.Flags = 1 | TypeDef.ExplicitLayout;
            return type;
        }

        void Case(string change, bool expected, int payload = unchecked((int)0x81234567))
        {
            TypeDef triple = Triple(change);
            TypeDef owner = ValueHookSupport.Define(model, "TailOwner" + (++_nextType), false);
            var target = new MethodDef { Name = "Consume", DeclaringType = owner, Flags = 6,
                Address = _nextTarget += 4, ReturnType = voidType,
                Parameters = [new ParamDef { Position = 0, Type = triple.Sig }] };
            model.MethodsByAddress[target.Address] = [target];
            if (change == "ambiguous")
                model.MethodsByAddress[target.Address].Add(new MethodDef { Name = "Other", DeclaringType = owner,
                    Address = target.Address, Flags = 6, ReturnType = voidType, Parameters = target.Parameters });
            using var context = new BuilderHooks.Context(model, program, reference, []);
            HirBuilder builder = context.Builder;
            Function function = BuilderHooks.Field<Function>(builder, "_fn");
            Block block = BuilderHooks.Field<Block>(builder, "_block");
            BuilderHooks.Field<Dictionary<Block, HBlock>>(builder, "_hblock")[block] = context.Block;
            var old = new Node { Id = 1, Op = Op.Param, Type = VT.I64, Imm = 0 };
            var low = new Node { Id = 2, Op = Op.Param, Type = VT.I32, Imm = 1 };
            function.Params[0] = old; function.Params[1] = low;
            var constant = new Node { Id = 3, Op = Op.Const, Type = VT.I64,
                Imm = change == "wrong-mask" ? -1L : unchecked((long)0xFFFFFFFF00000000UL) };
            var mask = new Node { Id = 4, Op = Op.And, Type = VT.I64, Addr = 0x8008, In = [old, constant] };
            var extension = new Node { Id = 5, Op = change == "signed-low" ? Op.SExt : Op.ZExt,
                Type = VT.I64, Addr = 0x8004, In = [low] };
            var word = new Node { Id = 6, Op = Op.Or, Type = VT.I64, Addr = 0x800C, In = [mask, extension] };
            var first = new Node { Id = 7, Op = Op.Const, Type = VT.I64, Imm = 0x0011223344556677 };
            var zero = new Node { Id = 8, Op = Op.Const, Type = VT.I64 };
            var info = new CallInfo { Target = target.Address,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
                    new(ArgSlotKind.IntReg, change == "wrong-slot" ? 3 : 2), new(ArgSlotKind.IntReg, 3)] };
            var call = new Node { Id = 9, Op = Op.Call, Addr = 0x8010, Aux = info, In = [old, first, word, zero] };
            if (change == "indirect") info.Indirect = true;
            if (change == "methodinfo") call.In = [old, first, zero, word];
            var nodes = new List<Node> { mask, extension, word, call };
            HField? peekedLow = null;
            if (change == "peeked-low")
            {
                function.Params.Remove(1);
                var holder = ValueHookSupport.Define(model, "PeekedLowOwner", false, ("Value", i4, 0));
                peekedLow = new HField { Object = new HArg(0) { Type = holder.Sig },
                    Field = holder.Fields[0], DeclaringType = holder.Sig, Type = i4 };
                var offset = new Node { Id = 30, Op = Op.Const, Type = VT.I64, Imm = 16 };
                var address = new Node { Id = 31, Op = Op.Add, Type = VT.I64, Addr = 0x8000, In = [old, offset] };
                low.Op = Op.Load; low.Addr = 0x8000; low.In = [address];
                nodes.InsertRange(0, [address, low]);
            }
            if (change == "full-store") nodes.Add(new Node { Id = 10, Op = Op.Store, Addr = 0x8014, In = [old, word] });
            if (change == "full-compare") nodes.Add(new Node { Id = 10, Op = Op.CmpEq, Type = VT.I1, Addr = 0x8014, In = [word, zero] });
            if (change == "full-return") nodes.Add(new Node { Id = 10, Op = Op.Return, Addr = 0x8014, In = [word] });
            if (change == "extra-mask-user") nodes.Add(new Node { Id = 10, Op = Op.Store, Addr = 0x8014, In = [old, mask] });
            if (change is "phi-cycle" or "phi-full-exit" or "terminal-less-cycle" or "tail-only-through-phi")
            {
                var entry = new Block { Id = 40 };
                function.Blocks.Insert(0, entry);
                entry.Succs.Add(block); block.Succs.Add(block);
                block.Preds.Add(entry); block.Preds.Add(block);
                var phi = new Node { Id = 11, Op = Op.Phi, Type = VT.I64, Block = block };
                block.Phis.Add(phi);
                phi.In = [word, phi];
                if (change != "terminal-less-cycle")
                {
                    mask.In[0] = phi;
                    phi.In = [old, word];
                }
                if (change == "tail-only-through-phi")
                {
                    mask.In[0] = old;
                    phi.In = [old, word];
                    call.In[2] = phi;
                }
                if (change == "phi-full-exit")
                    nodes.Add(new Node { Id = 12, Op = Op.Store, Addr = 0x8014, In = [old, phi] });
            }
            Node? historicalLoad = null;
            if (change == "historical-low-producer")
            {
                var entry = new Block { Id = 40 };
                function.Blocks.Insert(0, entry);
                entry.Succs.Add(block); block.Succs.Add(block);
                block.Preds.Add(entry); block.Preds.Add(block);
                historicalLoad = new Node { Id = 50, Op = Op.Load, Type = VT.I32,
                    Addr = 0x7FE0, In = [old], Block = entry };
                var oldExtension = new Node { Id = 51, Op = Op.ZExt, Type = VT.I64,
                    Addr = 0x7FE0, In = [historicalLoad], Block = entry };
                var oldMask = new Node { Id = 52, Op = Op.And, Type = VT.I64,
                    Addr = 0x7FE4, In = [old, constant], Block = entry };
                var oldWord = new Node { Id = 53, Op = Op.Or, Type = VT.I64,
                    Addr = 0x7FE8, In = [oldMask, oldExtension], Block = entry };
                entry.Nodes.AddRange([historicalLoad, oldExtension, oldMask, oldWord]);
                var phi = new Node { Id = 54, Op = Op.Phi, Type = VT.I64, Block = block, In = [oldWord, word] };
                block.Phis.Add(phi); mask.In[0] = phi;
                // No retained independent required-call use of historicalLoad exists.
            }
            ValueHookSupport.Install(context, nodes.ToArray());
            foreach (Node phi in block.Phis)
                foreach (Node input in phi.In)
                {
                    var uses = BuilderHooks.Field<Dictionary<Node, List<Node>>>(builder, "_uses");
                    if (!uses.TryGetValue(input, out var found)) uses[input] = found = [];
                    found.Add(phi);
                }
            context.Semantics[old] = new SVal(new HArg(0) { Type = reference });
            context.Semantics[low] = new SVal(peekedLow ?? (HExpr)new HConst(payload, i4));
            if (change == "held-low")
            {
                context.Semantics[word] = new SVal(new HOpaque("old_whole_peek") { Type = i8 });
                BuilderHooks.Field<Dictionary<Node, List<string>>>(builder, "_heldProblems")[low] = ["retained low input gap"];
                BuilderHooks.Field<Dictionary<Node, List<string>>>(builder, "_heldProblems")[word] = ["unobserved old high gap"];
                BuilderHooks.Field<Dictionary<Node, List<Node>>>(builder, "_heldUnder")[word] = [low];
            }
            var nativeBefore = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
                .Select(n => (Node: n, n.Op, n.Type, n.Addr, Inputs: n.In.ToArray())).ToArray();
            BuilderHooks.Invoke(builder, "PlanAggregateTailWords");
            var plans = BuilderHooks.Field<Dictionary<Node, AggregateTailWordProof.Evidence>>(builder, "_aggregateTailWords");
            Require(plans.ContainsKey(word) == (expected || historicalLoad != null || change == "cross-node"), change + ": native use/ABI gate");
            if (historicalLoad != null || change == "cross-node")
            {
                if (historicalLoad != null)
                    Require(plans[word].CapturedSources.Contains(historicalLoad),
                        "historical low producer must remain in the effect dependency closure");
                typeof(HirBuilder).GetField("_building", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(builder, true);
                typeof(HirBuilder).GetField("_cfg", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(builder, new Cfg(function));
                typeof(HirBuilder).GetField("_node", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(builder,
                    change == "cross-node" ? call : word);
                object?[] arguments = [word, null];
                bool activated = (bool)typeof(HirBuilder).GetMethod("TryAggregateTailWord",
                    BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(builder, arguments)!;
                Require(!activated && context.Block.Statements.Count == 0,
                    change + ": missing producer witness or wrong original node must reject without effects");
            }
            else if (expected)
            {
                typeof(HirBuilder).GetField("_building", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(builder, true);
                typeof(HirBuilder).GetField("_cfg", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(builder, new Cfg(function));
                if (peekedLow != null)
                {
                    BuilderHooks.Field<Dictionary<Node, List<string>>>(builder, "_heldProblems")[low] = ["retained cached load gap"];
                    typeof(HirBuilder).GetField("_node", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(builder, low);
                    BuilderHooks.Invoke(builder, "Materialize", low);
                    Require(context.Block.Statements.Single() is HAssign capturedLow &&
                        ReferenceEquals(capturedLow.Value, peekedLow) && capturedLow.Address == low.Addr &&
                        context.Semantics[low] is SVal { Expr: HLocal },
                        "pre-peeked I32 field must be captured once at the actual Load node");
                    Require(BuilderHooks.Field<HMethod>(builder, "_h").Problems.Contains("retained cached load gap"),
                        "capturing the real low load must release its held diagnostics");
                }
                typeof(HirBuilder).GetField("_node", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(builder, word);
                BuilderHooks.Invoke(builder, "Materialize", word);
                Require(context.Semantics[word] is SParts { Size: 8, Parts.Count: 1 } parts &&
                    parts.Parts[0] is { Offset: 0, Size: 4, Value: HLocal },
                    change + ": complete low32 snapshot only");
                var capture = (HAssign)context.Block.Statements.Last();
                Require(capture.Address == word.Addr && (peekedLow != null
                        ? capture.Value is HLocal
                        : capture.Value is HConst { Value: int value } && value == payload),
                    change + ": source, signed payload and capture timing");
                object carried = Enum.Parse(typeof(HirBuilder).GetNestedType("Carried", BindingFlags.NonPublic)!, "Words");
                BuilderHooks.Invoke(builder, "StructFromRegisters", new Node?[] { first, word },
                    triple.Sig, carried, call.Addr);
                Require(context.Block.Statements.OfType<HAssign>().Any(a =>
                    a.Target is HField field && ReferenceEquals(field.Field, triple.Fields[2]) &&
                    a.Value is HLocal held && ReferenceEquals(held.Variable, ((HLocal)capture.Target).Variable)),
                    change + ": real StoreParts consumes the unchanged last field");
                Require(!BuilderHooks.Field<HMethod>(builder, "_h").Problems.Contains(HirBuilder.ReferenceArithmetic),
                    change + ": no numeric reinterpretation of old reference");
                if (change == "held-low")
                {
                    HMethod method = BuilderHooks.Field<HMethod>(builder, "_h");
                    Require(method.Problems.Contains("retained low input gap") &&
                        !method.Problems.Contains("unobserved old high gap"),
                        "partial-word activation must release real low-input gaps");
                }
            }
            Require(nativeBefore.All(saved => saved.Node.Op == saved.Op && saved.Node.Type == saved.Type &&
                saved.Node.Addr == saved.Addr && saved.Node.In.SequenceEqual(saved.Inputs)),
                change + ": original MIR/effects/phi inputs are immutable");
        }

        Case("plain", true);
        Case("held-low", true);
        Case("peeked-low", true);
        Case("phi-cycle", true);
        Case("zero", true, 0);
        Case("minus-one", true, -1);
        Case("minimum", true, int.MinValue);
        Case("maximum", true, int.MaxValue);
        foreach (string change in new[] { "size16", "overlap", "reference-field", "float-field", "explicit",
            "ambiguous", "wrong-mask", "signed-low", "wrong-slot", "indirect", "methodinfo",
            "full-store", "full-compare", "full-return", "extra-mask-user", "phi-full-exit", "terminal-less-cycle", "tail-only-through-phi", "historical-low-producer", "cross-node" })
            Case(change, false);

        // A materialized load is not automatically an effect witness. A second
        // definition, absent real use, speculative opaque call, moved definition,
        // or a reconstructed field read must all fail the independent-source gate.
        foreach (string change in new[] { "branch", "managed-call", "no-use", "wrong-pc", "redefined", "opaque", "not-snapshot" })
        {
            using var context = new BuilderHooks.Context(model, program, reference, []);
            HirBuilder builder = context.Builder;
            HMethod method = BuilderHooks.Field<HMethod>(builder, "_h");
            HVar sourceVar = method.NewLocal(reference, "oldSource");
            HExpr local = new HLocal(sourceVar) { Type = reference };
            TypeDef container = ValueHookSupport.Define(model, "OriginalCaptureOwner", false,
                ("Old", reference, 0));
            var originalRead = new HField { Object = new HArg(0) { Type = container.Sig },
                Field = container.Fields[0], DeclaringType = container.Sig, Type = reference };
            Block native = BuilderHooks.Field<Block>(builder, "_block");
            Function function = BuilderHooks.Field<Function>(builder, "_fn");
            var address = new Node { Id = 69, Op = Op.Param, Type = VT.I64 };
            function.Params[0] = address;
            var source = new Node { Id = 70, Op = Op.Load, Type = VT.I64, Addr = 0x7000,
                In = [address], Block = native };
            native.Nodes.Add(source);
            BuilderHooks.Field<Dictionary<Block, HBlock>>(builder, "_hblock")[native] = context.Block;
            typeof(HirBuilder).GetField("_cfg", BindingFlags.Instance | BindingFlags.NonPublic)!
                .SetValue(builder, new Cfg(function));
            BuilderHooks.Field<Dictionary<HVar, HField>>(builder, "_fieldTemps")[sourceVar] = originalRead;
            context.Semantics[source] = new SVal(change == "not-snapshot" ? new HArg(0) { Type = reference } : local);
            context.Block.Statements.Add(new HAssign(local, originalRead)
                { Address = change == "wrong-pc" ? 0x7004UL : source.Addr });
            if (change == "redefined") context.Block.Statements.Add(new HAssign(local, new HConst(null, reference)) { Address = source.Addr });
            if (change == "branch")
            {
                var zero = new Node { Id = 71, Op = Op.Const, Type = VT.I64 };
                var compare = new Node { Id = 72, Op = Op.CmpNe, Type = VT.I1, Addr = 0x7004,
                    In = [source, zero], Block = native };
                var branch = new Node { Id = 73, Op = Op.Branch, Addr = 0x7004, In = [compare], Block = native };
                native.Nodes.AddRange([compare, branch]);
                context.Block.Statements.Add(new HBranch(new HCompare(HCompareOp.Ne, local, new HConst(null, reference)),
                    new HBlock { Id = 90 }, new HBlock { Id = 91 }) { Address = 0x7004 });
            }
            if (change == "managed-call")
            {
                TypeDef consumer = ValueHookSupport.Define(model, "RetainedConsumer", false);
                var invoke = new MethodDef { DeclaringType = consumer, Name = "Observe", Flags = MethodDef.Static | 6,
                    Address = 0xC000, ReturnType = voidType,
                    Parameters = [new ParamDef { Position = 0, Type = reference }] };
                native.Nodes.Add(new Node { Id = 74, Op = Op.Call, Addr = 0x7004, Block = native,
                    In = [source], Aux = new CallInfo { Target = invoke.Address, Slots = [new(ArgSlotKind.IntReg, 0)] } });
                context.Block.Statements.Add(new HEval(new HCall { Method = invoke, Arguments = [local], Type = voidType }) { Address = 0x7004 });
            }
            if (change == "opaque") context.Block.Statements.Add(new HEval(new HOpaque("unknown_call", local) { Type = voidType }));
            bool retained = (bool)BuilderHooks.Invoke(builder, "RetainedAggregateTailSource", source)!;
            Require(retained == (change == "managed-call"), change + ": effect witness must be exact and independently used");
        }

        // Exercise the ordinary driver, not only the private hooks. An original
        // I32 field load supplies the last field while the prior reference value
        // occupies only the unobserved high half. The direct call remains once.
        {
            TypeDef triple = Triple("ordinary");
            TypeDef owner = ValueHookSupport.Define(model, "OrdinaryTailOwner", false, ("Payload", i4, 0));
            var consume = new MethodDef { Name = "ConsumeTail", DeclaringType = owner, Flags = 6,
                Address = _nextTarget += 4, ReturnType = voidType,
                Parameters = [new ParamDef { Position = 0, Type = triple.Sig }] };
            model.MethodsByAddress[consume.Address] = [consume];
            var caller = new MethodDef { Name = "Caller", DeclaringType = owner, Flags = MethodDef.Static | 6,
                ReturnType = voidType, Parameters = [new ParamDef { Position = 0, Type = owner.Sig }] };
            var block = new Block { Id = 0, Start = 0xD000, End = 0xD020 };
            var function = new Function { Regs = RegisterModel.Arm64, Address = block.Start,
                End = block.End, Blocks = [block] };
            Node old = function.NewNode(Op.Param, VT.I64, null); old.Imm = 0; function.Params[0] = old;
            Node Const(long value)
            {
                Node node = function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node;
            }
            Node At(Op operation, VT width, ulong pc, params Node[] inputs)
            {
                Node node = function.NewNode(operation, width, block);
                node.Addr = pc; node.In = inputs; block.Nodes.Add(node); return node;
            }
            Node fieldAddress = At(Op.Add, VT.I64, 0xD000, old, Const(16));
            Node low = At(Op.Load, VT.I32, 0xD000, fieldAddress);
            Node extension = At(Op.ZExt, VT.I64, 0xD000, low);
            Node mask = At(Op.And, VT.I64, 0xD004, old, Const(unchecked((long)0xFFFFFFFF00000000UL)));
            Node word = At(Op.Or, VT.I64, 0xD008, mask, extension);
            Node call = At(Op.Call, VT.None, 0xD00C, old, Const(0x1122334455667788), word, Const(0));
            call.Aux = new CallInfo { Target = consume.Address,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
                    new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] };
            At(Op.Return, VT.None, 0xD010);
            var native = block.Nodes.Select(node => (Node: node, node.Op, node.Type,
                node.Addr, Inputs: node.In.ToArray())).ToArray();
            var builder = new HirBuilder(program, new LiftedMethod { Method = caller,
                Abi = program.Abi.For(caller, [], []), Function = function });
            HMethod body = builder.Build();
            var expressions = new List<HExpr>();
            foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
                FinallyFolding.Visit(statement, expressions.Add);
            Require(expressions.OfType<HCall>().Count(invocation => ReferenceEquals(invocation.Method, consume)) == 1,
                "ordinary Build retains the managed producer/call exactly once");
            Require(expressions.OfType<HField>().Count(field => ReferenceEquals(field.Field, owner.Fields[0])) == 1,
                "ordinary Build reads the original I32 source exactly once");
            Require(!body.Problems.Contains(HirBuilder.ReferenceArithmetic) &&
                !expressions.OfType<HOpaque>().Any(opaque => opaque.Text == "reference_arithmetic"),
                "ordinary Build does not evaluate the unobserved reference high-half mask");
            Require(native.All(saved => saved.Node.Op == saved.Op && saved.Node.Type == saved.Type &&
                saved.Node.Addr == saved.Addr && saved.Node.In.SequenceEqual(saved.Inputs)),
                "ordinary Build retains native node and call identity");
        }

        // Ordinary Build must create SNewObject and its constructor claim itself.
        // The loop preserves the old high32 just like the original register use;
        // the only observable payload is the exact 12-byte call argument.
        {
            TypeDef triple = Triple("allocated-ordinary");
            TypeDef allocatedType = ValueHookSupport.Define(model, "OrdinaryAllocatedTail", false);
            TypeDef holder = ValueHookSupport.Define(model, "OrdinaryAllocatedTailHolder", false, ("Payload", i4, 0));
            ulong allocatorAddress = _nextTarget += 4, constructorAddress = _nextTarget += 4;
            program.Helpers.Add(allocatorAddress, new Rewind.Analysis.Runtime.HelperInfo(
                Kind: Rewind.Analysis.Runtime.HelperKind.ObjectNew, IntArgs: 1,
                NoReturn: false, ReturnsValue: true, Name: "ordinary tail allocation"));
            var constructor = new MethodDef { Name = ".ctor", DeclaringType = allocatedType, Flags = 6,
                Address = constructorAddress, ReturnType = voidType };
            var use = new MethodDef { Name = "UseAllocated", DeclaringType = allocatedType, Flags = MethodDef.Static | 6,
                Address = _nextTarget += 4, ReturnType = voidType,
                Parameters = [new ParamDef { Position = 0, Type = allocatedType.Sig }] };
            var consume = new MethodDef { Name = "ConsumeAllocatedTail", DeclaringType = holder, Flags = 6,
                Address = _nextTarget += 4, ReturnType = voidType,
                Parameters = [new ParamDef { Position = 0, Type = triple.Sig }] };
            model.MethodsByAddress[constructor.Address] = [constructor];
            model.MethodsByAddress[use.Address] = [use];
            model.MethodsByAddress[consume.Address] = [consume];
            program.Defaults.Slots[0xE100] = allocatedType;
            var caller = new MethodDef { Name = "AllocatedTailCaller", DeclaringType = holder, Flags = MethodDef.Static | 6,
                ReturnType = voidType, Parameters = [
                    new ParamDef { Position = 0, Type = holder.Sig },
                    new ParamDef { Position = 1, Type = model.Sigs.Primitive(Il2CppTypeEnum.Boolean) }] };
            var entry = new Block { Id = 0, Start = 0xE000, End = 0xE014 };
            var loop = new Block { Id = 1, Start = 0xE020, End = 0xE040 };
            var exit = new Block { Id = 2, Start = 0xE050, End = 0xE054 };
            entry.Succs.Add(loop); loop.Preds.Add(entry);
            loop.Succs.Add(loop); loop.Preds.Add(loop);
            loop.Succs.Add(exit); exit.Preds.Add(loop);
            var function = new Function { Regs = RegisterModel.Arm64, Address = entry.Start,
                End = exit.End, Blocks = [entry, loop, exit] };
            Node receiver = function.NewNode(Op.Param, VT.I64, null); receiver.Imm = 0; function.Params[0] = receiver;
            Node repeat = function.NewNode(Op.Param, VT.I32, null); repeat.Imm = 1; function.Params[1] = repeat;
            Node Const(long value)
            {
                Node node = function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node;
            }
            Node At(Block block, Op operation, VT width, ulong pc, params Node[] inputs)
            {
                Node node = function.NewNode(operation, width, block);
                node.Addr = pc; node.In = inputs; block.Nodes.Add(node); return node;
            }
            Node klass = At(entry, Op.SlotValue, VT.I64, 0xE000); klass.Imm = 0xE100;
            Node allocate = At(entry, Op.Call, VT.None, 0xE004, klass);
            allocate.Aux = new CallInfo { Target = allocatorAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node source = At(entry, Op.Proj, VT.I64, allocate.Addr, allocate); source.Imm = CallResult.IntReturn;
            Node construct = At(entry, Op.Call, VT.None, 0xE008, source, Const(0));
            construct.Aux = new CallInfo { Target = constructorAddress,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            Node independent = At(entry, Op.Call, VT.None, 0xE00C, source, Const(0));
            independent.Aux = new CallInfo { Target = use.Address,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            At(entry, Op.Jump, VT.None, 0xE010);
            Node phi = function.NewNode(Op.Phi, VT.I64, loop); loop.Phis.Add(phi);
            Node fieldAddress = At(loop, Op.Add, VT.I64, 0xE020, receiver, Const(16));
            Node low = At(loop, Op.Load, VT.I32, 0xE020, fieldAddress);
            Node extension = At(loop, Op.ZExt, VT.I64, 0xE020, low);
            Node mask = At(loop, Op.And, VT.I64, 0xE024, phi, Const(unchecked((long)0xFFFFFFFF00000000UL)));
            Node word = At(loop, Op.Or, VT.I64, 0xE028, mask, extension);
            phi.In = [source, word];
            Node call = At(loop, Op.Call, VT.None, 0xE02C, receiver, Const(0x1122334455667788), word, Const(0));
            call.Aux = new CallInfo { Target = consume.Address,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
                    new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] };
            At(loop, Op.Branch, VT.None, 0xE030, repeat);
            At(exit, Op.Return, VT.None, 0xE050);
            var native = function.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes))
                .Select(node => (Node: node, node.Op, node.Type, node.Addr, Inputs: node.In.ToArray())).ToArray();
            var builder = new HirBuilder(program, new LiftedMethod { Method = caller,
                Abi = program.Abi.For(caller, [], []), Function = function });
            HMethod body = builder.Build();
            var expressions = new List<HExpr>();
            foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements))
                FinallyFolding.Visit(statement, expressions.Add);
            SNewObject fresh = BuilderHooks.Field<List<SNewObject>>(builder, "_freshObjects").Single();
            Require(fresh.Constructed && fresh.Claims.Count == 1 &&
                BuilderHooks.Field<Dictionary<Node, Sem>>(builder, "_sem").TryGetValue(source, out Sem? actualSource) &&
                ReferenceEquals(actualSource, fresh),
                "ordinary Build itself records the original allocation symbol and constructor claim");
            Require(BuilderHooks.Field<Dictionary<Node, AggregateTailWordProof.Evidence>>(builder, "_aggregateTailWords")
                    .TryGetValue(word, out var proof) && proof.CapturedSources.Contains(source) &&
                BuilderHooks.Field<Dictionary<Node, Sem>>(builder, "_aggregateTailValues").ContainsKey(word),
                "ordinary Build activates the retained allocation branch at the original OR");
            Require(expressions.OfType<HNewObject>().Count(created => ReferenceEquals(created.Constructor, constructor)) == 1 &&
                expressions.OfType<HCall>().Count(invocation => ReferenceEquals(invocation.Method, use)) == 1 &&
                expressions.OfType<HCall>().Count(invocation => ReferenceEquals(invocation.Method, consume)) == 1,
                "ordinary allocation, constructor, independent use and aggregate consumer each remain once");
            Require(expressions.OfType<HField>().Count(field => ReferenceEquals(field.Field, holder.Fields[0])) == 1,
                "ordinary allocated-tail low field is snapshotted once at its native load");
            Require(body.Problems.Count == 0 &&
                !expressions.OfType<HOpaque>().Any(opaque => opaque.Text == "reference_arithmetic"),
                "ordinary allocated tail has no recovery gap: " + string.Join("; ", body.Problems) + "\n" + HirPrinter.Canonical(body));
            Require(native.All(saved => saved.Node.Op == saved.Op && saved.Node.Type == saved.Type &&
                saved.Node.Addr == saved.Addr && saved.Node.In.SequenceEqual(saved.Inputs)),
                "ordinary allocated-tail Build preserves the original MIR/effect/phi graph");
        }

        AllocatedSources(model, program);
        Console.WriteLine($"Prepared aggregate tail word checks: {_checks}");
    }

    private static void AllocatedSources(Il2CppModel model, ProgramAnalysis program)
    {
        foreach (string change in new[] { "plain", "closed", "shared-other-context", "unknown-allocator",
            "wrong-klass", "wrong-projection", "unconstructed", "shared", "copied-early", "address-taken",
            "missing-allocation", "allocation-pc", "missing-claim", "duplicate-claim", "wrong-constructor",
            "constructor-receiver", "wrong-context", "duplicate-context", "redefined-local",
            "no-independent-call", "different-native-source", "different-managed-local" })
        {
            bool generic = change is "closed" or "shared-other-context" or "wrong-context" or "duplicate-context";
            bool expected = change is "plain" or "closed" or "shared-other-context";
            TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4), i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            TypeSig voidType = model.Sigs.Primitive(Il2CppTypeEnum.Void);
            TypeDef owner = ValueHookSupport.Define(model, "AllocatedTail" + (++_nextType), false);
            if (generic)
                owner.GenericParameters = [new GenericParam { Index = ++_nextType, Name = "T", Position = 0, OwnerType = owner }];
            TypeSig type = generic ? model.Sigs.GenericInst(owner, [i4]) : owner.Sig;
            TypeDef otherOwner = ValueHookSupport.Define(model, "OtherAllocatedTail" + (++_nextType), false);
            ulong allocatorAddress = _nextTarget += 4, constructorAddress = _nextTarget += 4;
            program.Helpers.Add(allocatorAddress, new Rewind.Analysis.Runtime.HelperInfo(
                Kind: Rewind.Analysis.Runtime.HelperKind.ObjectNew, IntArgs: 1,
                NoReturn: false, ReturnsValue: true, Name: "retained tail allocation fixture"));
            var constructor = new MethodDef { Name = ".ctor", DeclaringType = owner, Flags = 6,
                Address = generic ? 0 : constructorAddress, ReturnType = voidType };
            if (generic)
            {
                var instance = new MethodInst { Method = constructor, Address = constructorAddress,
                    ClassArguments = [change == "wrong-context" ? i8 : i4] };
                model.InstsByAddress[constructorAddress] = [instance];
                if (change is "shared-other-context" or "duplicate-context")
                    model.InstsByAddress[constructorAddress].Add(new MethodInst { Method = constructor,
                        Address = constructorAddress, ClassArguments = [change == "duplicate-context" ? i4 : i8] });
            }
            else model.MethodsByAddress[constructorAddress] = [constructor];
            var observe = new MethodDef { Name = "Observe", DeclaringType = owner, Flags = MethodDef.Static | 6,
                Address = _nextTarget += 4, ReturnType = voidType,
                Parameters = [new ParamDef { Position = 0, Type = type }] };

            using var context = new BuilderHooks.Context(model, program, type, []);
            HirBuilder builder = context.Builder;
            Function function = BuilderHooks.Field<Function>(builder, "_fn");
            Block native = BuilderHooks.Field<Block>(builder, "_block");
            HMethod body = BuilderHooks.Field<HMethod>(builder, "_h");
            BuilderHooks.Field<Dictionary<Block, HBlock>>(builder, "_hblock")[native] = context.Block;
            typeof(HirBuilder).GetField("_cfg", BindingFlags.Instance | BindingFlags.NonPublic)!
                .SetValue(builder, new Cfg(function));
            HVar variable = body.NewLocal(type, "allocated"), otherVariable = body.NewLocal(type, "other");
            var local = new HLocal(variable) { Type = type };
            var klass = new Node { Id = 100, Op = Op.Param, Type = VT.I64, Imm = 0 };
            function.Params[0] = klass;
            var zero = new Node { Id = 101, Op = Op.Const, Type = VT.I64 };
            var allocator = new Node { Id = 102, Op = Op.Call, Addr = 0x7200, Block = native, In = [klass],
                Aux = new CallInfo { Target = allocatorAddress, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            var source = new Node { Id = 103, Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn,
                Addr = allocator.Addr, Block = native, In = [allocator] };
            var nativeConstructor = new Node { Id = 104, Op = Op.Call, Addr = 0x7204, Block = native, In = [source, zero],
                Aux = new CallInfo { Target = constructorAddress,
                    Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] } };
            var consumer = new Node { Id = 105, Op = Op.Call, Addr = 0x7208, Block = native, In = [source],
                Aux = new CallInfo { Target = observe.Address, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            native.Nodes.AddRange([allocator, source, nativeConstructor, consumer]);
            var allocation = new HAssign(local, new HTypeExpr(HTypeOp.Allocate, type, null) { Type = type })
                { Address = allocator.Addr };
            HExpr[] arguments = [];
            var made = new HAssign(new HLocal(variable) { Type = type }, new HNewObject {
                Constructor = constructor, DeclaringType = generic ? type : null, Arguments = arguments, Type = type })
                { Address = nativeConstructor.Addr };
            var onRaw = new HCall { Method = constructor, DeclaringType = generic ? type : null,
                This = local, Arguments = arguments, Type = voidType };
            var fresh = new SNewObject(type, variable) { Constructed = true, Allocation = allocation };
            fresh.Claims.Add((context.Block, made, onRaw));
            fresh.ClaimSites.Add((native, 3));
            BuilderHooks.Field<List<SNewObject>>(builder, "_freshObjects").Add(fresh);
            context.Semantics[klass] = new SKlass(type); context.Semantics[source] = fresh;
            var requiredCall = new HEval(new HCall { Method = observe, Arguments = [local], Type = voidType })
                { Address = consumer.Addr };
            context.Block.Statements.AddRange([allocation, made, requiredCall]);

            switch (change)
            {
                case "unknown-allocator": ((CallInfo)allocator.Aux!).Target = _nextTarget += 4; break;
                case "wrong-klass": context.Semantics[klass] = new SKlass(otherOwner.Sig); break;
                case "wrong-projection": source.Imm = CallResult.IntReturn2; break;
                case "unconstructed": fresh.Constructed = false; break;
                case "shared": fresh.Shared = true; break;
                case "copied-early": fresh.CopiedEarly = true; break;
                case "address-taken": variable.AddressTaken = true; break;
                case "missing-allocation": context.Block.Statements.Remove(allocation); break;
                case "allocation-pc": allocation.Address += 4; break;
                case "missing-claim": context.Block.Statements.Remove(made); break;
                case "duplicate-claim": fresh.Claims.Add(fresh.Claims[0]); break;
                case "wrong-constructor": ((CallInfo)nativeConstructor.Aux!).Target = allocatorAddress; break;
                case "constructor-receiver": nativeConstructor.In[0] = zero; break;
                case "redefined-local":
                    context.Block.Statements.Add(new HAssign(local, new HConst(null, type)) { Address = 0x720C }); break;
                case "no-independent-call": context.Block.Statements.Remove(requiredCall); break;
                case "different-native-source": consumer.In[0] = zero; break;
                case "different-managed-local":
                    ((HCall)requiredCall.Expression).Arguments = [new HLocal(otherVariable) { Type = type }]; break;
            }
            var beforeNative = native.Nodes.Select(node => (Node: node, node.Op, node.Type, node.Addr, Inputs: node.In.ToArray())).ToArray();
            HStmt[] beforeHir = context.Block.Statements.ToArray();
            bool retained = (bool)BuilderHooks.Invoke(builder, "RetainedAggregateTailSource", source)!;
            Require(retained == expected, change + ": a retained allocation needs exact source/claim/context and independent use");
            Require(beforeNative.All(saved => saved.Node.Op == saved.Op && saved.Node.Type == saved.Type &&
                    saved.Node.Addr == saved.Addr && saved.Node.In.SequenceEqual(saved.Inputs)) &&
                beforeHir.SequenceEqual(context.Block.Statements) && ReferenceEquals(fresh.Allocation, allocation),
                change + ": allocation, constructor and original MIR remain owned by their ordinary producer");
        }
    }

}
