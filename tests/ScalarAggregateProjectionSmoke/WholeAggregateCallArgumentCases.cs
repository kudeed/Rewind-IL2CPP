using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// PREPARED_NOT_EXECUTED. The central >=300 original-method gate still applies.
internal static class WholeAggregateCallArgumentCases
{
    private static int _checks, _next;
    private static ulong _address = 0x18000;
    private static void Require(bool value, string message)
    {
        _checks++;
        if (!value) throw new InvalidOperationException(message);
    }

    private sealed class Case
    {
        internal readonly TypeDef Type, Owner;
        internal readonly MethodDef ProducerMethod, ConsumerMethod, EffectMethod, Caller;
        internal readonly MethodAbi ProducerAbi, ConsumerAbi;
        internal readonly AbiParam Argument;
        internal readonly Function Function;
        internal readonly Block Native, UseBlock;
        internal readonly Node Producer, Low, High, Consumer;
        internal readonly HVar Variable;
        internal readonly HCall Invocation;
        internal readonly HAssign Assignment;
        internal readonly HBlock Emitted, Current;
        internal readonly HMethod Body;
        internal readonly Cfg Cfg;

        internal Case(Il2CppModel model, ProgramAnalysis program, string layout = "",
            bool branch = false, bool tail = false)
        {
            int serial = ++_next;
            TypeSig i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            TypeSig voidType = model.Sigs.Primitive(Il2CppTypeEnum.Void);
            Owner = ValueHookSupport.Define(model, "WholeCallOwner" + serial, false);
            var tag = ValueHookSupport.Define(model, "WholeCallTag" + serial, true, ("value__", i8, 0));
            tag.Assembly = Owner.Assembly;
            tag.IsEnum = true;
            tag.EnumUnderlyingType = i8;
            tag.Sizes = new RawTypeSizes(24U, 8, 0, 0);
            Type = ValueHookSupport.Define(model, "WholeCallUnion" + serial, true,
                ("Tag", tag.Sig, 0),
                ("Flag", model.Sigs.Primitive(Il2CppTypeEnum.Boolean), 8),
                ("Integer", i8, 8),
                ("Float", model.Sigs.Primitive(Il2CppTypeEnum.R8), 8),
                ("Text", model.Sigs.Primitive(Il2CppTypeEnum.String), 8));
            Type.Assembly = Owner.Assembly;
            Type.Flags = 1 | TypeDef.ExplicitLayout;
            Type.Sizes = new RawTypeSizes(32U, 16, 0, 0);
            if (layout == "padding") Type.Fields[0].Type = model.Sigs.Primitive(Il2CppTypeEnum.I4);
            if (layout == "nonexplicit") Type.Flags = 1 | TypeDef.SequentialLayout;
            if (layout == "oversized") Type.Sizes = new RawTypeSizes(40U, 24, 0, 0);
            if (layout == "no-union") Type.Fields = [Type.Fields[0], Type.Fields[2]];
            if (layout == "nested")
                Type.Fields[0].Type = ValueHookSupport.Define(model, "Nested" + serial, true, ("Bits", i8, 0)).Sig;

            MethodDef Method(string name, TypeSig result, ParamDef[] parameters) => new()
            {
                Name = name, DeclaringType = Owner, Flags = MethodDef.Static | 6,
                Address = _address += 0x100, ReturnType = result, Parameters = parameters,
            };
            ProducerMethod = Method("Produce", Type.Sig, []);
            ConsumerMethod = Method("Consume", voidType, [new ParamDef { Position = 0, Type = Type.Sig }]);
            EffectMethod = Method("ClassInitEffect", voidType, []);
            Caller = Method("Caller", voidType,
                [new ParamDef { Position = 0, Type = model.Sigs.Primitive(Il2CppTypeEnum.Boolean) }]);
            foreach (MethodDef method in new[] { ProducerMethod, ConsumerMethod, EffectMethod })
                model.MethodsByAddress[method.Address] = [method];
            ProducerAbi = program.Abi.For(ProducerMethod, [], []);
            ConsumerAbi = program.Abi.For(ConsumerMethod, [], []);
            Argument = ConsumerAbi.Params.Single(p => p.Role == ParamRole.Argument);

            Native = new Block { Id = 0, Start = 0xA000, End = 0xA010 };
            UseBlock = branch ? new Block { Id = 2, Start = 0xA020, End = 0xA028 } : Native;
            Function = new Function { Regs = RegisterModel.Arm64, Address = 0xA000, End = 0xA030, Blocks = [Native] };
            Node zero = Function.NewNode(Op.Const, VT.I64, null);
            Node condition = Function.NewNode(Op.Param, VT.I64, null);
            condition.Imm = 0; Function.Params[0] = condition;
            Node At(Block block, Op op, VT width, ulong pc, params Node[] inputs)
            {
                Node node = Function.NewNode(op, width, block);
                node.Addr = pc; node.In = inputs; block.Nodes.Add(node); return node;
            }
            Producer = At(Native, Op.Call, VT.None, 0xA000, zero);
            Producer.Aux = new CallInfo { Target = ProducerMethod.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Low = At(Native, Op.Proj, VT.I64, Producer.Addr, Producer); Low.Imm = CallResult.IntReturn;
            High = At(Native, Op.Proj, VT.I64, Producer.Addr, Producer); High.Imm = CallResult.IntReturn2;
            Emitted = new HBlock { Id = 0 };
            Current = branch ? new HBlock { Id = 2 } : Emitted;
            Variable = new HVar { Name = "original_snapshot", Type = Type.Sig, AddressTaken = true };
            Invocation = new HCall { Method = ProducerMethod, Type = Type.Sig };
            Assignment = new HAssign(new HLocal(Variable) { Type = Type.Sig }, Invocation) { Address = Producer.Addr };
            Emitted.Statements.Add(Assignment);
            Body = new HMethod { Method = Caller, Locals = [Variable], Blocks = [Emitted] };
            if (branch)
            {
                var init = new Block { Id = 1, Start = 0xA010, End = 0xA018 };
                Function.Blocks.AddRange([init, UseBlock]);
                Native.Succs.AddRange([init, UseBlock]); init.Preds.Add(Native); init.Succs.Add(UseBlock);
                UseBlock.Preds.AddRange([Native, init]);
                At(Native, Op.Branch, VT.None, 0xA004, condition);
                Node effect = At(init, Op.Call, VT.None, 0xA010, zero);
                effect.Aux = new CallInfo { Target = EffectMethod.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
                At(init, Op.Jump, VT.None, 0xA014);
                var emittedInit = new HBlock { Id = 1 };
                emittedInit.Statements.Add(new HEval(new HCall { Method = EffectMethod, Type = voidType }) { Address = 0xA010 });
                emittedInit.Statements.Add(new HJump(Current) { Address = 0xA014 });
                Body.Blocks.AddRange([emittedInit, Current]);
            }
            Consumer = At(UseBlock, tail ? Op.TailCall : Op.Call, VT.None, branch ? 0xA020UL : 0xA008UL, Low, High, zero);
            Consumer.Aux = new CallInfo { Target = ConsumerMethod.Address,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            if (!tail) At(UseBlock, Op.Return, VT.None, branch ? 0xA024UL : 0xA00CUL);
            Cfg = new Cfg(Function);
        }

        internal WholeAggregateCallArgumentProof.Evidence? Capture(ProgramAnalysis program) =>
            WholeAggregateCallArgumentProof.Capture(Function, Cfg, Producer, Invocation, Type.Sig, ProducerAbi,
                Variable, Assignment, Emitted,
                new Dictionary<int, Node> { [CallResult.IntReturn] = Low, [CallResult.IntReturn2] = High }, program.Layouts);

        internal bool ArgumentAccepts(WholeAggregateCallArgumentProof.Evidence source) =>
            WholeAggregateCallArgumentProof.ArgumentContract(Consumer, ConsumerMethod, ConsumerAbi, Argument,
                Argument.Position, [Consumer.In[0], Consumer.In[1]], source);

        internal bool Retained(ProgramAnalysis program, WholeAggregateCallArgumentProof.Evidence source, Cfg? cfg = null) =>
            WholeAggregateCallArgumentProof.Retained(source, Function, cfg ?? Cfg, Body, Consumer, Current, program.Layouts);
    }

    internal static void Run(Il2CppModel model, ProgramAnalysis program)
    {
        _checks = 0;
        foreach (string shape in new[] { "padding", "nonexplicit", "oversized", "no-union", "nested" })
        {
            var f = new Case(model, program, layout: shape);
            Require(f.Capture(program) == null, shape + ": unsupported layout acquired a whole-call witness");
        }

        foreach (string change in new[] { "intact", "deleted", "redefined", "field-write", "address-escape",
            "struct-receiver", "byref-argument", "duplicate-producer", "replaced-producer",
            "changed-native-pc", "changed-native-target", "changed-projection", "false-local-type",
            "scope", "unreachable", "non-dominating", "byref-constructor",
            "producer-parameter-change", "producer-return-change", "producer-owner-change" })
        {
            var f = new Case(model, program, branch: change is "unreachable" or "non-dominating");
            var proof = f.Capture(program) ?? throw new Exception("Expected original complete snapshot before mutation.");
            TypeSig voidType = model.Sigs.Primitive(Il2CppTypeEnum.Void);
            HLocal Held() => new(f.Variable) { Type = f.Type.Sig };
            var field = new HField { Object = Held(), Field = f.Type.Fields[4],
                DeclaringType = f.Type.Sig, Type = f.Type.Fields[4].Type };
            if (change == "deleted") f.Emitted.Statements.Remove(f.Assignment);
            if (change == "redefined") f.Emitted.Statements.Add(new HAssign(Held(),
                new HTypeExpr(HTypeOp.Default, f.Type.Sig, null) { Type = f.Type.Sig }));
            if (change == "field-write") f.Emitted.Statements.Add(new HAssign(field,
                new HConst(null, model.Sigs.Primitive(Il2CppTypeEnum.String))));
            if (change == "address-escape") f.Emitted.Statements.Add(new HEval(
                new HAddressOf(field) { Type = model.Sigs.ByRef(field.Type!) }));
            if (change is "struct-receiver" or "byref-argument")
            {
                var mutator = new MethodDef { Name = "Mutate", DeclaringType = change == "struct-receiver" ? f.Type : f.Owner,
                    Flags = change == "struct-receiver" ? (ushort)6 : (ushort)(MethodDef.Static | 6), ReturnType = voidType,
                    Parameters = change == "struct-receiver" ? [] : [new ParamDef { Position = 0, Type = model.Sigs.ByRef(f.Type.Sig) }] };
                f.Emitted.Statements.Add(new HEval(new HCall { Method = mutator, Type = voidType,
                    This = change == "struct-receiver" ? Held() : null,
                    Arguments = change == "struct-receiver" ? [] : [Held()] }));
            }
            if (change == "byref-constructor")
            {
                var constructor = new MethodDef { Name = ".ctor", DeclaringType = f.Owner, Flags = 6,
                    ReturnType = voidType,
                    Parameters = [new ParamDef { Position = 0, Type = model.Sigs.ByRef(f.Type.Sig) }] };
                // BodyEmitter.Arguments takes this bare local's address implicitly.
                f.Emitted.Statements.Add(new HEval(new HNewObject { Constructor = constructor,
                    Arguments = [Held()], Type = f.Owner.Sig }));
            }
            if (change == "producer-parameter-change")
                f.ProducerMethod.Parameters = [new ParamDef { Position = 0, Type = f.Type.Sig }];
            if (change == "producer-return-change")
                f.ProducerMethod.ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            if (change == "producer-owner-change")
                f.ProducerMethod.DeclaringType = ValueHookSupport.Define(model, "DifferentProducerOwner" + _next, false);
            if (change == "duplicate-producer") f.Emitted.Statements.Add(new HEval(f.Invocation) { Address = f.Producer.Addr });
            if (change == "replaced-producer") f.Assignment.Value = new HCall { Method = f.ProducerMethod, Type = f.Type.Sig };
            if (change == "changed-native-pc") f.Producer.Addr += 4;
            if (change == "changed-native-target") ((CallInfo)f.Producer.Aux!).Target += 4;
            if (change == "changed-projection") f.High.Imm = CallResult.IntReturn;
            if (change == "false-local-type") ((HLocal)f.Assignment.Target).Type = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            if (change == "scope") f.UseBlock.Scope = 0;
            Cfg cfg = f.Cfg;
            if (change == "unreachable")
            {
                f.Native.Succs.Clear();
                cfg = new Cfg(f.Function);
            }
            if (change == "non-dominating")
            {
                var entry = new Block { Id = 3, Succs = [f.Native, f.UseBlock] };
                f.Native.Preds.Add(entry); f.UseBlock.Preds.Add(entry);
                f.Function.Blocks.Insert(0, entry);
                cfg = new Cfg(f.Function);
            }
            f.Body.Problems.Add("existing producer/input diagnostic");
            Require(f.Retained(program, proof, cfg) == (change == "intact"), change + ": capture lifetime gate changed");
            Require(f.Body.Problems.SequenceEqual(["existing producer/input diagnostic"]),
                change + ": checking a witness must not clear an existing diagnostic");
        }

        foreach (string change in new[] { "ordinary", "tail", "cross-block", "swapped", "mixed-producer",
            "phi", "LDP", "indirect", "different-target", "duplicate-slot", "methodinfo-overlap", "wrong-type" })
        {
            var f = new Case(model, program, branch: change == "cross-block", tail: change == "tail");
            var proof = f.Capture(program) ?? throw new Exception("Expected immutable call snapshot.");
            var info = (CallInfo)f.Consumer.Aux!;
            if (change == "swapped") (f.Consumer.In[0], f.Consumer.In[1]) = (f.Consumer.In[1], f.Consumer.In[0]);
            if (change is "mixed-producer" or "phi" or "LDP")
                f.Consumer.In[1] = new Node { Op = change == "phi" ? Op.Phi : change == "LDP" ? Op.Load : Op.Proj,
                    Type = VT.I64, Block = f.UseBlock, In = [change == "mixed-producer" ? f.Consumer : f.High], Imm = CallResult.IntReturn2 };
            if (change == "indirect") info.Indirect = true;
            if (change == "different-target") info.Target += 4;
            if (change == "duplicate-slot") info.Slots[1] = info.Slots[0];
            if (change == "methodinfo-overlap")
            {
                int at = f.ConsumerAbi.Params.FindIndex(p => p.Role == ParamRole.MethodInfo);
                f.ConsumerAbi.Params[at] = f.ConsumerAbi.Params[at] with { Position = f.Argument.Position + 1 };
            }
            if (change == "wrong-type")
                f.ConsumerMethod.Parameters[0].Type = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            bool expected = change is "ordinary" or "tail" or "cross-block";
            Require((f.ArgumentAccepts(proof) && f.Retained(program, proof)) == expected,
                change + ": argument must use both exact projections in one original ABI parameter");
        }

        // Aapcs64Abi.For deliberately caches its result. Changing another
        // parameter before the aggregate can move both native lanes while the
        // cached object and aggregate TypeSig still compare equal.
        foreach (string change in new[] { "prefix-width", "static-to-instance", "return-type", "resolver-ambiguous" })
        {
            var f = new Case(model, program);
            TypeSig i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
            var method = new MethodDef { Name = "ConsumeAfterPrefix", DeclaringType = f.Owner,
                Flags = MethodDef.Static | 6, Address = _address += 0x100,
                ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Position = 0, Type = i8 },
                    new ParamDef { Position = 1, Type = f.Type.Sig }] };
            model.MethodsByAddress[method.Address] = [method];
            MethodAbi cached = program.Abi.For(method, [], []);
            var zero = new Node { Op = Op.Const, Type = VT.I64 };
            var call = new Node { Op = Op.Call, Addr = 0xA100, In = [zero, f.Low, f.High, zero],
                Aux = new CallInfo { Target = method.Address,
                    Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
                        new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] } };
            using var context = new BuilderHooks.Context(model, program, f.Type.Sig, []);
            context.Builder.ChosenCalls[call] = (method, cached, 0);
            Require((bool)BuilderHooks.Invoke(context.Builder, "ExactWholeAggregateMethod", call, method, cached)!,
                change + ": original complete ABI should be exact before mutation");
            if (change == "prefix-width") method.Parameters[0].Type = f.Type.Sig;
            if (change == "static-to-instance") method.Flags = 6;
            if (change == "return-type") method.ReturnType = f.Type.Sig;
            if (change == "resolver-ambiguous")
                model.MethodsByAddress[method.Address].Add(new MethodDef { Name = "Other", DeclaringType = f.Owner,
                    Flags = method.Flags, Address = method.Address, ReturnType = method.ReturnType, Parameters = method.Parameters });
            Require(ReferenceEquals(program.Abi.For(method, [], []), cached),
                change + ": fixture must expose the cache, not a newly computed object");
            Require(!(bool)BuilderHooks.Invoke(context.Builder, "ExactWholeAggregateMethod", call, method, cached)!,
                change + ": current metadata ABI and original resolver identity must be checked again");
        }

        // Ordinary driver cases exercise both production hooks, not only the proof API.
        // The conditional middle call models original class-init ordering. Its effect,
        // the producer assignment, both branches, and the consumer must all remain.
        foreach (string change in new[] { "ordinary", "class-init-tail", "modified-high" })
        {
            var f = new Case(model, program, branch: change == "class-init-tail", tail: change == "class-init-tail");
            if (change == "modified-high")
            {
                Node one = f.Function.NewNode(Op.Const, VT.I64, null); one.Imm = 1;
                Node changed = f.Function.NewNode(Op.Xor, VT.I64, f.UseBlock);
                changed.Addr = 0xA004; changed.In = [f.High, one];
                f.UseBlock.Nodes.Insert(f.UseBlock.Nodes.IndexOf(f.Consumer), changed);
                f.Consumer.In[1] = changed;
            }
            var native = f.Function.Blocks.SelectMany(b => b.Nodes).Select(node =>
                (Node: node, node.Op, node.Type, node.Addr, Inputs: node.In.ToArray())).ToArray();
            var builder = new HirBuilder(program, new LiftedMethod { Method = f.Caller,
                Abi = program.Abi.For(f.Caller, [], []), Function = f.Function });
            HMethod body = builder.Build();
            var expressions = new List<HExpr>();
            foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
                FinallyFolding.Visit(statement, expressions.Add);
            HCall produce = expressions.OfType<HCall>().Single(call => ReferenceEquals(call.Method, f.ProducerMethod));
            HCall consume = expressions.OfType<HCall>().Single(call => ReferenceEquals(call.Method, f.ConsumerMethod));
            HAssign snapshot = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Single(assign => ReferenceEquals(assign.Value, produce));
            Require(snapshot.Target is HLocal && snapshot.Address == f.Producer.Addr,
                change + ": original producer must be captured once at its own instruction");
            if (change == "modified-high")
            {
                Require(consume.Arguments[0] is HOpaque && body.Problems.Any(p => p.Contains("from its registers")),
                    "changed lane must keep the original opaque aggregate diagnostic");
            }
            else
            {
                Require(consume.Arguments[0] is HLocal argument && snapshot.Target is HLocal target &&
                    ReferenceEquals(argument.Variable, target.Variable) && ReferenceEquals(argument.Type, f.Type.Sig),
                    change + ": whole argument must be the exact original snapshot");
                Require(!body.Problems.Any(p => p.Contains("from its registers")) &&
                    !expressions.OfType<HField>().Any(field => ReferenceEquals(field.Field.DeclaringType, f.Type)),
                    change + ": complete carrier must not be reinterpreted through a union field");
            }
            if (change == "class-init-tail")
            {
                Require(expressions.OfType<HCall>().Count(call => ReferenceEquals(call.Method, f.EffectMethod)) == 1 &&
                    body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().Any(),
                    "conditional class-init call and branch must remain present");
                HBlock producerBlock = body.Blocks.Single(b => b.Statements.Contains(snapshot));
                HBlock effectBlock = body.Blocks.Single(b => b.Statements.Any(s => s.Address == 0xA010));
                Require(producerBlock.Id == 0 && effectBlock.Id == 1,
                    "whole-value argument reuse must not move producer or class-init into the tail block");
            }
            Require(native.All(saved => saved.Node.Op == saved.Op && saved.Node.Type == saved.Type &&
                saved.Node.Addr == saved.Addr && saved.Node.In.SequenceEqual(saved.Inputs)),
                change + ": native calls, projections and input identities must remain unchanged");
        }

        Console.WriteLine($"Prepared whole aggregate call-argument checks: {_checks}");
    }
}
