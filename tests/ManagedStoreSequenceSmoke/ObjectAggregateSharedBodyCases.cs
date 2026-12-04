using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using SharedBodyProof = Rewind.Analysis.Recover.ClosedReferenceSharedMethodBodyProof;

internal static partial class ObjectAggregateStoreCases
{
    private static void SharedMethodBodyCases()
    {
        int start = _checks, positive = 0, initial = 0, stale = 0, graphs = 0, hookStale = 0;
        foreach (var f in new[] {
            new SharedBodyFixture(0), new SharedBodyFixture(2),
            new SharedBodyFixture(2, mixed: true),
            new SharedBodyFixture(2, mixed: true, nonGenericByRef: true),
            new SharedBodyFixture(2, classConstraint: true, typeDefObject: true, valueOwner: true) })
        {
            MethodInst[] identities = f.Data.Base.Model.MethodInsts.ToArray();
            Func<bool>? current = f.Capture();
            Check(current != null && current(), "closed concrete descriptor keeps a separate canonical reference body");
            Check(f.Concrete.Address == 0 && f.Representative.Address == 0x2000 &&
                !ReferenceEquals(f.Concrete, f.Representative) &&
                f.Data.Base.Model.MethodInsts.SequenceEqual(identities),
                "proof neither assigns the concrete address nor substitutes the representative identity");
            if (f.Mixed)
            {
                Check(f.Abi.Params.Single(p => p.ArgumentIndex == 2).Position == RegisterModel.Arm64.FirstFloatPosition &&
                    f.Abi.Params.Single(p => p.ArgumentIndex == 3).Position == RegisterModel.Arm64.FirstFloatPosition + 1 &&
                    f.Abi.Params.Single(p => p.ArgumentIndex == 4).Pass == PassKind.IntegerPair &&
                    f.Abi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == 6,
                    "reference sharing preserves independent FP bank, paired value argument and MethodInfo x6");
            }
            positive++;
        }

        void Reject(string why, Action<SharedBodyFixture> change, bool mixed = false)
        {
            var f = new SharedBodyFixture(2, mixed: mixed);
            change(f); Check(f.Capture() == null, "initial shared-body refusal: " + why); initial++;
        }
        Reject("nonzero concrete address cannot borrow another body", f => f.Concrete.Address = 0x2004);
        Reject("wrong representative address", f => f.Representative.Address += 4);
        Reject("representative adjustor thunk", f => f.Representative.AdjustorThunk = 0x2100);
        Reject("concrete adjustor thunk", f => f.Concrete.AdjustorThunk = 0x2100);
        Reject("different MethodDef", f => f.Representative.Method = f.Data.Caller);
        Reject("another concrete class is not the canonical object representative", f => f.Representative.MethodArguments = [f.Data.Base.Host.Sig]);
        Reject("value representative", f => f.Representative.MethodArguments = [f.Data.Base.Int]);
        Reject("concrete value argument", f => f.Concrete.MethodArguments = [f.Data.Type]);
        Reject("open concrete argument", f => f.Concrete.MethodArguments = [f.Data.Base.Model.Sigs.GenericParam(f.Parameter)]);
        Reject("missing concrete argument", f => f.Concrete.MethodArguments = []);
        Reject("extra representative argument", f => f.Representative.MethodArguments = [f.Data.Base.Object, f.Data.Base.Object]);
        Reject("class arguments are outside this bounded contract", f => f.Concrete.ClassArguments = [f.Data.Base.Host.Sig]);
        Reject("two address candidates stay ambiguous", f => f.Data.Base.Model.InstsByAddress[0x2000].Add(f.Representative));
        Reject("ordinary method address collision", f => f.Data.Base.Model.MethodsByAddress[0x2000] = [f.Data.Producer]);
        Reject("missing address index", f => f.Data.Base.Model.InstsByAddress.Remove(0x2000));
        Reject("missing concrete MethodSpec membership", f => f.Data.Base.Model.MethodInsts[0] = f.Representative);
        Reject("wrong MethodSpec index", f => f.Concrete.SpecIndex = 1);
        Reject("missing MethodDef membership", f => f.Data.Base.Model.Methods[1] = f.Data.Caller);
        Reject("missing generic metadata membership", f => f.Data.Base.Model.GenericParams = []);
        Reject("missing parameter metadata membership", f => f.Data.Base.Model.Parameters = []);
        Reject("wrong generic lexical owner", f => f.Parameter.OwnerMethod = f.Data.Caller);
        Reject("generic parameter position", f => f.Parameter.Position = 1);
        Reject("value-type generic constraint", f => f.Parameter.Flags = GenericParam.NotNullableValueTypeConstraint);
        Reject("constructor generic constraint", f => f.Parameter.Flags = GenericParam.DefaultConstructorConstraint);
        Reject("unproved base/interface generic constraint", f => f.Parameter.Constraints = [f.Data.Base.Host.Sig]);
        Reject("instance producer", f => f.Data.Producer.Flags &= unchecked((ushort)~MethodDef.Static));
        Reject("PInvoke producer", f => f.Data.Producer.Flags |= MethodDef.PInvokeImpl);
        Reject("unregistered owner", f => f.Data.Base.Model.Types[f.Data.Base.Host.Index] = f.Data.Base.Token);
        Reject("raw generic parameter from another owner", f => {
            var foreign = new GenericParam { Index = 98, Position = 0, IsMethodParameter = true,
                OwnerMethod = f.Data.Caller };
            f.Data.Producer.Parameters[0].Type = f.Data.Base.Model.Sigs.GenericParam(foreign);
        });
        Reject("changed byref generic argument is not pointer-equivalent reference sharing", f =>
            f.Data.Producer.Parameters[0].Type = f.Data.Base.Model.Sigs.ByRef(f.Data.Base.Model.Sigs.GenericParam(f.Parameter)));
        Reject("wrong parameter position", f => f.Data.Producer.Parameters[0].Position = 1);
        Reject("mutated interned generic signature", f => f.CallbackRaw!.Arguments[0] = f.Data.Base.Int, mixed: true);
        Reject("unknown ABI", f => f.Abi.Known = false);
        Reject("fully shared runtime ABI", f => f.Abi.UsesFullySharedRuntime = true);
        Reject("fully shared return buffer", f => f.Abi.UsesFullySharedReturnBuffer = true);
        Reject("different return bank", f => f.Abi.Return = ReturnKind.FloatAggregate);
        Reject("different return extent", f => f.Abi.ReturnSize = 8);
        Reject("different return count", f => f.Abi.ReturnCount++);
        Reject("different return type", f => f.Abi.ReturnType = f.Data.Base.Long);
        Reject("different return floating annotation", f => f.Abi.ReturnIsDouble = true);
        Reject("GP position changed", f => f.ChangeArgument(0, p => p with { Position = p.Position + 1 }));
        Reject("GP width changed", f => f.ChangeArgument(0, p => p with { Size = 4 }));
        Reject("GP bank changed", f => f.ChangeArgument(0, p => p with { Pass = PassKind.Float }));
        Reject("GP count changed", f => f.ChangeArgument(0, p => p with { Count = 2 }));
        Reject("argument index changed", f => f.ChangeArgument(0, p => p with { ArgumentIndex = 1 }));
        Reject("argument role changed", f => f.ChangeArgument(0, p => p with { Role = ParamRole.This }));
        Reject("reference argument annotation differs", f => f.ChangeArgument(0, p => p with { Type = f.Data.Base.Object }));
        Reject("FP bank changed", f => f.ChangeArgument(2, p => p with { Position = 0 }), mixed: true);
        Reject("double width annotation changed", f => f.ChangeArgument(3, p => p with { IsDouble = false }), mixed: true);
        Reject("paired value argument width changed", f => f.ChangeArgument(4, p => p with { Size = 8 }), mixed: true);
        Reject("MethodInfo placed on stack", f => {
            int at = f.Abi.Params.FindIndex(p => p.Role == ParamRole.MethodInfo);
            f.Abi.Params[at] = f.Abi.Params[at] with { Position = RegisterModel.Arm64.FirstStackPosition };
        });
        Reject("duplicate MethodInfo operand", f => f.Abi.Params.Add(f.Abi.Params[^1]));

        // Recompute the selected ABI after installing each illegal signature: these
        // must fail signature legality, not merely the stale selected-ABI equality gate.
        void RejectSignature(string why, Action<SharedBodyFixture> change)
        {
            var f = new SharedBodyFixture(2, mixed: true); change(f);
            MethodAbi currentAbi = new Aapcs64Abi(f.Data.Base.Model, f.Layouts)
                .For(f.Data.Producer, [], f.Concrete.MethodArguments);
            Check(f.Capture(currentAbi) == null, "illegal closed signature refused with fresh ABI: " + why);
            initial++;
        }
        RejectSignature("byref as generic argument", f =>
            f.Data.Producer.Parameters[1].Type = f.Data.Base.Model.Sigs.GenericInst(f.CallbackRaw!.Definition,
                [f.Data.Base.Model.Sigs.GenericParam(f.Parameter), f.Data.Base.Model.Sigs.ByRef(f.Data.Base.Int)]));
        RejectSignature("byref as array element", f =>
            f.Data.Producer.Parameters[1].Type = f.Data.Base.Model.Sigs.SzArray(f.Data.Base.Model.Sigs.ByRef(f.Data.Base.Int)));
        RejectSignature("nested byref", f =>
            f.Data.Producer.Parameters[1].Type = f.Data.Base.Model.Sigs.ByRef(f.Data.Base.Model.Sigs.ByRef(f.Data.Base.Int)));

        void Invalidate(string why, Action<SharedBodyFixture> change, bool mixed = false)
        {
            var f = new SharedBodyFixture(2, mixed: mixed);
            Func<bool>? current = f.Capture();
            Check(current != null && current(), "shared-body staleness setup: " + why);
            change(f); Check(!current!(), "shared-body witness rejects stale " + why); stale++;
        }
        Invalidate("concrete argument", f => f.Concrete.MethodArguments[0] = f.Data.Base.Object);
        Invalidate("representative argument", f => f.Representative.MethodArguments[0] = f.Data.Base.Host.Sig);
        Invalidate("concrete body address", f => f.Concrete.Address = 0x2000);
        Invalidate("representative body address", f => f.Representative.Address += 4);
        Invalidate("representative invoker", f => f.Representative.InvokerIndex++);
        Invalidate("concrete invoker", f => f.Concrete.InvokerIndex++);
        Invalidate("representative identity", f => f.Data.Base.Model.InstsByAddress[0x2000][0] = f.Concrete);
        Invalidate("address index list", f => f.Data.Base.Model.InstsByAddress[0x2000] = [f.Representative]);
        Invalidate("model MethodSpec array", f => f.Data.Base.Model.MethodInsts = f.Data.Base.Model.MethodInsts.ToArray());
        Invalidate("model MethodDef array", f => f.Data.Base.Model.Methods = f.Data.Base.Model.Methods.ToArray());
        Invalidate("model type array", f => f.Data.Base.Model.Types = f.Data.Base.Model.Types.ToArray());
        Invalidate("model parameter array", f => f.Data.Base.Model.Parameters = f.Data.Base.Model.Parameters.ToArray());
        Invalidate("model generic array", f => f.Data.Base.Model.GenericParams = f.Data.Base.Model.GenericParams.ToArray());
        Invalidate("concrete reference classification", f => f.Data.Base.Host.IsValueType = true);
        Invalidate("canonical object metadata", f => f.Data.Base.Model.FindType("System.Object")!.Flags |= Rewind.Model.TypeDef.Interface);
        Invalidate("generic constraint", f => f.Parameter.Constraints = [f.Data.Base.Object]);
        Invalidate("generic flags", f => f.Parameter.Flags = GenericParam.ReferenceTypeConstraint);
        Invalidate("method signature", f => f.Data.Producer.Parameters[0].Type = f.Data.Base.Object);
        Invalidate("method flags", f => f.Data.Producer.Flags |= MethodDef.Virtual);
        Invalidate("method implementation flags", f => f.Data.Producer.ImplFlags++);
        Invalidate("parameter metadata token", f => f.Data.Producer.Parameters[0].Token++);
        Invalidate("return layout metadata", f => f.Data.Reference.Offset += 8);
        Invalidate("selected ABI", f => f.ChangeArgument(0, p => p with { Position = 2 }));
        Invalidate("nested reference signature", f => f.CallbackRaw!.Arguments[0] = f.Data.Base.Int, mixed: true);

        foreach (var f in new[] { new GraphFixture(0, generic: true),
            new GraphFixture(2, generic: true), new GraphFixture(2, generic: true, highFirst: false),
            new GraphFixture(2, generic: true, localOwner: true) })
        {
            ConfigureSharedBody(f.Data);
            HMethod body = BuildSharedGraph(f, out _); CheckGraph(f, body, true); graphs++;
        }
        foreach (bool wrongAddress in new[] { false, true })
        {
            var f = new GraphFixture(2, generic: true);
            MethodInst representative = ConfigureSharedBody(f.Data);
            if (wrongAddress) f.Data.Instance!.Address = 0x2004;
            else representative.MethodArguments = [f.Data.Base.Host.Sig];
            CheckGraph(f, BuildSharedGraph(f, out _), false); graphs++; initial++;
        }

        // Obtain the actual builder SourceMethod closure, after the real helper hook
        // has accepted. Verify its concrete descriptor/operand binding, not a fake bool.
        foreach (string mutation in new[] { "slot", "dead", "call-operand", "physical-slot", "call-target", "hir-type-argument", "indirect", "intrinsic", "noreturn", "producer-dead", "argument-operand" })
        {
            var f = new GraphFixture(2, generic: true); ConfigureSharedBody(f.Data);
            HMethod body = BuildSharedGraph(f, out HirBuilder builder); CheckGraph(f, body, true);
            Node producer = f.Function.Blocks.SelectMany(b => b.Nodes)
                .Single(n => n.Op == Op.Call && n.Addr == f.ProducerPc);
            HCall? invocation = null;
            foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
                FinallyFolding.Visit(statement, e => {
                    if (e is HCall call && ReferenceEquals(call.Method, f.Data.Producer)) invocation = call;
                });
            Check(invocation != null, "source-method closure uses the retained producer HCall");
            object?[] args = [producer, invocation, builder.ChosenCalls[producer].Abi, null];
            bool captured = (bool)typeof(HirBuilder).GetMethod("ObjectAggregateSourceMethod", Private)!.Invoke(builder, args)!;
            Func<bool>? current = args[3] as Func<bool>;
            Check(captured && current != null && current(), "actual source-method closure setup");
            Node descriptor = producer.In[1];
            switch (mutation)
            {
                case "slot": descriptor.Imm += 8; break;
                case "dead": descriptor.Dead = true; break;
                case "call-operand": producer.In[1] = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = descriptor.Imm }; break;
                case "physical-slot":
                    ((CallInfo)producer.Aux!).Slots[1] = new ArgSlot(ArgSlotKind.IntReg, 2); break;
                case "call-target": ((CallInfo)producer.Aux!).Target += 4; break;
                case "hir-type-argument": invocation!.MethodArguments = [f.Data.Base.Object]; break;
                case "indirect": ((CallInfo)producer.Aux!).Indirect = true; break;
                case "intrinsic": ((CallInfo)producer.Aux!).Intrinsic = "changed"; break;
                case "noreturn": ((CallInfo)producer.Aux!).NoReturn = true; break;
                case "producer-dead": producer.Dead = true; break;
                case "argument-operand": producer.In[0] = new Node { Op = Op.Const, Type = VT.I64, Imm = 0 }; break;
            }
            Check(!current!(), "actual source-method closure rejects changed " + mutation); hookStale++; graphs++;
        }

        _positive += positive; _negative += initial + stale + hookStale; _graphs += graphs;
        Console.WriteLine($"OBJECT_SHARED_BODY_PASS positive={positive} initial_refusals={initial} stale={stale} hook_stale={hookStale} graphs={graphs} checks={_checks - start}");
    }

    private static MethodInst ConfigureSharedBody(Data data)
    {
        Il2CppModel model = data.Base.Model; MethodInst concrete = data.Instance!;
        concrete.Address = 0; concrete.MethodArguments = [data.Base.Host.Sig];
        data.Producer.Parameters[0].Type = model.Sigs.GenericParam(data.Producer.GenericParameters[0]);
        data.Caller.Parameters[0].Type = data.Base.Host.Sig;
        var representative = new MethodInst { Method = data.Producer, SpecIndex = 1,
            Address = 0x2000, MethodArguments = [data.Base.Object] };
        model.MethodInsts = [concrete, representative];
        model.InstsByAddress[0x2000] = [representative];
        GenericParam parameter = data.Producer.GenericParameters[0];
        model.GenericParams = new GenericParam[parameter.Index + 1]; model.GenericParams[parameter.Index] = parameter;
        RegisterSharedParameters(data);
        return representative;
    }

    private static void RegisterSharedParameters(Data data)
    {
        ParamDef[] all = [.. data.Producer.Parameters, .. data.Caller.Parameters];
        for (int i = 0; i < all.Length; i++) all[i].Index = i;
        data.Base.Model.Parameters = all;
    }

    private static HMethod BuildSharedGraph(GraphFixture fixture, out HirBuilder builder)
    {
        var analysis = new ProgramAnalysis(fixture.Data.Base.Model, fixture.Analysis.Helpers);
        builder = new HirBuilder(analysis, new LiftedMethod { Method = fixture.Data.Caller,
            Abi = analysis.Abi.For(fixture.Data.Caller, [], []), Function = fixture.Function,
            Normalization = new NormalizeResult() });
        return builder.Build();
    }

    private sealed class SharedBodyFixture
    {
        internal readonly Data Data;
        internal readonly MethodInst Representative;
        internal readonly LayoutCalculator Layouts;
        internal readonly MethodAbi Abi;
        internal readonly bool Mixed;
        internal readonly GenericInstSig? CallbackRaw;
        internal MethodInst Concrete => Data.Instance!;
        internal GenericParam Parameter => Data.Producer.GenericParameters[0];
        internal SharedBodyFixture(int kind, bool mixed = false, bool classConstraint = false,
            bool typeDefObject = false, bool valueOwner = false, bool nonGenericByRef = false)
        {
            Data = new(kind, generic: true); Mixed = mixed;
            Representative = ConfigureSharedBody(Data);
            Il2CppModel model = Data.Base.Model;
            if (classConstraint) Parameter.Flags = GenericParam.ReferenceTypeConstraint;
            if (typeDefObject) Representative.MethodArguments = [model.FindType("System.Object")!.Sig];
            if (valueOwner)
            {
                Data.Producer.DeclaringType = Data.Base.Token;
                Data.Base.Token.Methods = [Data.Producer]; Data.Base.Host.Methods = [Data.Caller];
            }
            if (mixed)
            {
                var callback = new Rewind.Model.TypeDef { Index = model.Types.Length,
                    Namespace = "SingleReferenceFixture", Name = "Callback" + (char)96 + "2", Assembly = Data.Base.Host.Assembly,
                    Flags = 1, BaseType = model.FindType("System.Object")!.Sig };
                callback.Sig = model.Sigs.TypeDef(callback);
                var a = new GenericParam { Index = 95, Position = 0, Name = "T", OwnerType = callback };
                var b = new GenericParam { Index = 96, Position = 1, Name = "TValue", OwnerType = callback };
                callback.GenericParameters = [a, b];
                model.Types = [.. model.Types, callback];
                model.GenericParams = [.. model.GenericParams, a, b];
                TypeSig single = model.Sigs.Primitive(Il2CppTypeEnum.R4), wide = model.Sigs.Primitive(Il2CppTypeEnum.R8);
                GenericInstSig callbackRaw = model.Sigs.GenericInst(callback, [model.Sigs.GenericParam(Parameter), single]);
                CallbackRaw = callbackRaw;
                TypeSig[] parameterTypes = [model.Sigs.GenericParam(Parameter), callbackRaw, single, wide,
                    Data.Type, Data.Base.Int, model.Sigs.Primitive(Il2CppTypeEnum.Boolean)];
                Data.Producer.Parameters = parameterTypes
                    .Select((type, i) => new ParamDef { Position = i, Name = "p" + i, Type = type }).ToArray();
                RegisterSharedParameters(Data);
            }
            if (nonGenericByRef) Data.Producer.Parameters[1].Type = model.Sigs.ByRef(Data.Base.Int);
            Layouts = new(model);
            Abi = new Aapcs64Abi(model, Layouts).For(Data.Producer, [], Concrete.MethodArguments);
        }
        internal Func<bool>? Capture(MethodAbi? selectedAbi = null) => SharedBodyProof.Capture(Data.Base.Model, Layouts,
            Data.Producer, Concrete, 0x2000, selectedAbi ?? Abi);
        internal void ChangeArgument(int argument, Func<AbiParam, AbiParam> change)
        {
            int index = Abi.Params.FindIndex(p => p.Role == ParamRole.Argument && p.ArgumentIndex == argument);
            Abi.Params[index] = change(Abi.Params[index]);
        }
    }
}
