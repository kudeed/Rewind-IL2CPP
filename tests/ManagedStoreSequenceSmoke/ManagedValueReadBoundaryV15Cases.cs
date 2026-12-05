using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ManagedValueReadBoundaryV15Cases
{
    private static int _checks;
    private static void Check(bool value, string why)
    { if (!value) throw new InvalidOperationException(why); _checks++; }

    private sealed class Fixture
    {
        internal readonly SigFactory Sigs = new();
        internal readonly TypeDef Source, Value, Wrapper, Status;
        internal readonly FieldDef Task, SourceField, TokenField;
        internal readonly MethodDef InterfaceStatus, InterfaceResult, Completed, Result, ValueStatus;
        internal readonly HMethod Body;
        internal readonly HBlock Entry, Empty, Used;
        internal readonly HVar SourceLocal;
        internal readonly ManagedValueReadBoundaryProof.Kind Kind;
        internal Fixture(ManagedValueReadBoundaryProof.Kind kind)
        {
            Kind = kind; var assembly = new AssemblyModel { Name = "OriginalPublicReadContracts" };
            Source = new TypeDef { Name = "Source", Index = 1, Flags = 161, Assembly = assembly };
            Value = new TypeDef { Name = "Value", Index = 2, Flags = TypeDef.BeforeFieldInit | 257, IsValueType = true, Assembly = assembly };
            Wrapper = new TypeDef { Name = "Wrapper", Index = 3, Flags = TypeDef.BeforeFieldInit | 257, IsValueType = true, Assembly = assembly };
            Status = new TypeDef { Name = "Status", Index = 4, Flags = 257, IsValueType = true, IsEnum = true, Assembly = assembly,
                EnumUnderlyingType = Sigs.Primitive(Il2CppTypeEnum.I4) };
            foreach (TypeDef t in new[] { Source, Value, Wrapper, Status }) t.Sig = Sigs.TypeDef(t);
            Task = new FieldDef { Name = "value", DeclaringType = Wrapper, Type = Value.Sig, Attrs = 33 };
            SourceField = new FieldDef { Name = "source", DeclaringType = Value, Type = Source.Sig, Attrs = 33 };
            TokenField = new FieldDef { Name = "token", DeclaringType = Value, Type = Sigs.Primitive(Il2CppTypeEnum.I2), Attrs = 33 };
            Value.Fields = [SourceField, TokenField]; Wrapper.Fields = [Task];
            MethodDef M(string name, TypeDef owner, TypeSig returned, ushort flags, bool argument = false) => new()
            {
                Name = name, DeclaringType = owner, ReturnType = returned, Flags = flags, Slot = flags == 1478 ? (ushort)0 : ushort.MaxValue,
                Parameters = argument ? [new ParamDef { Type = TokenField.Type, Position = 0 }] : []
            };
            InterfaceStatus = M("Status", Source, Status.Sig, 1478, true);
            InterfaceResult = M("Result", Source, Sigs.Primitive(Il2CppTypeEnum.Void), 1478, true);
            Completed = M("get_Completed", Wrapper, Sigs.Primitive(Il2CppTypeEnum.Boolean), 2182);
            Result = M("Result", Wrapper, Sigs.Primitive(Il2CppTypeEnum.Void), 134);
            ValueStatus = M("get_Status", Value, Status.Sig, 2182);
            Source.Methods = [InterfaceStatus, InterfaceResult]; Wrapper.Methods = [Completed, Result]; Value.Methods = [ValueStatus];
            Wrapper.Properties = [new PropertyDef { DeclaringType = Wrapper, Getter = Completed }];
            Value.Properties = [new PropertyDef { DeclaringType = Value, Getter = ValueStatus }];
            MethodDef method = kind == ManagedValueReadBoundaryProof.Kind.Status ? ValueStatus :
                kind == ManagedValueReadBoundaryProof.Kind.IsCompleted ? Completed : Result;
            Body = new HMethod { Method = method };
            SourceLocal = Body.NewLocal(Source.Sig);
            Entry = new HBlock { Id = 0 }; Empty = new HBlock { Id = 1 }; Used = new HBlock { Id = 2 };
            Body.Blocks.AddRange([Entry, Empty, Used]);
            Entry.Statements.Add(new HAssign(new HLocal(SourceLocal), Read(SourceField)));
            Entry.Statements.Add(new HBranch(new HCompare(HCompareOp.Eq, new HLocal(SourceLocal),
                new HConst(null, Source.Sig)), Empty, Used));
            Empty.Statements.Add(new HReturn(kind == ManagedValueReadBoundaryProof.Kind.GetResult ? null :
                new HConst(1, method.ReturnType)));
            HCall call = Call(kind == ManagedValueReadBoundaryProof.Kind.GetResult ? InterfaceResult : InterfaceStatus);
            if (kind == ManagedValueReadBoundaryProof.Kind.GetResult)
            {
                Used.Statements.Add(new HEval(call)); Used.Statements.Add(new HReturn(null));
            }
            else Used.Statements.Add(new HReturn(kind == ManagedValueReadBoundaryProof.Kind.Status ? call :
                new HCompare(HCompareOp.Ne, call, new HConst(0, Status.Sig)) { Type = Completed.ReturnType }));
        }
        internal HField Read(FieldDef field)
        {
            HExpr self = new HArg(-1) { Type = Kind == ManagedValueReadBoundaryProof.Kind.Status ? Value.Sig : Wrapper.Sig };
            if (Kind != ManagedValueReadBoundaryProof.Kind.Status) self = new HField { Field = Task, Object = self, Type = Value.Sig };
            return new HField { Field = field, Object = self, Type = field.Type };
        }
        internal HCall Call(MethodDef method) => new() { Method = method, This = new HLocal(SourceLocal),
            Arguments = [Read(TokenField)], Virtual = true, Type = method.ReturnType };
        internal bool Match() => ManagedValueReadBoundaryProof.Match(Body,
            Kind == ManagedValueReadBoundaryProof.Kind.Status ? null : Task, SourceField, TokenField, Kind, out _);
    }

    private static void CompletePaths()
    {
        foreach (ManagedValueReadBoundaryProof.Kind kind in Enum.GetValues<ManagedValueReadBoundaryProof.Kind>())
        {
            Check(new Fixture(kind).Match(), "entire original readonly null/value paths " + kind);
            void Reject(string why, Action<Fixture> change)
            { var f = new Fixture(kind); change(f); Check(!f.Match(), why + " " + kind); }
            Reject("diagnostic-free status is not enough when null result changes",
                f => f.Empty.Statements[0] = new HReturn(new HConst(0, f.Body.Method.ReturnType)));
            Reject("unidentified native effect remains a refusal",
                f => f.Body.UnidentifiedNativeCalls.Add(new NativeCallObservation(1, 2, false, false)));
            Reject("extra retained opaque statement cannot disappear",
                f => f.Entry.Statements.Insert(0, new HEval(new HOpaque("original effect"))));
            Reject("private field store cannot be mistaken for a readonly boundary",
                f => f.Entry.Statements.Insert(0, new HAssign(f.Read(f.TokenField), new HConst((short)4, f.TokenField.Type))));
            Reject("callee local must be registered in the original typed body", f => f.Body.Locals.Remove(f.SourceLocal));
            Reject("authoritative local type cannot be replaced by a matching expression annotation",
                f => f.SourceLocal.Type = f.TokenField.Type);
            Reject("duplicate source read is not silently removed",
                f => f.Entry.Statements.Insert(0, new HAssign(new HLocal(f.Body.NewLocal(f.Source.Sig)), f.Read(f.SourceField))));
            Reject("unreachable extra body is outside the complete-function proof",
                f => f.Body.Blocks.Add(new HBlock { Id = 9, Statements = [new HReturn(null)] }));
            Reject("callee native EH may not be flattened",
                f => f.Body.TryRegions.Add(0, new HTryRegion { Index = 0, Entry = f.Entry, HandlerEntry = f.Empty }));
            Reject("callee scoped block requires a complete EH proof", f => f.Used.Scope = 0);
            Reject("loop is not a finite accessor path", f => f.Used.Statements[^1] = new HJump(f.Entry));
            Reject("source-null condition may not test an unrelated variable",
                f => ((HCompare)((HBranch)f.Entry.Statements[^1]).Condition).Left = new HLocal(f.Body.NewLocal(f.Source.Sig)));
            Reject("interface method access/abstract identity is part of the contract", f =>
            {
                MethodDef m = kind == ManagedValueReadBoundaryProof.Kind.GetResult ? f.InterfaceResult : f.InterfaceStatus;
                m.Flags = 225;
            });
            Reject("different physical token type is not accepted", f =>
            {
                MethodDef m = kind == ManagedValueReadBoundaryProof.Kind.GetResult ? f.InterfaceResult : f.InterfaceStatus;
                m.Parameters[0].Type = f.Sigs.Primitive(Il2CppTypeEnum.I4);
            });
        }
        var completed = new Fixture(ManagedValueReadBoundaryProof.Kind.IsCompleted);
        ((HCompare)((HReturn)completed.Used.Statements[0]).Value!).Op = HCompareOp.Eq;
        Check(!completed.Match(), "completed must mean nonzero status, including fault/cancellation");
        var sourceChanged = new Fixture(ManagedValueReadBoundaryProof.Kind.Status);
        ((HCall)((HReturn)sourceChanged.Used.Statements[0]).Value!).Virtual = false;
        Check(!sourceChanged.Match(), "interface dispatch may not become a nonvirtual call");
        var generic = new Fixture(ManagedValueReadBoundaryProof.Kind.GetResult);
        ((HCall)((HEval)generic.Used.Statements[0]).Expression).MethodArguments = [generic.Value.Sig];
        Check(!generic.Match(), "a generic call is not the original closed short-token dispatch");
        var duplicate = new Fixture(ManagedValueReadBoundaryProof.Kind.GetResult);
        duplicate.Used.Statements.Insert(0, new HEval(duplicate.Call(duplicate.InterfaceResult)));
        Check(!duplicate.Match(), "GetResult must happen exactly once");
        var resultToken = new Fixture(ManagedValueReadBoundaryProof.Kind.GetResult);
        ((HCall)((HEval)resultToken.Used.Statements[0]).Expression).Arguments[0] =
            new HConst((short)0, resultToken.TokenField.Type);
        Check(!resultToken.Match(), "the original token cannot be replaced by a constant");
    }

    private static void CallerCfg()
    {
        (HMethod Method, HBlock Guard, HBlock Call, HBlock Join) Make()
        {
            var guard = new HBlock { Id = 0 }; var call = new HBlock { Id = 1 }; var join = new HBlock { Id = 2 };
            guard.Statements.Add(new HBranch(new HConst(true, null), join, call)); call.Statements.Add(new HJump(join));
            join.Statements.Add(new HReturn(null)); var method = new HMethod(); method.Blocks.AddRange([guard, call, join]);
            return (method, guard, call, join);
        }
        var plain = Make();
        Check(ManagedValueReadBoundary.SingleEntrySameScope(plain.Method, plain.Guard, plain.Call),
            "complete guarded call block has one incoming edge");
        var external = Make(); external.Join.Statements[0] = new HJump(external.Call);
        Check(!ManagedValueReadBoundary.SingleEntrySameScope(external.Method, external.Guard, external.Call),
            "external entry would run the public call without its original guard");
        var crossed = Make(); crossed.Call.Scope = 0;
        Check(!ManagedValueReadBoundary.SingleEntrySameScope(crossed.Method, crossed.Guard, crossed.Call),
            "move across EH scope changes the caught exception");
        var handler = Make(); handler.Method.TryRegions.Add(0, new HTryRegion
            { Index = 0, Entry = handler.Guard, HandlerEntry = handler.Call });
        Check(!ManagedValueReadBoundary.SingleEntrySameScope(handler.Method, handler.Guard, handler.Call),
            "handler entry cannot be deleted as a normal guarded block");
        var badScope = Make(); badScope.Guard.Scope = badScope.Call.Scope = 0;
        Check(!ManagedValueReadBoundary.SingleEntrySameScope(badScope.Method, badScope.Guard, badScope.Call),
            "a missing EH region is not evidence that scopes match");
        var valid = Make(); valid.Guard.Scope = valid.Call.Scope = 0;
        var caught = new HBlock { Id = 3, Scope = 1, Statements = [new HReturn(null)] }; valid.Method.Blocks.Add(caught);
        valid.Method.TryRegions.Add(0, new HTryRegion { Index = 0, Entry = valid.Guard, HandlerEntry = caught });
        Check(ManagedValueReadBoundary.SingleEntrySameScope(valid.Method, valid.Guard, valid.Call),
            "one original try scope keeps the public call and its exception handler");
        var cycle = Make(); cycle.Guard.Scope = cycle.Call.Scope = 0;
        cycle.Method.TryRegions.Add(0, new HTryRegion { Index = 0, Outer = 0, Entry = cycle.Guard, HandlerEntry = cycle.Join });
        Check(!ManagedValueReadBoundary.SingleEntrySameScope(cycle.Method, cycle.Guard, cycle.Call),
            "cyclic scope metadata is refused");
    }

    private static void FinalForwarder()
    {
        var f = new Fixture(ManagedValueReadBoundaryProof.Kind.GetResult);
        HMethod Make()
        {
            HCall call = new() { Method = f.InterfaceResult, This = new HArg(-1) { Type = f.Source.Sig },
                Arguments = [new HArg(0) { Type = f.TokenField.Type }], Virtual = true, Type = f.InterfaceResult.ReturnType };
            return new HMethod { Blocks = [new HBlock { Id = 0, Statements = [new HEval(call), new HReturn(null)] }] };
        }
        bool Match(HMethod body) => ManagedValueReadBoundaryProof.MatchFinalForwarder(body,
            f.InterfaceResult, f.Source.Sig, f.TokenField.Type);
        Check(Match(Make()), "complete exact this/short public forwarder body");
        var zero = Make(); ((HCall)((HEval)zero.Blocks[0].Statements[0]).Expression).Arguments[0] = new HConst((short)0, f.TokenField.Type);
        Check(!Match(zero), "forwarder cannot replace the caller token");
        var extra = Make(); extra.Blocks[0].Statements.Insert(0, new HEval(new HOpaque("effect")));
        Check(!Match(extra), "forwarder effect is not ignored");
        var twice = Make(); twice.Blocks[0].Statements.Insert(0, twice.Blocks[0].Statements[0]);
        Check(!Match(twice), "forwarder invokes the interface exactly once");
        var foreign = Make(); ((HCall)((HEval)foreign.Blocks[0].Statements[0]).Expression).Method = f.InterfaceStatus;
        Check(!Match(foreign), "same signature/name is not dispatch method identity");
        var handler = Make(); handler.TryRegions.Add(0, new HTryRegion());
        Check(!Match(handler), "private default implementation with EH stays intact");
    }

    private static void PhysicalAbi()
    {
        var f = new Fixture(ManagedValueReadBoundaryProof.Kind.IsCompleted);
        foreach (MethodDef method in new[] { f.Completed, f.Result, f.ValueStatus, f.InterfaceStatus, f.InterfaceResult })
        {
            MethodAbi Make()
            {
                int size = method.ReturnType.IsVoid ? 0 : ReferenceEquals(method.ReturnType, f.Status.Sig) ? 4 : 1;
                MethodAbi abi = new() { Known = true, Return = size == 0 ? ReturnKind.Void : ReturnKind.Integer,
                    ReturnType = method.ReturnType, ReturnSize = size, ReturnCount = 1 };
                abi.Params.Add(new(ParamRole.This, -1, method.DeclaringType.Sig, PassKind.Integer, 0, false, 8));
                if (method.Parameters.Length != 0)
                    abi.Params.Add(new(ParamRole.Argument, 0, f.TokenField.Type, PassKind.Integer, 1, false, 2));
                abi.Params.Add(new(ParamRole.MethodInfo, -1, null, PassKind.Integer, method.Parameters.Length + 1, false, 8));
                return abi;
            }
            bool Match(MethodAbi abi) => ManagedValueReadBoundary.ReaderAbi(abi, method, RegisterModel.Arm64);
            Check(Match(Make()), "complete original ARM64 receiver/token/metadata/return bank " + method.Name);
            var result = Make(); result.ReturnCount = 2; Check(!Match(result), "extra return lane refused " + method.Name);
            var hidden = Make(); hidden.Params[^1] = hidden.Params[^1] with { Position = 6 };
            Check(!Match(hidden), "hidden metadata register cannot be guessed " + method.Name);
            var shared = Make(); shared.UsesFullySharedRuntime = true;
            Check(!Match(shared), "fully-shared generic runtime context is outside closed original proof " + method.Name);
        }
    }

    internal static void Run()
    {
        CompletePaths(); CallerCfg(); FinalForwarder(); PhysicalAbi();
        Console.WriteLine("managed readonly public read boundary focused: " + _checks + " checks");
    }
}
