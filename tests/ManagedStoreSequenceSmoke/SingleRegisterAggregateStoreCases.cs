using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using ModelType = Rewind.Model.TypeDef;
using Proof = Rewind.Analysis.Recover.ManagedSingleRegisterAggregateStoreBarrierProof;

internal static class SingleRegisterAggregateStoreCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(Fixture f, string label)
        {
            HStmt[] hir = f.Hir.Statements.ToArray(); Node[] native = f.Block.Nodes.ToArray();
            Proof.Witness? proof = f.Record();
            Check(proof != null && f.Match(proof), label);
            Check(hir.SequenceEqual(f.Hir.Statements) && native.SequenceEqual(f.Block.Nodes),
                label + " preserves original HCall, store and order");
            _positive++;
        }
        void Reject(string label, Action<Fixture> mutate)
        {
            var f = new Fixture(); Proof.Witness? proof = f.Record();
            Check(proof != null, "valid setup for " + label);
            mutate(f); Check(!f.Match(proof!), label); _negative++;
        }
        Accept(new Fixture(), "ordinary static call returns one complete reference aggregate");
        Accept(new Fixture(instance: true), "instance getter remains the original call expression");
        Accept(new Fixture(nested: true), "nested ordinary 8B wrapper covers exactly the same reference leaf");
        Accept(new Fixture(genericArgument: true), "closed generic reference argument retains its original signature");
        var tail = new Fixture(voidCaller: true); tail.Mark.Op = Op.TailCall;
        Accept(tail, "void tail marker with no physical return consumers");

        Reject("unknown chosen-method or semantic binding", f => f.Bound = false);
        Reject("wrong machine ABI", f => f.Function.Regs = RegisterModel.Win64);
        Reject("this native parameter replaced", f => f.Function.Params[0] = new Node { Op = Op.Param, Type = VT.I64 });
        Reject("this HArg identity replaced", f => f.Target.Object = new HArg(-1) { Type = f.Data.State.Sig });
        Reject("this HArg index changed", f => f.Owner.Index = 0);
        Reject("this HArg annotation changed", f => f.Owner.Type = f.Data.Host.Sig);
        Reject("caller staticness changed", f => f.Caller.Flags |= MethodDef.Static);
        Reject("caller declaring owner changed", f => f.Caller.DeclaringType = f.Data.Host);
        Reject("caller ABI unknown", f => f.CallerAbi.Known = false);
        Reject("caller fully shared runtime", f => f.CallerAbi.UsesFullySharedRuntime = true);
        Reject("caller this ABI position changed", f => f.CallerAbi.Params[0] = f.CallerAbi.Params[0] with { Position = 1 });
        Reject("caller this ABI type changed", f => f.CallerAbi.Params[0] = f.CallerAbi.Params[0] with { Type = f.Data.Host.Sig });
        Reject("caller parameter declaration changed", f => f.Caller.Parameters[0].Type = f.Data.Long);
        Reject("source ABI unknown", f => f.SourceAbi.Known = false);
        Reject("ordinary integer cannot stand for aggregate return", f => f.SourceAbi.Return = ReturnKind.Integer);
        Reject("register pair is a separate proof", f => f.SourceAbi.Return = ReturnKind.StructInRegisterPair);
        Reject("narrow return size", f => f.SourceAbi.ReturnSize = 4);
        Reject("wide return size", f => f.SourceAbi.ReturnSize = 16);
        Reject("multiple return lanes", f => f.SourceAbi.ReturnCount = 2);
        Reject("floating return marker", f => f.SourceAbi.ReturnIsDouble = true);
        Reject("fully shared return runtime", f => f.SourceAbi.UsesFullySharedRuntime = true);
        Reject("fully shared return buffer", f => f.SourceAbi.UsesFullySharedReturnBuffer = true);
        Reject("hidden return buffer", f => f.SourceAbi.Params.Add(new(ParamRole.ReturnBuffer, -1, f.Data.Token.Sig, PassKind.Integer, 8, false, 8)));
        Reject("source ABI type changed", f => f.SourceAbi.ReturnType = f.Data.Wrapper.Sig);
        Reject("source method return declaration changed", f => f.SourceMethod.ReturnType = f.Data.Wrapper.Sig);
        Reject("source method parameter type changed", f => f.SourceMethod.Parameters[0].Type = f.Data.Long);
        Reject("source method parameter position changed", f => f.SourceMethod.Parameters[0].Position = 1);
        Reject("source method declaring type changed", f => f.SourceMethod.DeclaringType = f.Data.State);
        Reject("source method becomes virtual", f => f.SourceMethod.Flags |= MethodDef.Virtual);
        Reject("source method address changed", f => f.SourceMethod.Address += 4);
        Reject("source call is indirect", f => ((CallInfo)f.Producer.Aux!).Indirect = true);
        Reject("source call intrinsic", f => ((CallInfo)f.Producer.Aux!).Intrinsic = "unknown");
        Reject("source call noreturn", f => ((CallInfo)f.Producer.Aux!).NoReturn = true);
        Reject("source native target changed", f => ((CallInfo)f.Producer.Aux!).Target += 4);
        Reject("duplicate native input slots", f => ((CallInfo)f.Producer.Aux!).Slots[1] = ((CallInfo)f.Producer.Aux!).Slots[0]);
        Reject("source native argument changed", f => f.Producer.In[0] = f.Constant(0));
        Reject("source native call removed", f => f.Block.Nodes.Remove(f.Producer));
        Reject("source native call is tail", f => f.Producer.Op = Op.TailCall);
        Reject("source physical result is narrow", f => f.Projection.Type = VT.I32);
        Reject("wrong physical source lane", f => f.Projection.Imm = CallResult.IntReturn2);
        Reject("wrong physical source producer", f => f.Projection.In[0] = new Node { Op = Op.Call, Type = VT.None });
        Reject("truncated source projection", f =>
        {
            var narrowed = new Node { Op = Op.Trunc, Type = VT.I32, In = [f.Projection] };
            f.BeforeStore(narrowed); f.Store.In[1] = narrowed;
        });
        Reject("source projection removed", f => f.Block.Nodes.Remove(f.Projection));
        Reject("duplicate source SSA consumer", f => f.Other.Nodes.Add(new Node { Op = Op.Add, Type = VT.I64, Block = f.Other, In = [f.Projection, f.Constant(0)] }));
        Reject("source SSA consumer hidden in phi", f => f.Other.Phis.Add(new Node { Op = Op.Phi, Type = VT.I64, Block = f.Other, In = [f.Projection] }));
        Reject("store removed", f => f.Block.Nodes.Remove(f.Store));
        Reject("store dead", f => f.Store.Dead = true);
        Reject("store atomic auxiliary", f => f.Store.Aux = "atomic");
        Reject("store value truncated or replaced", f => f.Store.In[1] = f.Constant(0));
        Reject("store wrong destination field", f => f.Store.In[0] = f.At(32));
        Reject("store different this SSA root", f => f.Store.In[0] = new Node { Op = Op.Add, Type = VT.I64, In = [f.Argument, f.Constant(24)] });
        Reject("store changed original PC", f => f.Store.Addr += 4);
        Reject("HIR assignment changed original PC", f => f.Assignment.Address += 4);
        Reject("HIR assignment removed", f => f.Hir.Statements.Clear());
        Reject("HIR target replaced", f => f.Assignment.Target = new HField { Object = f.Owner, Field = f.Target.Field, Type = f.Target.Type });
        Reject("HIR source replaced by default", f => f.Assignment.Value = new HTypeExpr(HTypeOp.Default, f.Data.Token.Sig, null) { Type = f.Data.Token.Sig });
        Reject("HIR target type changed", f => f.Target.Type = f.Data.Wrapper.Sig);
        Reject("HIR target declaring annotation changed", f => f.Target.DeclaringType = f.Data.Host.Sig);
        Reject("HIR source return annotation changed", f => f.Invocation.Type = f.Data.Wrapper.Sig);
        Reject("HIR source arguments replaced", f => f.Invocation.Arguments = [new HConst(null, f.Data.Object)]);
        Reject("HIR source receiver invented", f => f.Invocation.This = f.Owner);
        Reject("HIR source virtual permission changed", f => f.Invocation.Virtual = true);
        Reject("HIR source constrained permission changed", f => f.Invocation.Constrained = f.Data.State.Sig);
        Reject("HIR source direct receiver permission changed", f => f.Invocation.ReceiverIndependentTarget = f.SourceMethod);
        Reject("HIR source alternatives added", f => f.Invocation.Alternatives.Add(f.SourceMethod));
        Reject("HIR source method arguments added", f => f.Invocation.MethodArguments = [f.Data.Token.Sig]);
        Reject("HIR source declaring annotation changed", f => f.Invocation.DeclaringType = f.Data.Host.Sig);
        Reject("last original HIR assignment required", f => f.Hir.Statements.Add(new HEval(new HOpaque("after"))));
        Reject("same HCall duplicated in another HIR block", f => f.OtherHir.Statements.Add(new HEval(f.Invocation)));
        Reject("same assignment duplicated", f => f.OtherHir.Statements.Add(f.Assignment));
        Reject("cached delegate hidden receiver refused", f => f.OtherHir.Statements.Add(new HEval(
            new HCachedDelegate(new HField { Field = f.Target.Field, Object = f.Invocation, Type = f.Data.Token.Sig }, new HNewObject()))));
        Reject("native alias store before retained store", f => f.BeforeStore(new Node { Op = Op.Store, Type = VT.None, In = [f.At(24), f.Constant(0)] }));
        Reject("native load before retained store", f => f.BeforeStore(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(24)] }));
        Reject("native call before retained store", f => f.BeforeStore(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x3000 } }));
        Reject("native alias store after retained store", f => f.BeforeMark(new Node { Op = Op.Store, Type = VT.None, In = [f.At(24), f.Constant(0)] }));
        Reject("native load after retained store", f => f.BeforeMark(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(24)] }));
        Reject("native call after retained store", f => f.BeforeMark(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x3000 } }));
        Reject("native branch after retained store", f => f.BeforeMark(new Node { Op = Op.Jump, Type = VT.None }));
        Reject("source reference raw offset changed", f => f.Data.Token.Fields[0].Offset += 8);
        Reject("source reference raw type changed", f => f.Data.Token.Fields[0].Type = f.Data.Long);
        Reject("source reference becomes static", f => f.Data.Token.Fields[0].Attrs |= FieldDef.Static);
        Reject("source reference layout classification changed", f => f.Data.Token.IsValueType = false);
        Reject("source has another reference leaf", f => f.Data.Token.Fields = [.. f.Data.Token.Fields,
            new FieldDef { Index = 99, Name = "Extra", DeclaringType = f.Data.Token, Type = f.Data.Object, Offset = 24, Attrs = 6 }]);
        Reject("owner sibling overlaps target", f => f.Data.State.Fields[4].Offset = f.Target.Field.Offset);
        Reject("owner sibling membership changed", f => f.Data.State.Fields = f.Data.State.Fields[..^1]);
        Reject("owner packing changed", f => f.Data.State.PackingSize = 1);
        Reject("owner size changed", f => f.Data.State.Sizes = new RawTypeSizes(128, 112, 0, 0));
        Reject("target metadata field type changed", f => f.Target.Field.Type = f.Data.Wrapper.Sig);
        Reject("marker wrong leaf address", f => f.Mark.In[0] = f.At(32));
        Reject("marker different native block", f => f.Mark.Block = f.Other);
        Reject("marker indirect", f => ((CallInfo)f.Mark.Aux!).Indirect = true);
        Reject("marker intrinsic", f => ((CallInfo)f.Mark.Aux!).Intrinsic = "unknown");
        Reject("marker noreturn", f => ((CallInfo)f.Mark.Aux!).NoReturn = true);
        Reject("marker extra input", f => f.Mark.In = [f.Mark.In[0], f.Constant(0)]);
        Reject("marker nonvoid physical result", f => f.Mark.Type = VT.I64);
        Reject("nonvoid managed tail marker", f => f.Mark.Op = Op.TailCall);
        Reject("live marker physical x0 in another block", f => f.LiveProjection(f.Mark, CallResult.IntReturn));
        Reject("live marker physical floating lane", f => f.LiveProjection(f.Mark, CallResult.FloatLane1));
        Reject("live extra source return lane", f => f.LiveProjection(f.Producer, CallResult.IntReturn2));
        Reject("live second source x0 projection", f => f.LiveProjection(f.Producer, CallResult.IntReturn));

        foreach (bool callerOnly in new[] { false, true })
        {
            var signature = new Fixture(genericArgument: !callerOnly, genericCallerOnly: callerOnly);
            Proof.Witness? captured = signature.Record();
            Check(captured != null, "valid closed generic signature before mutation");
            var generic = (GenericInstSig)(callerOnly ? signature.Caller.Parameters[0].Type : signature.SourceMethod.Parameters[0].Type);
            generic.Arguments[0] = signature.Data.Long;
            Check(!signature.Match(captured!), "same generic signature raw argument mutated: callerOnly=" + callerOnly); _negative++;
        }

        byte[] nativeFragment = Convert.FromHexString("a0560036601640f9e1031faa6d9e9194e80313aa008d04f8e00308aae1031faac9edf897");
        Check(Convert.ToHexString(SHA256.HashData(nativeFragment)).ToLowerInvariant() ==
            "ad9a6d88ce1f408ad366de09f2d006d815903e5d03a02492f959a30f4122ff01", "original 1321 native fragment");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(nativeFragment.AsSpan(12)), 0x20F1FC0) is
            { Op: A64Op.Bl, Target: 0x4559974 }, "original aggregate producer BL");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(nativeFragment.AsSpan(20)), 0x20F1FC8) is
            { Op: A64Op.Str, Rd: 0, Rn: 8, Size: 8, Imm: 72, Mode: A64Mode.PreIndex }, "original complete x0 pre-index 8B store");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(nativeFragment.AsSpan(32)), 0x20F1FD4) is
            { Op: A64Op.Bl, Target: 0x1F2D6F8 }, "original exact mark-only helper BL");

        foreach ((string label, GraphFixture fixture, bool accepted) in new[]
        {
            ("static original call", new GraphFixture(), true),
            ("instance original getter", new GraphFixture(instance: true), true),
            ("unknown mark contract", new GraphFixture(proved: false), false),
            ("different marked field", new GraphFixture(wrongSlot: true), false),
            ("source result also returned", new GraphFixture(extraUse: true), false),
            ("ambiguous source native target", new GraphFixture(ambiguous: true), false),
        })
        {
            HMethod body = fixture.Build(); _graphs++;
            bool barrier = body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
            Check(barrier != accepted, label + " keeps or proves only its original marker: " + string.Join("; ", body.Problems));
            if (accepted)
            {
                Check(body.Problems.Count == 0, label + " clean recovered graph");
                Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                    a.Target is HField field && ReferenceEquals(field.Field, fixture.Data.State.Fields[3]) &&
                    a.Value is HCall call && ReferenceEquals(call.Method, fixture.SourceMethod)), label + " original whole-value HCall assignment retained");
                int calls = 0;
                foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
                    FinallyFolding.Visit(statement, e => { if (e is HCall c && ReferenceEquals(c.Method, fixture.SourceMethod)) calls++; });
                Check(calls == 1, label + " producer remains exactly once");
                if (!fixture.Instance) EmitAndRun(fixture, body);
            }
        }
        Console.WriteLine($"MANAGED_SINGLE_REGISTER_AGGREGATE_STORE_SMOKE_PASS positive={_positive} negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime} checks={_checks}");
    }

    private sealed class Fixture
    {
        internal readonly SingleReferenceMetadata Data = new();
        internal readonly LayoutCalculator Layouts;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new(), Other = new() { Id = 1 };
        internal readonly HBlock Hir = new(), OtherHir = new() { Id = 1 };
        internal readonly Node Receiver = new() { Op = Op.Param, Type = VT.I64, Imm = 0 };
        internal readonly Node Argument = new() { Op = Op.Param, Type = VT.I64, Imm = 1 };
        internal readonly Node Producer, Projection, Store, Mark;
        internal readonly MethodDef Caller, SourceMethod;
        internal readonly MethodAbi CallerAbi, SourceAbi;
        internal readonly HArg Owner;
        internal readonly HField Target;
        internal readonly HCall Invocation;
        internal readonly HAssign Assignment;
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true, ManagedVoid;

        internal Fixture(bool nested = false, bool instance = false, bool voidCaller = false,
            bool genericArgument = false, bool genericCallerOnly = false)
        {
            TypeSig type = nested ? Data.Wrapper.Sig : Data.Token.Sig;
            Data.State.Fields[3].Type = type;
            TypeSig input = instance ? Data.Host.Sig : Data.Object;
            if (genericArgument || genericCallerOnly)
            {
                var box = new ModelType { Index = 99, Name = "Box`1", Namespace = "SingleReferenceFixture",
                    Assembly = Data.Host.Assembly, Flags = 1, BaseType = Data.Host.BaseType };
                box.GenericParameters = [new GenericParam { Index = 99, Position = 0, Name = "T", OwnerType = box }];
                box.Sig = Data.Model.Sigs.TypeDef(box); Data.Model.Types = [.. Data.Model.Types, box];
                input = Data.Model.Sigs.GenericInst(box, [Data.Object]);
            }

            Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Data.State, Flags = 6,
                ReturnType = voidCaller ? Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void) : type,
                Parameters = [new ParamDef { Position = 0, Name = "input", Type = input }] };
            SourceMethod = new MethodDef { Index = 1, Name = instance ? "get_Token" : "Produce", DeclaringType = Data.Host,
                Flags = (ushort)(6 | (instance ? 0 : MethodDef.Static)), ReturnType = type, Address = 0x2000,
                Parameters = instance ? [] : [new ParamDef { Position = 0, Name = "input", Type = genericArgument ? input : Data.Object }] };
            Data.State.Methods = [Caller]; Data.Host.Methods = [SourceMethod]; Data.Model.Methods = [Caller, SourceMethod];
            Layouts = new(Data.Model); var convention = new Aapcs64Abi(Data.Model, Layouts);
            CallerAbi = convention.For(Caller, [], []); SourceAbi = convention.For(SourceMethod, [], []);
            Function.Params[0] = Receiver; Function.Params[1] = Argument; Function.Blocks.AddRange([Block, Other]);
            Producer = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1020, In = [Argument, Constant(0)],
                Aux = new CallInfo { Target = SourceMethod.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] } };
            Projection = new Node { Op = Op.Proj, Type = VT.I64, Block = Block, Addr = Producer.Addr, Imm = CallResult.IntReturn, In = [Producer] };
            Store = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1030, In = [At(24), Projection] };
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1038, In = [At(24)],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Owner = new HArg(-1) { Type = Data.State.Sig };
            Target = new HField { Object = Owner, Field = Data.State.Fields[3], Type = type, DeclaringType = Data.State.Sig };
            var argument = new HArg(0) { Type = input };
            Invocation = new HCall { Method = SourceMethod, Type = type, This = instance ? argument : null,
                Arguments = instance ? [] : [argument] };
            Assignment = new HAssign(Target, Invocation) { Address = Store.Addr };
            Hir.Statements.Add(Assignment); Block.Nodes.AddRange([Producer, Projection, Store, Mark]); ManagedVoid = voidCaller;
        }
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(long offset) => new() { Op = Op.Add, Type = VT.I64, Block = Block, In = [Receiver, Constant(offset)] };
        internal void BeforeStore(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Store), node); }
        internal void BeforeMark(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Mark), node); }
        internal void LiveProjection(Node source, int lane)
        {
            var node = new Node { Op = Op.Proj, Type = VT.I64, Block = Other, Imm = lane, In = [source] };
            Other.Nodes.Add(node); Used.Add(node);
        }
        internal Proof.Witness? Record() => Proof.Record(Store, Assignment, Receiver, Caller, CallerAbi, SourceAbi,
            Function, Hir, [Hir, OtherHir], Layouts, Data.Model.Sigs, () => Bound);
        internal bool Match(Proof.Witness p) => Proof.CanElide(p, Mark, Mark.In[0], Hir, ManagedVoid, Used.Contains);
    }

    private sealed class GraphFixture
    {
        internal readonly SingleReferenceMetadata Data = new();
        internal readonly MethodDef Caller, SourceMethod;
        internal readonly bool Instance;
        private readonly ProgramAnalysis _analysis;
        private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        internal GraphFixture(bool proved = true, bool wrongSlot = false, bool extraUse = false, bool ambiguous = false, bool instance = false)
        {
            Instance = instance;
            Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Data.State, Flags = 6, ReturnType = Data.Token.Sig,
                Parameters = [new ParamDef { Position = 0, Name = "input", Type = instance ? Data.Host.Sig : Data.Object }] };
            SourceMethod = new MethodDef { Index = 1, Name = instance ? "get_Token" : "Produce", DeclaringType = Data.Host,
                Flags = (ushort)(6 | (instance ? 0 : MethodDef.Static)), Address = 0x2000, ReturnType = Data.Token.Sig,
                Parameters = instance ? [] : [new ParamDef { Position = 0, Name = "input", Type = Data.Object }] };
            Data.State.Methods = [Caller]; Data.Host.Methods = [SourceMethod]; Data.Model.Methods = [Caller, SourceMethod];
            Data.Model.MethodsByAddress.Add(SourceMethod.Address, [SourceMethod]);
            if (ambiguous)
            {
                var alternative = new MethodDef { Index = 2, Name = "Alternative", DeclaringType = Data.Host,
                    Flags = SourceMethod.Flags, Address = SourceMethod.Address, ReturnType = Data.Token.Sig,
                    Parameters = SourceMethod.Parameters.ToArray() };
                Data.Model.MethodsByAddress[SourceMethod.Address].Add(alternative);
                Data.Model.Methods = [Caller, SourceMethod, alternative]; Data.Host.Methods = [SourceMethod, alternative];
            }
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            _analysis = new(Data.Model, helpers);
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1100 }; _function.Blocks.Add(block);
            Node Param(int position)
            { Node n = _function.NewNode(Op.Param, VT.I64, null); n.Imm = position; _function.Params[position] = n; return n; }
            Node receiver = Param(0), argument = Param(1);
            Node Add(Op op, VT type, params Node[] inputs)
            { Node n = _function.NewNode(op, type, block, inputs); n.Addr = 0x1000 + (ulong)block.Nodes.Count * 4; block.Nodes.Add(n); return n; }
            Node Constant(long value) { Node n = _function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
            Node At(long offset) => Add(Op.Add, VT.I64, receiver, Constant(offset));
            Node producer = Add(Op.Call, VT.None, argument, Constant(0));
            producer.Aux = new CallInfo { Target = SourceMethod.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            Node projection = Add(Op.Proj, VT.I64, producer); projection.Imm = CallResult.IntReturn;
            Node address = At(24); Add(Op.Store, VT.None, address, projection);
            Node mark = Add(Op.Call, VT.None, wrongSlot ? At(32) : address);
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node result = extraUse ? projection : Add(Op.Load, VT.I64, address);
            Add(Op.Return, VT.None, result);
        }
        internal HMethod Build() => new HirBuilder(_analysis, new LiftedMethod { Method = Caller,
            Abi = _analysis.Abi.For(Caller, [], []), Function = _function, Normalization = new NormalizeResult() }).Build();
    }

    private static void EmitAndRun(GraphFixture fixture, HMethod body)
    {
        string name = "SingleRegisterAggregate_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));
        foreach (ModelType definition in new[] { fixture.Data.Host, fixture.Data.Token, fixture.Data.Wrapper, fixture.Data.State })
        {
            var emitted = new TypeDefinition("SingleRegisterFixture", definition.Name,
                Mono.Cecil.TypeAttributes.Public | (definition.IsValueType ? Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout : 0),
                definition.IsValueType ? module.ImportReference(typeof(ValueType)) : module.TypeSystem.Object);
            module.Types.Add(emitted); types.Add(definition, emitted);
            foreach (FieldDef field in definition.Fields)
            {
                TypeReference type = field.Type.Definition is ModelType named ? types[named] : field.Type switch
                {
                    PrimitiveSig { Element: Il2CppTypeEnum.I4 } => module.TypeSystem.Int32,
                    PrimitiveSig { Element: Il2CppTypeEnum.I8 } => module.TypeSystem.Int64,
                    PrimitiveSig { Element: Il2CppTypeEnum.R4 } => module.TypeSystem.Single,
                    _ => module.TypeSystem.Object,
                };
                var created = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, type);
                emitted.Fields.Add(created); fields.Add(field, created);
            }
        }
        var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
        var fail = new FieldDefinition("Fail", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Boolean);
        types[fixture.Data.Host].Fields.Add(calls); types[fixture.Data.Host].Fields.Add(fail);
        var produce = new MethodDefinition("Produce", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, types[fixture.Data.Token]);
        produce.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        types[fixture.Data.Host].Methods.Add(produce); methods.Add(fixture.SourceMethod, produce);
        var result = new VariableDefinition(types[fixture.Data.Token]); produce.Body.Variables.Add(result); produce.Body.InitLocals = true;
        var cil = produce.Body.GetILProcessor(); var success = Instruction.Create(OpCodes.Nop);
        cil.Emit(OpCodes.Ldsfld, calls); cil.Emit(OpCodes.Ldc_I4_1); cil.Emit(OpCodes.Add); cil.Emit(OpCodes.Stsfld, calls);
        cil.Emit(OpCodes.Ldsfld, fail); cil.Emit(OpCodes.Brfalse, success);
        cil.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!)); cil.Emit(OpCodes.Throw);
        cil.Append(success); cil.Emit(OpCodes.Ldloca, result); cil.Emit(OpCodes.Initobj, types[fixture.Data.Token]);
        cil.Emit(OpCodes.Ldloca, result); cil.Emit(OpCodes.Ldarg_0); cil.Emit(OpCodes.Stfld, fields[fixture.Data.Token.Fields[0]]);
        cil.Emit(OpCodes.Ldloc, result); cil.Emit(OpCodes.Ret);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, types[fixture.Data.Token]);
        run.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        types[fixture.Data.State].Methods.Add(run); methods.Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Caller, body);
        Check(error == null, "single-register whole assignment emits: " + error);
        Check(run.Body.Instructions.Count(i => i.Operand is MethodReference method && method.Name == "Produce") == 1,
            "generated caller invokes producer exactly once");
        Check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Stfld && i.Operand is FieldReference field && field.Name == "Value"),
            "generated caller keeps the whole aggregate stfld");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference method && method.DeclaringType.Name == "__Rewind"),
            "generated caller has no erased marker stub");
        using var stream = new MemoryStream(); assembly.Write(stream);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type state = loaded.GetType("SingleRegisterFixture.State", true)!, token = loaded.GetType("SingleRegisterFixture.Token", true)!,
            host = loaded.GetType("SingleRegisterFixture.Host", true)!;
        foreach (object? value in new object?[] { new object(), null })
        {
            object owner = Activator.CreateInstance(state)!; host.GetField("Calls")!.SetValue(null, 0);
            object returned = state.GetMethod("Run")!.Invoke(owner, [value])!;
            Check(ReferenceEquals(token.GetField("Source")!.GetValue(returned), value), "CLR returned complete reference value");
            Check(ReferenceEquals(token.GetField("Source")!.GetValue(state.GetField("Value")!.GetValue(owner)), value), "CLR original target copy retains exact reference/null");
            Check((int)host.GetField("Calls")!.GetValue(null)! == 1, "CLR producer executes exactly once"); _runtime++;
        }
        object unchanged = new object(), failedOwner = Activator.CreateInstance(state)!, old = Activator.CreateInstance(token)!;
        token.GetField("Source")!.SetValue(old, unchanged); state.GetField("Value")!.SetValue(failedOwner, old);
        host.GetField("Calls")!.SetValue(null, 0); host.GetField("Fail")!.SetValue(null, true); bool threw = false;
        try { state.GetMethod("Run")!.Invoke(failedOwner, [new object()]); }
        catch (TargetInvocationException exception) when (exception.InnerException is InvalidOperationException) { threw = true; }
        Check(threw, "CLR producer exception remains at its original evaluation");
        Check((int)host.GetField("Calls")!.GetValue(null)! == 1, "CLR throwing producer executes exactly once");
        Check(ReferenceEquals(token.GetField("Source")!.GetValue(state.GetField("Value")!.GetValue(failedOwner)), unchanged),
            "CLR failed producer does not overwrite original target"); _runtime++;
    }
}
