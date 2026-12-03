using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using Proof = Rewind.Analysis.Recover.ManagedAggregateReferenceLaneProof;

internal static class AggregateReferenceLaneCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, graphs = 0, runtime = 0, checks = 0;
        void Check(bool value, string message) { checks++; if (!value) throw new InvalidOperationException(message); }
        void Accept(Fixture f, string label)
        {
            Proof.Witness? p = f.Record(); if (p == null) f.Explain();
            Check(p != null, label + ": source proof");
            Check(Proof.Valid(p!), label + ": captured lane");
            f.Hir.Statements.Add(f.Assignment);
            Check(Proof.Valid(p!, f.Assignment), label + ": original store position");
            var frame = f.Frame(p!); Check(frame != null, label + ": typed frame proof");
            Check(ManagedRetainedReferenceStoreBarrierProof.CanElide(frame!, f.Mark, f.Address,
                f.Hir, true, _ => false), label + ": exact mark elision");
            Check(ReferenceEquals(f.Hir.Statements[0], f.Source) &&
                ReferenceEquals(f.Assignment.Value, f.Value), label + ": original evaluation retained");
            positive++;
        }
        void Reject(string label, Action<Fixture> change, bool before = false)
        {
            var f = new Fixture(); Proof.Witness? p = before ? null : f.Record();
            if (!before) Check(p != null, label + ": valid before mutation");
            change(f);
            Check(before ? f.Record() == null : !Proof.Valid(p!), label); negative++;
        }
        Accept(new Fixture(), "ordinary 16-byte call result with exact low GC lane");
        var noRecordedSize = new Fixture(); noRecordedSize.Data.Pair.Sizes = default;
        Accept(noRecordedSize, "computed ordinary layout retains exact 8-byte reference");
        Reject("semantic object replaced", f => f.Semantic = new SParts(f.Parts.Parts.ToList(), 8));
        Reject("semantic width", f => f.Parts.Size = 16);
        Reject("part starts inside word", f => f.Parts.Parts[0] = new Part(4, 8, f.Value));
        Reject("partial reference", f => f.Parts.Parts[0] = new Part(0, 4, f.Value));
        Reject("extra semantic leaf", f => f.Parts.Parts.Add(new Part(8, 2, f.Value)));
        Reject("replaced parts list", f => f.Parts.Parts = f.Parts.Parts.ToList());
        Reject("replaced original expression", f => f.Parts.Parts[0] = new Part(0, 8,
            new HField { Object = f.Receiver, Field = f.Value.Field, Type = f.Value.Type,
                DeclaringType = f.Value.DeclaringType }));
        Reject("high projection is not low GC word", f => f.Projection.Imm = CallResult.IntReturn2);
        Reject("truncated projection", f => f.Projection.Type = VT.I32);
        Reject("extra projection input", f => f.Projection.In = [f.Producer, f.Producer]);
        Reject("detached projection", f => f.Block.Nodes.Remove(f.Projection));
        Reject("projection native pc changed", f => f.Projection.Addr++);
        Reject("store input changed", f => f.Store.In[1] = f.Constant(0));
        Reject("store address input changed", f => f.Store.In[0] = f.At(-40));
        Reject("store pc changed", f => f.Store.Addr++);
        Reject("store dead", f => f.Store.Dead = true);
        Reject("producer tail", f => f.Producer.Op = Op.TailCall);
        Reject("producer target changed", f => ((CallInfo)f.Producer.Aux!).Target++);
        Reject("producer slots changed", f => ((CallInfo)f.Producer.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 1)));
        Reject("producer has unknown intrinsic", f => ((CallInfo)f.Producer.Aux!).NoReturn = true);
        Reject("intervening native load", f => f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Store),
            new Node { Op = Op.Load, Type = VT.I64, Block = f.Block, In = [f.Address] }));
        Reject("unknown source ABI", f => f.Abi.Known = false);
        Reject("wrong source return convention", f => f.Abi.Return = ReturnKind.Integer);
        Reject("wrong source return extent", f => f.Abi.ReturnSize = 8);
        Reject("fully shared source ABI", f => f.Abi.UsesFullySharedRuntime = true);
        Reject("fully shared return buffer", f => f.Abi.UsesFullySharedReturnBuffer = true);
        Reject("producer block changed", f => f.Producer.Block = new Block());
        Reject("scope changed", f => f.Hir.Scope = 20);
        Reject("source definition moved", f => f.Hir.Statements.Insert(0,
            new HAssign(new HLocal(f.FrameVariable) { Type = f.Data.Reference }, new HConst(null, f.Data.Reference))));
        Reject("source HCall replaced", f => f.Source.Value = new HConst(null, f.Data.Reference));
        Reject("source target replaced", f => f.Source.Target = new HLocal(new HVar { Type = f.Data.Pair.Sig })
            { Type = f.Data.Pair.Sig });
        Reject("source target annotation changed", f => ((HLocal)f.Source.Target).Type = f.Data.Reference);
        Reject("source snapshot type changed", f => f.Receiver.Variable.Type = f.Data.Reference);
        Reject("source snapshot no longer value local", f => f.Receiver.Variable.AddressTaken = false);
        Reject("source field receiver replaced", f => f.Value.Object = new HLocal(f.Receiver.Variable) { Type = f.Data.Pair.Sig });
        Reject("source field type changed", f => f.Value.Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("source field owner annotation changed", f => f.Value.DeclaringType = null);
        Reject("source raw offset changed", f => f.Data.SourceField.Offset += 8);
        Reject("source raw field type changed", f => f.Data.SourceField.Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("source raw static field", f => f.Data.SourceField.Attrs |= FieldDef.Static);
        Reject("source raw size changed", f => f.Data.Pair.Sizes = new RawTypeSizes(40, -1, 0, 0));
        Reject("sibling raw offset changed", f => f.Data.TokenField.Offset++);
        Reject("signed token changes to unsigned", f => f.Data.TokenField.Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.U2));
        Reject("token changes to a wider integer", f => f.Data.TokenField.Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I4));
        Reject("token changes to a GC reference", f => f.Data.TokenField.Type = f.Data.Reference);
        Reject("pre-capture noncanonical I2 behind cached slot", f =>
            f.Data.TokenField.Type = new SigFactory().Primitive(Il2CppTypeEnum.I2), before: true);
        Reject("source method return changed", f => f.Data.Producer.ReturnType = f.Data.Reference);
        Reject("source method address changed", f => f.Data.Producer.Address++);
        Reject("source method static changed", f => f.Data.Producer.Flags &= unchecked((ushort)~MethodDef.Static));
        Reject("HCall virtual changed", f => f.Invocation.Virtual = true);
        Reject("HCall result changed", f => f.Invocation.Type = f.Data.Reference);
        Reject("HCall arguments changed", f => f.Invocation.Arguments = [new HConst(null, f.Data.Reference)]);
        Reject("semantic/native binding replaced", f => f.Bound = false);
        Reject("initial partial reference", f => f.Parts.Parts[0] = new Part(0, 4, f.Value), before: true);
        Reject("initial extra semantic leaf", f => f.Parts.Parts.Add(new Part(4, 4, f.Value)), before: true);
        Reject("initial wrong result size after cache", f =>
        {
            _ = f.Layouts.Of(f.Data.Pair.Sig);
            f.Data.Pair.Sizes = new RawTypeSizes(40, -1, 0, 0);
        }, before: true);
        Reject("initial shifted reference after cache", f =>
        {
            _ = f.Layouts.Of(f.Data.Pair.Sig); f.Data.SourceField.Offset += 8;
        }, before: true);
        Reject("initial reference annotation with pointer metadata", f =>
            f.Data.SourceField.Type = f.Data.Model.Sigs.Pointer(f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void)), before: true);
        Reject("initial coherent native pointer lane", f =>
        {
            TypeSig pointer = f.Data.Model.Sigs.Pointer(f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void));
            f.Data.SourceField.Type = pointer; f.Value.Type = pointer;
        }, before: true);
        Reject("initial extra GC lane", f => f.Data.TokenField.Type = f.Data.Reference, before: true);
        foreach (int mode in new[] { 0, 1, 2, 3 })
        {
            var f = new Fixture(); var p = f.Record(); Check(p != null, "marker boundary source captured");
            f.Hir.Statements.Add(f.Assignment); var frame = f.Frame(p!);
            Check(frame != null, "marker boundary frame captured"); Node? usedReturn = null;
            if (mode == 0) f.Mark.In[0] = f.At(-24);
            if (mode == 1)
            {
                usedReturn = new Node { Op = Op.Proj, Type = VT.I64, Block = f.Block,
                    Imm = CallResult.IntReturn, In = [f.Mark] }; f.Block.Nodes.Add(usedReturn);
            }
            if (mode == 2) f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Mark), new Node
                { Op = Op.Load, Type = VT.I64, Block = f.Block, In = [f.Address] });
            if (mode == 3) f.Hir.Statements.Add(new HAssign(new HLocal(f.FrameVariable) { Type = f.Data.Reference },
                new HConst(null, f.Data.Reference)));
            Check(!ManagedRetainedReferenceStoreBarrierProof.CanElide(frame!, f.Mark, f.Mark.In[0],
                f.Hir, true, n => ReferenceEquals(n, usedReturn)), "marker address/result/effect/order remains mandatory");
            negative++;
        }
        var signature = new Fixture();
        TypeSig generic = signature.Data.Base.TaskType;
        signature.Data.Producer.Parameters = [new ParamDef { Name = "argument", Position = 0, Type = generic }];
        signature.Invocation.Arguments = [new HLocal(new HVar { Type = generic }) { Type = generic }];
        signature.Abi = new Aapcs64Abi(signature.Data.Model, signature.Layouts).For(signature.Data.Producer, [], []);
        var signatureProof = signature.Record(); Check(signatureProof != null, "closed parameter raw signature captured");
        ((GenericInstSig)generic).Arguments[0] = signature.Data.Reference;
        Check(!Proof.Valid(signatureProof!), "in-place generic parameter argument mutation"); negative++;
        foreach ((bool proved, bool sibling, bool mixed, bool narrow, bool extraCall) in new[]
        {
            (true, false, false, false, false), (false, false, false, false, false),
            (true, true, false, false, false), (true, false, true, false, false),
            (true, false, false, true, false), (true, false, false, false, true)
        })
        {
            var f = new GraphFixture(proved, sibling, mixed, narrow, extraCall);
            var first = f.Build();
            bool shouldVote = !mixed && !narrow && !extraCall;
            bool votedReference = first.RefinedFrameTypes.TryGetValue(-32, out TypeSig? voted) &&
                ReferenceEquals(voted, f.Data.Reference);
            Check(votedReference == shouldVote, "graph exact frame vote");
            var final = f.Build(first.RefinedFrameTypes); string text = HirPrinter.Canonical(final.Body);
            bool eliminated = proved && shouldVote && !sibling;
            Check(text.Contains("WriteBarrier") != eliminated, "graph marker boundary: " + text);
            Check(text.Contains("Produce"), "graph retains original HCall");
            if (sibling)
            {
                Console.WriteLine("C11_SCALAR_SIBLING_HIR\n" + text);
                Console.WriteLine("C11_SCALAR_SIBLING_IR\n" + f.Dump());
                // The high frame word is not read by this graph. Existing HIR DCE
                // may remove its private write; the native effect must still keep
                // the earlier reference witness from authorizing this marker.
                f.CheckSibling(final.Body, Check);
            }
            if (eliminated) runtime += EmitAndRun(f, final.Body, Check);
            graphs++;
        }
        Console.WriteLine($"AGGREGATE_REFERENCE_LANE_SMOKE_PASS positive={positive} negative={negative} hir_graphs={graphs} generated_il_runtime_cases={runtime} checks={checks}");
    }

    private sealed class Metadata
    {
        internal readonly ClosedAggregateCopyMetadata Base = new(false);
        internal Il2CppModel Model => Base.Model;
        internal readonly ModelType Pair;
        internal readonly TypeSig Reference;
        internal readonly FieldDef SourceField, TokenField;
        internal readonly MethodDef Producer, Caller;
        internal Metadata()
        {
            Reference = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            Pair = new ModelType { Index = Model.Types.Length, Name = "ReferencePair", Namespace = "ClosedCopyFixture",
                Assembly = Base.State.Assembly, Flags = 9, IsValueType = true, BaseType = Base.State.BaseType,
                Sizes = new RawTypeSizes(32, -1, 0, 0) };
            Pair.Sig = Model.Sigs.TypeDef(Pair);
            SourceField = new FieldDef { Index = 20, Name = "Source", DeclaringType = Pair, Type = Reference, Offset = 16, Attrs = 6 };
            TokenField = new FieldDef { Index = 21, Name = "Token", DeclaringType = Pair,
                Type = Model.Sigs.Primitive(Il2CppTypeEnum.I2), Offset = 24, Attrs = 6 };
            Pair.Fields = [SourceField, TokenField];
            Model.Types = [.. Model.Types, Pair]; Model.Fields = [.. Model.Fields, SourceField, TokenField];
            Producer = new MethodDef { Index = 0, Name = "Produce", DeclaringType = Base.State,
                ReturnType = Pair.Sig, Flags = MethodDef.Static | 6, Address = 0x2000 };
            Caller = new MethodDef { Index = 1, Name = "ReadSource", DeclaringType = Base.State,
                ReturnType = Reference, Flags = MethodDef.Static | 6 };
            Base.State.Methods = [Producer, Caller]; Model.Methods = [Producer, Caller];
            Model.MethodsByAddress.Add(Producer.Address, [Producer]);
        }
    }

    private sealed class Fixture
    {
        internal readonly Metadata Data = new();
        internal readonly LayoutCalculator Layouts;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new();
        internal readonly HBlock Hir = new();
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
        internal readonly Node Producer, Projection, Store, Address, Mark;
        internal readonly HLocal Receiver;
        internal readonly HField Value;
        internal readonly HCall Invocation;
        internal readonly HAssign Source, Assignment;
        internal readonly HVar FrameVariable;
        internal readonly SParts Parts;
        internal Sem Semantic;
        internal MethodAbi Abi;
        internal bool Bound = true;
        internal Fixture()
        {
            Layouts = new(Data.Model); Function.Blocks.Add(Block); Function.Params[31] = Stack;
            Producer = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1000,
                Aux = new CallInfo { Target = Data.Producer.Address } };
            Projection = new Node { Op = Op.Proj, Type = VT.I64, Block = Block, In = [Producer], Imm = CallResult.IntReturn };
            Address = At(-32);
            Store = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1008, In = [Address, Projection] };
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x100C, In = [Address],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.AddRange([Producer, Projection, Store, Mark]);
            Receiver = new HLocal(new HVar { Type = Data.Pair.Sig, AddressTaken = true }) { Type = Data.Pair.Sig };
            Invocation = new HCall { Method = Data.Producer, Type = Data.Pair.Sig };
            Source = new HAssign(new HLocal(Receiver.Variable) { Type = Data.Pair.Sig }, Invocation) { Address = Producer.Addr };
            Hir.Statements.Add(Source);
            Value = new HField { Object = Receiver, Field = Data.SourceField, Type = Data.Reference, DeclaringType = Data.Pair.Sig };
            Parts = new SParts([new Part(0, 8, Value)], 8); Semantic = Parts;
            FrameVariable = new HVar { Type = Data.Reference, AddressTaken = true };
            Assignment = new HAssign(new HLocal(FrameVariable) { Type = Data.Reference }, Value) { Address = Store.Addr };
            Abi = new Aapcs64Abi(Data.Model, Layouts).For(Data.Producer, [], []);
        }
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(int offset) => new() { Op = Op.Add, Type = VT.I64, Block = Block, In = [Stack, Constant(offset)] };
        internal Proof.Witness? Record() => Proof.Record(Store, Parts, Source, Hir, Function, Abi,
            Layouts, Data.Model.Sigs, () => Bound && ReferenceEquals(Semantic, Parts));
        internal void Explain()
        {
            TypeLayout layout = Layouts.Of(Data.Pair.Sig);
            Func<bool>? metadata = ManagedSingleRegisterAggregateStoreBarrierProof.CaptureMetadata(
                Layouts, Data.Producer, Data.Producer, Data.Pair.Sig, Data.Pair.Sig);
            Console.WriteLine("C11_SOURCE_REJECT " + System.Text.Json.JsonSerializer.Serialize(new
            {
                metadata_present = metadata != null, metadata_current = metadata?.Invoke(),
                direct = WholeAggregateCallArgumentProof.DirectMethod(Producer, Data.Producer),
                return_contract = WholeAggregateCallArgumentProof.ReturnContract(Data.Pair.Sig, Data.Producer, Abi),
                abi = new { Abi.Known, result = Abi.Return.ToString(), Abi.ReturnSize, Abi.ReturnCount,
                    result_type = Abi.ReturnType.Key, Abi.UsesFullySharedRuntime, Abi.UsesFullySharedReturnBuffer },
                type = new { key = Data.Pair.Sig.Key, Data.Pair.IsValueType, Data.Pair.IsEnum,
                    Data.Pair.IsGenericDefinition, Data.Pair.IsByRefLike, Data.Pair.Flags,
                    Data.Pair.Sizes.InstanceSize, Data.Pair.Sizes.NativeSize,
                    same_definition = ReferenceEquals(Data.Pair.Sig.Definition, Data.Pair),
                    owner_signature = ParametricReferenceFieldLayout.OwnerSignature(Data.Pair.Sig) },
                layout = new { layout.Known, layout.Size, layout.Align, layout.DataSize,
                    complete = ParametricReferenceFieldLayout.CompleteLayout(Data.Pair.Sig, Layouts, Data.Model.Sigs),
                    fields = layout.Fields.Select(f => new { f.Field.Name, f.Offset, f.Size, type = f.Type.Key,
                        raw = f.Field.Offset, reference = ParametricReferenceFieldLayout.Reference(f.Type),
                        scalar = ParametricReferenceFieldLayout.Scalar(f.Type) }).ToArray() },
                scopes = new { hir = Hir.Scope, native = Block.Scope },
                native = new { call = Block.Nodes.IndexOf(Producer), projection = Block.Nodes.IndexOf(Projection),
                    store = Block.Nodes.IndexOf(Store), projection_effect = Projection.IsEffect,
                    source = Projection.Imm, projection_type = Projection.Type.ToString(),
                    call_inputs = Producer.In.Length, call_slots = ((CallInfo)Producer.Aux!).Slots.Count },
                hir = new { statements = Hir.Statements.Count, source = Hir.Statements.IndexOf(Source),
                    Source.Address, receiver = Receiver.Type?.Key, value = Value.Type?.Key,
                    owner = Value.DeclaringType?.Key, Invocation.Virtual, Invocation.Method.IsStatic,
                    method_arguments = Invocation.MethodArguments.Length, arguments = Invocation.Arguments.Length,
                    parameters = Invocation.Method.Parameters.Length, Receiver.Variable.AddressTaken }
            }));
        }
        internal ManagedRetainedReferenceStoreBarrierProof.FrameLocalWitness? Frame(Proof.Witness p) =>
            ManagedRetainedReferenceStoreBarrierProof.RecordFrameLocal(Store, Assignment, Value, Stack, -32,
                FrameVariable, Function, Layouts, Data.Model.Sigs, Function.Blocks, null, p);
    }

    private sealed class GraphFixture
    {
        internal readonly Metadata Data = new();
        private readonly ProgramAnalysis _analysis;
        private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        private readonly Node _stack, _producer, _low, _high, _lowStore, _mark;
        private readonly Node? _highStore;
        internal GraphFixture(bool proved, bool sibling, bool mixed, bool narrow, bool extraCall)
        {
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new Rewind.Analysis.Arm64.A64CallClobbers(0x1F00, 0, false) });
            _analysis = new(Data.Model, helpers);
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1100 }; _function.Blocks.Add(block);
            Node stack = _function.NewNode(Op.Param, VT.I64, null); stack.Imm = 31; _function.Params[31] = stack; _stack = stack;
            Node Add(Op op, VT type, params Node[] input)
            {
                Node n = _function.NewNode(op, type, block, input); n.Addr = 0x1000 + (ulong)block.Nodes.Count * 4;
                block.Nodes.Add(n); return n;
            }
            Node Constant(long value, VT type = VT.I64) { Node n = _function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
            Node At(int offset) => Add(Op.Add, VT.I64, stack, Constant(offset));
            Node call = Add(Op.Call, VT.None, Constant(0)); _producer = call;
            call.Aux = new CallInfo { Target = Data.Producer.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node low = Add(Op.Proj, VT.I64, call); low.Imm = CallResult.IntReturn; _low = low;
            Node high = Add(Op.Proj, VT.I64, call); high.Imm = CallResult.IntReturn2; _high = high;
            Node address = At(-32);
            if (extraCall)
            {
                Node side = Add(Op.Call, VT.None);
                side.Aux = new CallInfo { Target = 0x5550 };
            }
            _lowStore = Add(Op.Store, VT.None, address, low);
            if (sibling) _highStore = Add(Op.Store, VT.None, At(-24), high);
            Node mark = Add(Op.Call, VT.None, address); _mark = mark;
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            if (mixed) Add(Op.Store, VT.None, address, Constant(7));
            if (narrow) Add(Op.Store, VT.None, address, Constant(7, VT.I32));
            Add(Op.Return, VT.None, Add(Op.Load, VT.I64, address));
        }
        internal void CheckSibling(HMethod body, Action<bool, string> check)
        {
            Node highStore = _highStore ?? throw new InvalidOperationException("sibling fixture has no original high store");
            Block block = _function.Blocks.Single();
            bool At(Node address, long offset) => address is { Op: Op.Add, Type: VT.I64, In.Length: 2 } &&
                ReferenceEquals(address.In[0], _stack) && address.In[1].IsConstValue(offset);
            check(_low is { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1 } &&
                _high is { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn2, In.Length: 1 } &&
                ReferenceEquals(_low.In[0], _producer) && ReferenceEquals(_high.In[0], _producer),
                "sibling retains both original native return-lane identities");
            check(_lowStore is { Op: Op.Store, In.Length: 2 } && highStore is { Op: Op.Store, In.Length: 2 } &&
                ReferenceEquals(_lowStore.In[1], _low) && ReferenceEquals(highStore.In[1], _high) &&
                At(_lowStore.In[0], -32) && At(highStore.In[0], -24) &&
                highStore.In[1].Type.Bytes() == 8 && At(_mark.In[0], -32),
                "sibling retains original complete eight-byte source and disjoint frame ranges");
            check(block.Nodes.IndexOf(_producer) >= 0 && block.Nodes.IndexOf(_producer) < block.Nodes.IndexOf(_lowStore) &&
                block.Nodes.IndexOf(_lowStore) < block.Nodes.IndexOf(highStore) &&
                block.Nodes.IndexOf(highStore) < block.Nodes.IndexOf(_mark),
                "sibling retains producer/reference/scalar/marker native order");
            HAssign[] produced = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Value is HCall c && ReferenceEquals(c.Method, Data.Producer)).ToArray();
            check(produced.Length == 1 && produced[0].Address == _producer.Addr && produced[0].Target is HLocal,
                "sibling retains the single original aggregate producer assignment");
            HVar snapshot = ((HLocal)produced[0].Target).Variable;
            HAssign[] references = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Value is HField field && ReferenceEquals(field.Field, Data.SourceField)).ToArray();
            check(references.Length == 1 && references[0].Address == _lowStore.Addr &&
                references[0].Value is HField { Object: HLocal original } && ReferenceEquals(original.Variable, snapshot),
                "sibling retains original low-word field and source snapshot at its native store");
        }
        internal string Dump() => _function.Dump();
        internal (HMethod Body, Dictionary<int, TypeSig> RefinedFrameTypes) Build(Dictionary<int, TypeSig>? hints = null)
        {
            var builder = new HirBuilder(_analysis, new LiftedMethod { Method = Data.Caller,
                Abi = _analysis.Abi.For(Data.Caller, [], []), Function = _function, Normalization = new NormalizeResult() },
                knownFrameTypes: hints);
            HMethod body = builder.Build(); return (body, new(builder.RefinedFrameTypes));
        }
    }
    private static int EmitAndRun(GraphFixture fixture, HMethod body, Action<bool, string> check)
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        string name = "AggregateReferenceLane_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", flags)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", flags)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", flags)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));
        var host = new TypeDefinition("LaneFixture", "Host", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        var pair = new TypeDefinition("LaneFixture", "ReferencePair", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout, module.ImportReference(typeof(ValueType)));
        module.Types.Add(host); module.Types.Add(pair); types.Add(fixture.Data.Base.State, host); types.Add(fixture.Data.Pair, pair);
        var source = new FieldDefinition("Source", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Object);
        var token = new FieldDefinition("Token", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int16);
        pair.Fields.Add(source); pair.Fields.Add(token); fields.Add(fixture.Data.SourceField, source); fields.Add(fixture.Data.TokenField, token);
        var input = new FieldDefinition("Input", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Object);
        var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
        var fail = new FieldDefinition("Fail", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Boolean);
        host.Fields.Add(input); host.Fields.Add(calls); host.Fields.Add(fail);
        var produce = new MethodDefinition("Produce", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, pair);
        host.Methods.Add(produce); methods.Add(fixture.Data.Producer, produce);
        var result = new VariableDefinition(pair); produce.Body.Variables.Add(result); produce.Body.InitLocals = true;
        var il = produce.Body.GetILProcessor(); Instruction success = Instruction.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
        il.Emit(OpCodes.Ldsfld, fail); il.Emit(OpCodes.Brfalse, success);
        il.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!)); il.Emit(OpCodes.Throw);
        il.Append(success); il.Emit(OpCodes.Ldloca, result); il.Emit(OpCodes.Initobj, pair);
        il.Emit(OpCodes.Ldloca, result); il.Emit(OpCodes.Ldsfld, input); il.Emit(OpCodes.Stfld, source);
        il.Emit(OpCodes.Ldloca, result); il.Emit(OpCodes.Ldc_I4, -7); il.Emit(OpCodes.Stfld, token);
        il.Emit(OpCodes.Ldloc, result); il.Emit(OpCodes.Ret);
        var run = new MethodDefinition("ReadSource", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Object);
        host.Methods.Add(run); methods.Add(fixture.Data.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Data.Caller, body);
        check(error == null, "complete inferred frame body emits: " + error);
        check(run.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "Produce") == 1,
            "original aggregate call emitted once");
        check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "generated caller contains no marker substitute");
        using var stream = new MemoryStream(); assembly.Write(stream);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type generated = loaded.GetType("LaneFixture.Host", true)!;
        foreach (object? value in new object?[] { new object(), null })
        {
            generated.GetField("Input")!.SetValue(null, value); generated.GetField("Calls")!.SetValue(null, 0);
            object? returned = generated.GetMethod("ReadSource")!.Invoke(null, null);
            check(ReferenceEquals(returned, value), "CLR inferred reference cell keeps exact object/null identity");
            check((int)generated.GetField("Calls")!.GetValue(null)! == 1, "CLR retained producer executes once");
        }
        generated.GetField("Calls")!.SetValue(null, 0); generated.GetField("Fail")!.SetValue(null, true);
        bool threw = false;
        try { generated.GetMethod("ReadSource")!.Invoke(null, null); }
        catch (TargetInvocationException e) when (e.InnerException is InvalidOperationException) { threw = true; }
        check(threw, "CLR retained producer exception remains at original evaluation");
        check((int)generated.GetField("Calls")!.GetValue(null)! == 1, "CLR throwing producer executes once");
        return 3;
    }

}
