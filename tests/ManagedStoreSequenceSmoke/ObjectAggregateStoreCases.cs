using System.Collections.Concurrent;
using System.Reflection;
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
using Proof = Rewind.Analysis.Recover.ManagedObjectAggregateStoreBarrierProof;

internal static partial class ObjectAggregateStoreCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(ProofFixture f, string label)
        {
            HStmt[] hir = f.Hir.Statements.ToArray();
            Node[] native = f.Destination.Nodes.ToArray();
            Proof.Witness? proof = f.Record();
            Check(proof != null && f.Match(proof), label);
            Check(hir.SequenceEqual(f.Hir.Statements) && native.SequenceEqual(f.Destination.Nodes),
                label + " retains producer and stores");
            _positive++;
        }
        void Reject(string label, Action<ProofFixture> change, int kind = 2, bool cross = false)
        {
            var f = new ProofFixture(kind, cross: cross);
            Proof.Witness? proof = f.Record();
            Check(proof != null && f.Match(proof), "valid setup: " + label);
            change(f); Check(!f.Match(proof!), label); _negative++;
        }
        void RejectInitial(string label, Action<ProofFixture> change, int kind = 2, bool cross = false)
        {
            var f = new ProofFixture(kind, cross: cross); change(f);
            Proof.Witness? proof = f.Record();
            Check(proof == null || !f.Match(proof), label); _negative++;
        }
        Accept(new(0, inline: true), "8B inline source into reference owner");
        Accept(new(0), "8B original captured source into reference owner");
        Accept(new(1), "16B reference-low and short-high full field suffix");
        Accept(new(2), "16B scalar-low and reference-high original high-first stores");
        Accept(new(2, reverse: false), "16B original low-first stores");
        Accept(new(2, whole: true), "already retained whole 16B field assignment");
        Accept(new(2, cross: true), "existing producer snapshot dominates separate null-check successor");
        var tail = new ProofFixture(1); tail.Mark.Op = Op.TailCall;
        Accept(tail, "void tail mark-only helper");

        Reject("unknown builder binding", f => f.Bound = false);
        Reject("different ABI architecture", f => f.Function.Regs = RegisterModel.Win64);
        Reject("producer removed", f => f.Entry.Nodes.Remove(f.Producer));
        Reject("producer is tail", f => f.Producer.Op = Op.TailCall);
        Reject("producer target changed", f => ((CallInfo)f.Producer.Aux!).Target += 4);
        Reject("producer indirect", f => ((CallInfo)f.Producer.Aux!).Indirect = true);
        Reject("producer intrinsic", f => ((CallInfo)f.Producer.Aux!).Intrinsic = "unknown");
        Reject("producer no-return", f => ((CallInfo)f.Producer.Aux!).NoReturn = true);
        Reject("producer slots changed", f => ((CallInfo)f.Producer.Aux!).Slots.Reverse());
        Reject("producer speculative identity changed", f =>
            ((CallInfo)f.Producer.Aux!).SpeculativeStackInputs = []);
        Reject("producer original PC changed", f => f.Producer.Addr += 4);
        Reject("source method replaced", f => f.Invocation.Method = f.Data.Caller);
        Reject("source return type changed", f => f.Data.Producer.ReturnType = f.Data.Base.Long);
        Reject("source method parameter changed", f => f.Data.Producer.Parameters[0].Type = f.Data.Base.Long);
        Reject("source method virtual", f => f.Data.Producer.Flags |= MethodDef.Virtual);
        Reject("source call virtual permission changed", f => f.Invocation.Virtual = true);
        Reject("source call constrained permission", f => f.Invocation.Constrained = f.Data.Base.Host.Sig);
        Reject("source alternatives changed", f => f.Invocation.Alternatives.Add(f.Data.Caller));
        Reject("source argument identity changed", f => f.Invocation.Arguments = [new HConst(null, f.Data.Base.Object)]);
        Reject("source HIR annotation changed", f => f.Invocation.Type = f.Data.Base.Long);
        Reject("source ABI unknown", f => f.Abi.Known = false);
        Reject("source ABI integer retag", f => f.Abi.Return = ReturnKind.Integer);
        Reject("source ABI wrong width", f => f.Abi.ReturnSize = 8);
        Reject("source ABI floating return", f => f.Abi.ReturnIsDouble = true);
        Reject("source ABI shared runtime", f => f.Abi.UsesFullySharedRuntime = true);
        Reject("source ABI shared return", f => f.Abi.UsesFullySharedReturnBuffer = true);
        Reject("source snapshot replaced", f => f.Produced!.Value = new HTypeExpr(HTypeOp.Default, f.Data.Type, null) { Type = f.Data.Type });
        Reject("source snapshot local changed", f => f.Snapshot!.Variable.Type = f.Data.Base.Long);
        Reject("source snapshot declared annotation changed", f => f.Snapshot!.Type = f.Data.Base.Long);
        Reject("source snapshot assignment moved", f =>
        { f.Emitted.Statements.Remove(f.Produced!); f.Emitted.Statements.Add(f.Produced!); });
        Reject("source snapshot original PC changed", f => f.Produced!.Address += 4);
        Reject("source local rewritten", f => f.Emitted.Statements.Insert(1,
            new HAssign(f.Snapshot!, new HTypeExpr(HTypeOp.Default, f.Data.Type, null) { Type = f.Data.Type })));
        Reject("source address escaped", f => f.Emitted.Statements.Insert(1,
            new HEval(new HAddressOf(f.Snapshot!) { Type = f.Data.Base.Model.Sigs.ByRef(f.Data.Type) })));
        Reject("source used as mutable struct receiver", f => f.Escape(receiver: true));
        Reject("source used as ref argument", f => f.Escape(receiver: false));
        Reject("duplicate producer HIR occurrence", f => f.Emitted.Statements.Insert(1, new HEval(f.Invocation)));
        Reject("source and destination scope differ", f => f.Destination.Scope = 2, cross: true);
        Reject("producer bypass edge", f => f.Bypass(), cross: true);
        Reject("producer block HIR scope changed", f => f.Emitted.Scope = 3, cross: true);
        Reject("original source block sequence changed", f => f.Emitted.Statements.Insert(0,
            new HEval(new HConst(0, f.Data.Base.Int))), cross: true);

        Reject("projection narrowed", f => f.Low.Type = VT.I32);
        Reject("projection lane swapped", f => f.Low.Imm = CallResult.IntReturn2);
        Reject("projection producer swapped", f => f.High!.In[0] = new Node { Op = Op.Call, Type = VT.None });
        Reject("projection dead", f => f.High!.Dead = true);
        Reject("projection missing from producer block", f => f.Entry.Nodes.Remove(f.High!));
        Reject("store removed", f => f.Destination.Nodes.Remove(f.Lanes[0].Store));
        Reject("store dead", f => f.Lanes[0].Store.Dead = true);
        Reject("store atomic auxiliary", f => f.Lanes[0].Store.Aux = "atomic");
        Reject("store native value swapped", f => f.Lanes[0].Store.In[1] = f.Low);
        Reject("store field offset changed", f => f.Lanes[0].Store.In[0] = f.At(40));
        Reject("store receiver changed", f => f.Lanes[0].Store.In[0] = new Node
            { Op = Op.Add, Type = VT.I64, In = [f.Argument, f.Constant(24)] });
        Reject("store original PC changed", f => f.Lanes[0].Store.Addr += 4);
        Reject("native store order changed", f =>
        { f.Destination.Nodes.Remove(f.Lanes[0].Store); f.Destination.Nodes.Insert(f.Destination.Nodes.IndexOf(f.Mark), f.Lanes[0].Store); });
        Reject("unknown call between original word stores", f => f.InsertBetween(new Node
            { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7000 } }));
        Reject("read between original word stores", f => f.InsertBetween(new Node
            { Op = Op.Load, Type = VT.I64, In = [f.NativeOwner] }));
        Reject("unknown effect before marker", f => f.BeforeMarker(new Node
            { Op = Op.Store, Type = VT.None, In = [f.At(40), f.Constant(0)] }));
        Reject("load before marker", f => f.BeforeMarker(new Node
            { Op = Op.Load, Type = VT.I64, In = [f.NativeOwner] }));
        Reject("partial HIR field suffix", f => f.Hir.Statements.Remove(f.Writes[0]));
        Reject("source field from wrong snapshot", f => ((HField)f.Writes[0].Value).Object =
            new HLocal(new HVar { Type = f.Data.Type }) { Type = f.Data.Type });
        Reject("source field metadata mismatch", f => ((HField)f.Writes[0].Value).Field = f.Data.Tag!);
        Reject("source value reinterpreted", f => f.Writes[0].Value =
            new HConv(HConvKind.I8, f.Writes[0].Value) { Type = f.Writes[0].Value.Type });
        Reject("destination root HArg changed", f => f.Owner.Index = 0);
        Reject("destination annotation changed", f => f.Target.Type = f.Data.Base.Long);
        Reject("destination declaring type changed", f => f.Target.DeclaringType = f.Data.Base.Token.Sig);
        Reject("destination field metadata offset changed", f => f.Data.Value.Offset += 8);
        Reject("owner metadata fields changed", f => f.Data.Base.Host.Fields = [f.Data.Value]);
        Reject("owner explicit layout", f => f.Data.Base.Host.Flags |= ModelType.ExplicitLayout);
        Reject("aggregate reference slot offset changed", f => f.Data.Reference.Offset = 16);
        Reject("aggregate reference metadata type changed", f => f.Data.Reference.Type = f.Data.Base.Long);
        Reject("aggregate scalar field changed", f => f.Data.Tag!.Type = f.Data.Base.Long);
        Reject("aggregate explicit overlap", f => f.Data.Base.Token.Flags |= ModelType.ExplicitLayout);
        Reject("marker targets scalar lane", f => f.Mark.In[0] = f.At(16));
        Reject("marker targets adjacent object field", f => f.Mark.In[0] = f.At(f.Data.Tail.Offset));
        Reject("marker native register slot changed", f => ((CallInfo)f.Mark.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("marker extra operand", f => f.Mark.In = [f.Mark.In[0], f.Constant(0)]);
        Reject("marker indirect", f => ((CallInfo)f.Mark.Aux!).Indirect = true);
        Reject("marker extra output consumed", f =>
        {
            var output = new Node { Op = Op.Proj, Type = VT.I64, In = [f.Mark],
                Imm = CallResult.IntReturn2, Block = f.Destination };
            f.Destination.Nodes.Add(output); f.Used.Add(output);
        });
        Reject("producer extra physical return consumed", f =>
        {
            var output = new Node { Op = Op.Proj, Type = VT.I32, In = [f.Producer],
                Imm = CallResult.FloatLane0, Block = f.Entry };
            f.Entry.Nodes.Add(output); f.Used.Add(output);
        });
        Reject("tail marker in nonvoid managed method", f =>
        { f.Mark.Op = Op.TailCall; f.ManagedVoid = false; });
        RejectInitial("initial annotated address arithmetic", f => f.Lanes[0].Store.In[0].Aux = "unknown");
        RejectInitial("initial annotated address literal", f => f.Lanes[0].Store.In[0].In[1].Aux = "unknown");
        RejectInitial("initial partial field copy", f => f.Hir.Statements.Remove(f.Writes[0]));
        RejectInitial("initial source double-definition", f => f.Emitted.Statements.Insert(1,
            new HAssign(f.Snapshot!, new HTypeExpr(HTypeOp.Default, f.Data.Type, null) { Type = f.Data.Type })));
        RejectInitial("initial source address escape", f => f.Escape(receiver: false));
        RejectInitial("initial duplicate producer", f => f.Emitted.Statements.Insert(1, new HEval(f.Invocation)));
        RejectInitial("initial wrong native lane-address pairing", f => f.Lanes[0].Store.In[0] = f.At(16));
        RejectInitial("initial source arithmetic", f => f.Writes[0].Value =
            new HBinary(HBinaryOp.Add, f.Writes[0].Value, new HConst(1, f.Data.Base.Int)) { Type = f.Writes[0].Value.Type });
        RejectInitial("initial aliasing object layout", f => f.Data.Tail.Offset = 16);
        RejectInitial("initial source producer not dominant", f => f.Bypass(), cross: true);
        RejectInitial("initial extra native effect", f => f.InsertBetween(new Node
            { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7000 } }));

        Console.WriteLine($"OBJECT_PROOF_PASS positive={_positive} negative={_negative} checks={_checks}");
        foreach (var f in new[] {
            new GraphFixture(0), new GraphFixture(0, returnResult: false),
            new GraphFixture(1), new GraphFixture(1, tail: true),
            new GraphFixture(2), new GraphFixture(2, highFirst: false),
            new GraphFixture(2, localOwner: true), new GraphFixture(2, crossNull: true),
            new GraphFixture(2, generic: true), new GraphFixture(2, generic: true, localOwner: true),
            new GraphFixture(2, sameStorePc: true), new GraphFixture(2, extraSourceUse: true) })
        {
            HMethod body = f.Build(); CheckGraph(f, body, true); _graphs++;
            if (!f.Generic) EmitAndRun(f, body);
        }
        foreach (var f in new[] {
            new GraphFixture(2, proved: false), new GraphFixture(2, wrongSlot: true),
            new GraphFixture(2, partial: true), new GraphFixture(2, mixed: true),
            new GraphFixture(2, gap: true), new GraphFixture(2, wrongLane: true),
            new GraphFixture(2, helperReturn: true), new GraphFixture(2, extraPhysical: true),
            new GraphFixture(2, generic: true, wrongDescriptorAddress: true),
            new GraphFixture(2, generic: true, missingDescriptor: true) })
        { CheckGraph(f, f.Build(), false); _graphs++; _negative++; }
        SharedMethodBodyCases();
        RunPhiOwnerCases();
        Console.WriteLine($"OBJECT_AGGREGATE_STORE_PASS positive={_positive} negative={_negative} graphs={_graphs} clr={_runtime} checks={_checks}");
    }

    private sealed class Data
    {
        internal readonly SingleReferenceMetadata Base = new();
        internal readonly TypeSig Type, Void;
        internal readonly FieldDef Reference, Value, Tail, Other;
        internal readonly FieldDef? Tag;
        internal readonly int Kind, Size, ReferenceAt;
        internal readonly MethodDef Caller, Producer;
        internal readonly MethodInst? Instance;
        internal Data(int kind, bool generic = false, bool returnResult = true)
        {
            Kind = kind; Size = kind == 0 ? 8 : 16; ReferenceAt = kind == 2 ? 8 : 0;
            Type = Base.Token.Sig; Void = Base.Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            Reference = Base.Token.Fields[0]; Reference.Offset = 16 + ReferenceAt;
            if (kind > 0)
            {
                Tag = new FieldDef { Index = 90, Name = "Tag", DeclaringType = Base.Token,
                    Type = kind == 1 ? Base.Model.Sigs.Primitive(Il2CppTypeEnum.I2) : Base.Int,
                    Offset = kind == 1 ? 24 : 16, Attrs = 6 };
                Base.Token.Fields = kind == 1 ? [Reference, Tag] : [Tag, Reference];
            }
            Value = new FieldDef { Index = 91, Name = "Value", DeclaringType = Base.Host, Type = Type, Offset = 16, Attrs = 6 };
            Tail = new FieldDef { Index = 92, Name = "Tail", DeclaringType = Base.Host, Type = Base.Int, Offset = 16 + Size, Attrs = 6 };
            Other = new FieldDef { Index = 93, Name = "Other", DeclaringType = Base.Host, Type = Base.Host.Sig, Offset = 24 + Size, Attrs = 6 };
            Base.Host.Fields = [Value, Tail, Other];
            Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Base.Host, Flags = 6,
                ReturnType = returnResult ? Type : Void,
                Parameters = [new ParamDef { Position = 0, Name = "input", Type = Base.Object }] };
            Producer = new MethodDef { Index = 1, Name = "Produce", DeclaringType = Base.Host,
                Flags = 6 | MethodDef.Static, Address = generic ? 0UL : 0x2000UL, ReturnType = Type,
                Parameters = [new ParamDef { Position = 0, Name = "input", Type = Base.Object }] };
            if (generic)
            {
                var parameter = new Rewind.Model.GenericParam { Index = 94, Name = "T", Position = 0,
                    IsMethodParameter = true, OwnerMethod = Producer };
                Producer.GenericParameters = [parameter];
                Instance = new MethodInst { Method = Producer, SpecIndex = 0, Address = 0x2000, MethodArguments = [Base.Object] };
                Base.Model.MethodInsts = [Instance]; Base.Model.InstsByAddress.Add(0x2000, [Instance]);
                var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Private)!.GetValue(Base.Model)!;
                usages[0x3000] = new MetadataUsage(UsageKind.MethodRef, 0) { Method = Producer, MethodInst = Instance };
            }
            else Base.Model.MethodsByAddress.Add(Producer.Address, [Producer]);
            Base.Host.Methods = [Caller, Producer]; Base.Model.Methods = [Caller, Producer];
            Base.Model.Fields = [.. Base.Host.Fields, .. Base.Token.Fields, .. Base.Wrapper.Fields, .. Base.State.Fields];
        }
    }

    private sealed class ProofFixture
    {
        internal readonly Data Data;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Entry = new() { Id = 0 }, Destination;
        internal readonly HBlock Emitted = new() { Id = 0 }, Hir;
        internal readonly HMethod Body;
        internal readonly HArg Owner;
        internal readonly HField Target;
        internal readonly HLocal? Snapshot;
        internal readonly HAssign? Produced;
        internal readonly HCall Invocation;
        internal readonly MethodAbi Abi;
        internal readonly Node NativeOwner, Argument, Producer, Low, Mark;
        internal readonly Node? High;
        internal readonly Proof.Lane[] Lanes;
        internal readonly HAssign[] Writes;
        internal readonly HashSet<Node> Used = [];
        internal readonly LayoutCalculator Layouts;
        internal bool Bound = true, ManagedVoid = true;

        internal ProofFixture(int kind, bool cross = false, bool reverse = true, bool inline = false, bool whole = false)
        {
            Data = new(kind, returnResult: false); Layouts = new(Data.Base.Model);
            Destination = cross ? new Block { Id = 1 } : Entry;
            Hir = cross ? new HBlock { Id = 1 } : Emitted;
            Body = new HMethod { Method = Data.Caller };
            Function.Blocks.Add(Entry); Body.Blocks.Add(Emitted);
            if (cross)
            {
                Function.Blocks.Add(Destination); Body.Blocks.Add(Hir);
                Entry.Succs.Add(Destination); Destination.Preds.Add(Entry);
            }
            Owner = new HArg(-1) { Type = Data.Base.Host.Sig };
            Target = new HField { Object = Owner, Field = Data.Value, DeclaringType = Data.Base.Host.Sig, Type = Data.Type };
            NativeOwner = new Node { Op = Op.Param, Type = VT.I64, Imm = 0 };
            Argument = new Node { Op = Op.Param, Type = VT.I64, Imm = 1 };
            Function.Params[0] = NativeOwner; Function.Params[1] = Argument;
            Invocation = new HCall { Method = Data.Producer, Arguments = [new HArg(0) { Type = Data.Base.Object }], Type = Data.Type };
            Abi = new Aapcs64Abi(Data.Base.Model, Layouts).For(Data.Producer, [], []);
            Producer = new Node { Op = Op.Call, Type = VT.None, Block = Entry, Addr = 0x1004,
                In = [Argument, Constant(0)], Aux = new CallInfo { Target = 0x2000,
                    Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] } };
            Low = new Node { Op = Op.Proj, Type = VT.I64, Block = Entry, Addr = 0x1004,
                In = [Producer], Imm = CallResult.IntReturn };
            Entry.Nodes.AddRange([Producer, Low]);
            if (Data.Size == 16)
            {
                High = new Node { Op = Op.Proj, Type = VT.I64, Block = Entry, Addr = 0x1004,
                    In = [Producer], Imm = CallResult.IntReturn2 }; Entry.Nodes.Add(High);
            }
            if (!inline)
            {
                Snapshot = new HLocal(new HVar { Type = Data.Type, AddressTaken = true }) { Type = Data.Type };
                Body.Locals.Add(Snapshot.Variable);
                Produced = new HAssign(Snapshot, Invocation) { Address = Producer.Addr };
                Emitted.Statements.Add(Produced);
            }
            if (cross)
            {
                Entry.Nodes.Add(new Node { Op = Op.Jump, Type = VT.None, Block = Entry, Addr = 0x1010 });
                Emitted.Statements.Add(new HJump(Hir) { Address = 0x1010 });
            }
            int[] offsets = Data.Size == 8 ? [0] : reverse && kind == 2 ? [8, 0] : [0, 8];
            var lanes = new List<Proof.Lane>(); var writes = new List<HAssign>();
            foreach (int offset in offsets)
            {
                Node projection = offset == 0 ? Low : High!;
                var store = new Node { Op = Op.Store, Type = VT.None, Block = Destination,
                    Addr = 0x1080 + (ulong)lanes.Count * 4, In = [At(16 + offset), projection] };
                Destination.Nodes.Add(store); lanes.Add(new(store, projection, offset));
                if (inline) writes.Add(new HAssign(Target, Invocation) { Address = store.Addr });
                else if (!whole)
                {
                    foreach (FieldDef field in Data.Base.Token.Fields.Where(f => (f.Offset - 16) / 8 == offset / 8))
                        writes.Add(new HAssign(Field(Target, field), Field(Snapshot!, field)) { Address = store.Addr });
                }
            }
            if (whole) writes.Add(new HAssign(Target, Snapshot!) { Address = lanes[^1].Store.Addr });
            Lanes = lanes.ToArray(); Writes = writes.ToArray(); Hir.Statements.AddRange(Writes);
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Destination, Addr = 0x10F0,
                In = [At(16 + Data.ReferenceAt)], Aux = new CallInfo { Target = HirFixture.Barrier,
                    Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Destination.Nodes.Add(Mark);
        }
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(long offset) => new() { Op = Op.Add, Type = VT.I64, In = [NativeOwner, Constant(offset)] };
        internal HField Field(HExpr root, FieldDef field) => new()
            { Object = root, Field = field, DeclaringType = Data.Type, Type = field.Type };
        internal Proof.Witness? Record() => Proof.Record(Function, new Cfg(Function), Body, Hir, Target, NativeOwner,
            new Proof.Source(Producer, Invocation, Abi, Emitted, Snapshot, Produced), Lanes, Writes, Layouts, Data.Base.Model.Sigs,
            () => Bound && Function.Params.TryGetValue(0, out Node? owner) && ReferenceEquals(owner, NativeOwner));
        internal bool Match(Proof.Witness proof) => Proof.CanElide(proof, Mark, Mark.In.FirstOrDefault(), Hir, ManagedVoid, Used.Contains);
        internal void BeforeMarker(Node node)
        { node.Block = Destination; Destination.Nodes.Insert(Destination.Nodes.IndexOf(Mark), node); }
        internal void InsertBetween(Node node)
        { node.Block = Destination; Destination.Nodes.Insert(Destination.Nodes.IndexOf(Lanes[^1].Store), node); }
        internal void Bypass()
        {
            var entry = new Block { Id = 2 };
            Function.Blocks.Insert(0, entry); entry.Succs.AddRange([Entry, Destination]);
            Entry.Preds.Add(entry); Destination.Preds.Add(entry);
            entry.Nodes.Add(new Node { Op = Op.Branch, Type = VT.None, Block = entry,
                In = [new Node { Op = Op.Param, Type = VT.I1, Imm = 3 }] });
        }
        internal void Escape(bool receiver)
        {
            var method = new MethodDef { Name = "Escape", DeclaringType = receiver ? Data.Base.Token : Data.Base.Host,
                Flags = (ushort)(6 | (receiver ? 0 : MethodDef.Static)), ReturnType = Data.Void,
                Parameters = receiver ? [] : [new ParamDef { Position = 0, Type = Data.Base.Model.Sigs.ByRef(Data.Type) }] };
            Emitted.Statements.Insert(1, new HEval(new HCall { Method = method, This = receiver ? Snapshot : null,
                Arguments = receiver ? [] : [Snapshot!], Type = Data.Void }));
        }
    }

    private sealed class GraphFixture
    {
        internal readonly Data Data;
        internal readonly bool CrossNull, LocalOwner, Generic, Tail, ReturnResult, ExtraSourceUse;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1200 };
        internal readonly MethodDef? NullConstructor;
        internal readonly ProgramAnalysis Analysis;
        internal readonly ulong ProducerPc, MarkerPc;
        internal readonly string Description;
        internal GraphFixture(int kind, bool proved = true, bool wrongSlot = false, bool partial = false,
            bool mixed = false, bool gap = false, bool wrongLane = false, bool helperReturn = false,
            bool extraPhysical = false, bool generic = false, bool wrongDescriptorAddress = false,
            bool missingDescriptor = false, bool localOwner = false, bool crossNull = false,
            bool highFirst = true, bool sameStorePc = false, bool tail = false, bool returnResult = true,
            bool extraSourceUse = false)
        {
            CrossNull = crossNull; LocalOwner = localOwner || crossNull; Generic = generic;
            Tail = tail; ReturnResult = returnResult && !tail && !helperReturn && !extraPhysical;
            ExtraSourceUse = extraSourceUse;
            Data = new(kind, generic, ReturnResult);
            Description = $"kind={kind} size={Data.Size} refAt={Data.ReferenceAt} owner={(LocalOwner ? "HLocal" : "this")} " +
                $"generic={generic} crossNull={crossNull} tail={tail} return={ReturnResult} highFirst={highFirst} " +
                $"sameStorePc={sameStorePc} extraSourceUse={extraSourceUse} proved={proved} wrongSlot={wrongSlot} " +
                $"partial={partial} mixed={mixed} gap={gap} wrongLane={wrongLane} helperReturn={helperReturn} " +
                $"extraPhysical={extraPhysical} wrongDescriptorAddress={wrongDescriptorAddress} missingDescriptor={missingDescriptor}";
            if (helperReturn || extraPhysical) Data.Caller.ReturnType = Data.Base.Long;
            if (wrongDescriptorAddress) Data.Instance!.Address += 4;
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            if (crossNull)
            {
                var exception = new ModelType { Index = Data.Base.Model.Types.Max(t => t.Index) + 1,
                    Name = "NullReferenceException", Namespace = "System", Flags = 1,
                    Assembly = Data.Base.Model.FindType("System.Exception")!.Assembly,
                    BaseType = Data.Base.Model.FindType("System.Exception")!.Sig };
                exception.Sig = Data.Base.Model.Sigs.TypeDef(exception);
                NullConstructor = new MethodDef { Index = 2, Name = ".ctor", DeclaringType = exception,
                    Flags = 6, ReturnType = Data.Void, Parameters = [] }; exception.Methods = [NullConstructor];
                Data.Base.Model.Types = [.. Data.Base.Model.Types, exception];
                Data.Base.Model.Methods = [.. Data.Base.Model.Methods, NullConstructor];
                var registry = (Dictionary<string, ModelType>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Data.Base.Model)!;
                registry.Add(exception.ReflectionName, exception);
                helpers.Add(0x8000, new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "exact original null failure"));
            }
            Analysis = new(Data.Base.Model, helpers);
            var block = new Block { Id = 0, Start = 0x1000, End = crossNull ? 0x1080UL : 0x1200UL };
            Function.Blocks.Add(block);
            Node Param(int register)
            { Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n; }
            Node Add(Op op, VT type, params Node[] inputs)
            { Node n = Function.NewNode(op, type, block, inputs); n.Addr = block.Start + (ulong)(block.Nodes.Count + 1) * 4; block.Nodes.Add(n); return n; }
            Node Constant(long value, VT type = VT.I64)
            { Node n = Function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
            Node At(Node root, long offset) => Add(Op.Add, VT.I64, root, Constant(offset));
            Node receiver = Param(0), argument = Param(1);
            Node owner = LocalOwner ? Add(Op.Load, VT.I64, At(receiver, Data.Other.Offset)) : receiver;
            // HirBuilder consumes normalized IR. Normalizer.CanonicalizeSlotLoads
            // gives this registered immutable MethodInfo slot a SlotValue node;
            // an unnormalized absolute Load bypasses ResolveUsageSlot entirely.
            Node descriptor;
            if (generic && !missingDescriptor)
            {
                descriptor = Function.NewNode(Op.SlotValue, VT.I64, null);
                descriptor.Imm = 0x3000;
            }
            else descriptor = Constant(0);
            Node producer = Add(Op.Call, VT.None, argument, descriptor); ProducerPc = producer.Addr;
            producer.Aux = new CallInfo { Target = 0x2000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            Node low = Add(Op.Proj, VT.I64, producer); low.Imm = CallResult.IntReturn;
            Node? high = null;
            if (Data.Size == 16)
            {
                Node parent = producer;
                if (mixed)
                {
                    parent = Add(Op.Call, VT.None, argument, descriptor);
                    parent.Aux = new CallInfo { Target = 0x2000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
                }
                high = Add(Op.Proj, VT.I64, parent); high.Imm = CallResult.IntReturn2;
            }
            Node? extra = null;
            if (extraPhysical) { extra = Add(Op.Proj, VT.I64, producer); extra.Imm = CallResult.FloatLane0; }
            Block? failed = null;
            if (crossNull)
            {
                Node nullTest = Add(Op.CmpEq, VT.I1, owner, Constant(0)); Add(Op.Branch, VT.None, nullTest);
                var success = new Block { Id = 1, Start = 0x1080, End = 0x1100 };
                failed = new Block { Id = 2, Start = 0x1100, End = 0x1200 };
                block.Succs.AddRange([failed, success]); failed.Preds.Add(block); success.Preds.Add(block);
                Function.Blocks.AddRange([success, failed]); block = success;
            }
            int[] order = Data.Size == 8 ? [0] : highFirst && kind == 2 ? [8, 0] : [0, 8];
            ulong storePc = 0;
            foreach (int offset in order)
            {
                if (partial && offset == 0) continue;
                Node value = offset == 0 ? low : high!;
                if (wrongLane && offset == 8) value = low;
                Node store = Add(Op.Store, VT.None, At(owner, 16 + offset), value);
                if (sameStorePc)
                {
                    if (storePc == 0) storePc = store.Addr;
                    else store.Addr = storePc;
                }
            }
            if (gap) Add(Op.Store, VT.None, At(owner, Data.Tail.Offset), Constant(1, VT.I32));
            Node mark = Add(tail ? Op.TailCall : Op.Call, VT.None, At(owner, wrongSlot ? 16 : 16 + Data.ReferenceAt));
            MarkerPc = mark.Addr;
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            if (!tail)
            {
                if (helperReturn)
                { extra = Add(Op.Proj, VT.I64, mark); extra.Imm = CallResult.IntReturn2; }
                Add(Op.Store, VT.None, At(owner, Data.Tail.Offset), Constant(77, VT.I32));
                if (extraSourceUse && high != null)
                {
                    // The old physical x1 is still consumed by the managed return,
                    // and its scalar field remains visible in the destination.
                    Add(Op.Store, VT.None, At(owner, Data.Tail.Offset), Add(Op.Trunc, VT.I32, low));
                }
                Add(Op.Return, VT.None, helperReturn || extraPhysical ? [extra!] :
                    ReturnResult ? high == null ? [low] : [low, high] : []);
            }
            if (failed != null)
            {
                block = failed; Node thrown = Add(Op.Call, VT.None);
                thrown.Aux = new CallInfo { Target = 0x8000, NoReturn = true };
                Add(Op.Unreachable, VT.None);
            }
        }
        internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Data.Caller,
            Abi = Analysis.Abi.For(Data.Caller, [], []), Function = Function,
            Normalization = new NormalizeResult() }).Build();
    }

    private static void CheckGraph(GraphFixture f, HMethod body, bool accepted)
    {
        int markers = 0, producers = 0;
        foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
            FinallyFolding.Visit(statement, e =>
            {
                if (e is HOpaque { Text: "WriteBarrier" }) markers++;
                if (e is HCall call && ReferenceEquals(call.Method, f.Data.Producer)) producers++;
            });
        string note = $"object aggregate store barrier ({(f.Data.Size == 8 ? "single call result" : "paired call result")}, {f.Data.Type.DisplayName}): 0x{f.MarkerPc:X}";
        void GraphCheck(bool condition, string label)
        {
            if (!condition)
            {
                string statements = string.Join("\n", body.Blocks.SelectMany(b =>
                    b.Statements.Select((s, i) => $"B{b.Id}[{i}] scope={b.Scope} pc=0x{s.Address:X} {s.GetType().Name}")));
                throw new InvalidOperationException(label + "\n" +
                    $"OBJECT_GRAPH {f.Description} producerPC=0x{f.ProducerPc:X} markerPC=0x{f.MarkerPc:X}\n" +
                    $"expectedAccepted={accepted} markers={markers} producers={producers} " +
                    $"exactNotes={body.Notes.Count(n => n == note)} proofPositive={_positive} proofNegative={_negative} " +
                    $"completedGraphs={_graphs} completedClr={_runtime}\n" +
                    "expectedNote=" + note + "\nNotes=" + string.Join(" | ", body.Notes) +
                    "\nProblems=" + string.Join(" | ", body.Problems) +
                    "\nSiteProblems=" + string.Join(" | ", body.SiteProblems) +
                    "\nStatements:\n" + statements + "\nHIR:\n" + HirPrinter.Canonical(body));
            }
            Check(true, label);
        }
        GraphCheck(body.Notes.Count(n => n == note) == (accepted ? 1 : 0), "actual helper hook exact-PC acceptance note");
        if (!accepted) { GraphCheck(markers > 0, "unproved graph retains marker"); return; }
        GraphCheck(markers == 0 && body.Problems.Count == 0, "actual builder graph clean");
        GraphCheck(producers == 1, "actual builder preserves one original producer");
        if (f.CrossNull)
        {
            GraphCheck(body.Blocks.Any(b => b.Statements.Any(s => s is HBranch)), "original null branch remains");
            int producingBlock = body.Blocks.FindIndex(b => b.Statements.Any(s =>
            { bool found = false; FinallyFolding.Visit(s, e => { if (e is HCall c && ReferenceEquals(c.Method, f.Data.Producer)) found = true; }); return found; }));
            GraphCheck(producingBlock >= 0 && body.Blocks[producingBlock].Statements.Any(s => s is HBranch or HJump),
                "source still precedes the original null-check path");
        }
    }
}
