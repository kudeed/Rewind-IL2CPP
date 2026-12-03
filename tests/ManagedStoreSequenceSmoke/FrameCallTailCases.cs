using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using Proof = Rewind.Analysis.Recover.ManagedRetainedReferenceStoreBarrierProof;
using LaneProof = Rewind.Analysis.Recover.ManagedAggregateReferenceLaneProof;
using FrameState = Rewind.Analysis.Recover.ManagedFrameSingleReferenceCopyBarrierProof.FrameState;

internal static partial class FrameCallTailCases
{
    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool value, string name) { checks++; if (!value) throw new InvalidOperationException(name); }
        void Accept(string name, Action<Fixture>? change = null)
        {
            var f = new Fixture(); change?.Invoke(f); f.Record();
            Check(f.Lane != null, name + ": retained source lane");
            Check(f.Reference != null, name + ": typed reference store");
            Check(f.Witness != null, name + ": complete call-tail proof");
            Check(f.Match(), name + ": original mark elides");
            Check(f.Hir.Statements.SequenceEqual(new HStmt[] { f.Source, f.Assignments[0], f.Assignments[1] }) &&
                f.Block.Nodes.Where(n => n.Op == Op.Store).SequenceEqual(f.Stores), name + ": original effects retained");
            positive++;
        }
        void Before(string name, Action<Fixture> change)
        {
            var f = new Fixture(); change(f); f.Record();
            Check(f.Witness == null || !f.Match(), name); negative++;
        }
        void After(string name, Action<Fixture> change)
        {
            var f = new Fixture(); Check(f.Witness != null, name + ": initial proof");
            change(f); Check(!f.Match(), name); negative++;
        }
        Accept("ordinary direct pair and nonzero canonical short tail");
        Accept("explicit typed numeric owner", f => f.Types[f.TailOffset] = f.Long);
        Accept("complete raw numeric owner", f => f.RawCells[f.TailOffset] = 8);
        Accept("independently split logical cells", f => f.MoveTargets(-512, -1024));
        Accept("unused void tail marker", f => { f.ManagedVoid = true; f.Mark.Op = Op.TailCall; });

        Before("no first store", f => f.Block.Nodes.Remove(f.Stores[0]));
        Before("no high store", f => f.Block.Nodes.Remove(f.Stores[1]));
        Before("wrong high return lane", f => f.High.Imm = CallResult.IntReturn);
        Before("high return truncated", f => f.High.Type = VT.I32);
        Before("high store takes low reference", f => f.Stores[1].In[1] = f.Low);
        Before("high projection belongs to another call", f => f.High.In[0] = new Node { Op = Op.Call, Type = VT.None });
        Before("high projection in another block", f => f.High.Block = f.Other);
        Before("different store instruction", f => { f.Stores[1].Addr += 4; f.Assignments[1].Address += 4; });
        Before("store before producer PC", f => { f.Stores[0].Addr = f.Stores[1].Addr = 0xFFC; f.Assignments[0].Address = f.Assignments[1].Address = 0xFFC; });
        Before("stores reordered", f => (f.Block.Nodes[3], f.Block.Nodes[4]) = (f.Block.Nodes[4], f.Block.Nodes[3]));
        Before("unknown effect between pair stores", f => f.BeforeTail(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7777 } }));
        Before("extra native read between pair stores", f => f.BeforeTail(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(-8)] }));
        Before("another highword consumer", f => f.Other.Nodes.Add(new Node { Op = Op.Trunc, Type = VT.I16, Block = f.Other, In = [f.High] }));
        Before("real Phi consumes highword", f => f.Other.Phis.Add(new Node { Op = Op.Phi, Type = VT.I64, Block = f.Other, In = [f.High, f.High] }));
        Before("duplicate high return projection", f => f.Other.Nodes.Add(new Node { Op = Op.Proj, Type = VT.I64, Block = f.Other, In = [f.Producer], Imm = CallResult.IntReturn2 }));
        Before("high projection only in Phi collection", f => { f.Block.Nodes.Remove(f.High); f.Other.Phis.Add(f.High); });
        Before("reference and tail overlap", f => f.MoveTargets(-32, -32));
        Before("unaligned tail", f => f.MoveTargets(-32, -20));
        Before("positive logical tail", f => f.MoveTargets(-32, 8));
        Before("missing typed GC owner", f => f.Types.Remove(f.FirstOffset));
        Before("wrong GC owner", f => f.Types[f.FirstOffset] = f.Long);
        Before("wrong numeric owner", f => f.Types[f.TailOffset] = f.Object);
        Before("wrong exact numeric key", f => { f.Variables.Remove((f.TailOffset, f.Long.Key)); f.Variables[(f.TailOffset, f.Object.Key)] = f.Targets[1].Variable; });
        Before("same numeric HVar under second key", f => f.Variables[(f.TailOffset, f.Object.Key)] = f.Targets[1].Variable);
        Before("same numeric HVar at later offset", f => f.Variables[(-8, f.Long.Key)] = f.Targets[1].Variable);
        Before("same GC HVar at earlier offset", f => f.Variables[(-48, f.Object.Key)] = f.Targets[0].Variable);
        Before("tail overlaps typed aggregate", f => f.Types[-40] = f.Data.Pair.Sig);
        Before("tail overlaps another variable", f => f.Variables[(-28, f.Long.Key)] = new HVar { Type = f.Long, AddressTaken = true });
        Before("raw alias overlaps GC cell", f => f.RawCells[-36] = 8);
        Before("partial raw tail", f => f.RawCells[f.TailOffset] = 4);
        Before("typed tail also has raw owner", f => { f.Types[f.TailOffset] = f.Long; f.RawCells[f.TailOffset] = 8; });
        Before("unknown raw extent", f => f.RawCells[-80] = 0);
        Before("GC conflict", f => f.Conflicts.Add(f.FirstOffset));
        Before("scalar conflict", f => f.ScalarConflicts.Add(f.TailOffset));
        Before("numeric target not address owned", f => f.Targets[1].Variable.AddressTaken = false);
        Before("numeric declaration differs", f => f.Targets[1].Variable.Type = f.ULong);
        Before("numeric annotation differs", f => f.Targets[1].Type = f.ULong);
        Before("tail replaced by constant", f => f.Assignments[1].Value = new HConst(0L, f.Long));
        Before("tail sign extension", f => f.Value.Kind = HConvKind.I8);
        Before("tail byte truncation", f => f.Bits.Kind = HConvKind.U1);
        Before("wrong outer conversion type", f => f.Value.Type = f.Long);
        Before("wrong inner conversion type", f => f.Bits.Type = f.Short);
        Before("tail from unrelated aggregate local", f => f.Token.Object = new HLocal(new HVar { Type = f.Data.Pair.Sig, AddressTaken = true }) { Type = f.Data.Pair.Sig });
        Before("tail receiver annotation missing", f => f.TailReceiver.Type = null);
        Before("tail source unsigned", f => f.Data.TokenField.Type = f.UShort);
        Before("tail raw offset incorrect", f => f.Data.TokenField.Offset = 25);
        Before("source raw extent larger", f => f.Data.Pair.Sizes = new RawTypeSizes(40, -1, 0, 0));
        Before("extra unrepresented source field", f => f.Data.Pair.Fields = [.. f.Data.Pair.Fields, new FieldDef { Index = 99, Name = "Extra", DeclaringType = f.Data.Pair, Type = f.Short, Offset = 26, Attrs = 6 }]);
        Before("extra source reference", f => f.Data.Pair.Fields = [.. f.Data.Pair.Fields, new FieldDef { Index = 99, Name = "Extra", DeclaringType = f.Data.Pair, Type = f.Object, Offset = 24, Attrs = 6 }]);
        Before("wrong tail parts width", f => f.HighParts.Size = 4);
        Before("wrong tail part width", f => f.HighParts.Parts[0] = f.HighParts.Parts[0] with { Size = 8 });
        Before("wrong tail part offset", f => f.HighParts.Parts[0] = f.HighParts.Parts[0] with { Offset = 2 });
        Before("extra tail part", f => f.HighParts.Parts.Add(new Part(2, 2, new HConst(0, f.Short))));
        Before("unbound source semantic", f => f.LowSemantic = new SVal(f.ReferenceField));
        Before("unbound tail semantic", f => f.HighSemantic = new SVal(f.Value));
        Before("different HIR tail PC", f => f.Assignments[1].Address += 4);
        Before("extra retained HIR statement", f => f.Hir.Statements.Insert(2, new HAssign(f.Targets[1], new HConst(1L, f.Long))));
        Before("different native scope", f => f.Block.Scope = 1);
        Before("different HIR scope", f => f.Hir.Scope = 1);
        Before("virtual producer", f => f.Invocation.Virtual = true);
        Before("cached full ABI position differs", f => f.Abi.Params[0] = f.Abi.Params[0] with { Position = 3 });
        Before("cached full ABI role differs", f => f.Abi.Params[0] = f.Abi.Params[0] with { Role = ParamRole.Argument });
        Before("cached full ABI has extra input", f => f.Abi.Params.Add(new(ParamRole.Argument, 0, f.Long, PassKind.Integer, 1, false, 8)));
        Before("cached return ABI differs", f => f.Abi.ReturnSize = 8);
        Before("initial stale parameter layout", f => f.StaleParameterLayout());
        Before("marker addresses tail instead of GC", f => f.Mark.In[0] = f.Stores[1].In[0]);
        Before("marker has value type", f => f.Mark.Type = VT.I64);
        Before("marker has two inputs", f => f.Mark.In = [f.Mark.In[0], f.Mark.In[0]]);
        Before("marker uses wrong ABI register", f => ((CallInfo)f.Mark.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Before("indirect marker", f => ((CallInfo)f.Mark.Aux!).Indirect = true);
        Before("noreturn marker", f => ((CallInfo)f.Mark.Aux!).NoReturn = true);
        Before("nonvoid tail marker", f => { f.Mark.Op = Op.TailCall; f.ManagedVoid = false; });
        Before("effect after stores", f => f.BeforeMark(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7777 } }));
        Before("used marker return in other block", f => f.LiveReturn(false));
        Before("marker result consumed through Phi", f => f.LiveReturn(true));
        Before("marker projection in Phi collection", f =>
        {
            var result = new Node { Op = Op.Proj, Type = VT.I64, Block = f.Other, Imm = CallResult.IntReturn, In = [f.Mark] };
            f.Other.Phis.Add(result); f.Used.Add(result);
        });

        After("source raw metadata changes", f => f.Data.TokenField.Offset = 26);
        After("source method parameter array changes", f => f.Data.Producer.Parameters = [new ParamDef { Index = 0, Position = 0, Type = f.Long }]);
        After("source call target changes", f => ((CallInfo)f.Producer.Aux!).Target += 4);
        After("source ABI changes", f => f.Abi.Params[0] = f.Abi.Params[0] with { Position = 4 });
        After("high projection changes", f => f.High.Imm = CallResult.IntReturn);
        After("tail address node changes", f => f.Stores[1].In[0] = f.At(-24));
        After("tail source expression changes", f => f.Bits.Operand = new HConst((short)0, f.Short));
        After("tail parts list identity changes", f => f.HighParts.Parts = f.HighParts.Parts.ToList());
        After("tail semantic identity changes", f => f.HighSemantic = new SParts(f.HighParts.Parts, 8));
        After("typed owner inserted", f => f.Types[-40] = f.Data.Pair.Sig);
        After("numeric alias inserted", f => f.Variables[(-8, f.Long.Key)] = f.Targets[1].Variable);
        After("frame conflict inserted", f => f.Conflicts.Add(f.FirstOffset));
        After("scalar conflict inserted", f => f.ScalarConflicts.Add(f.TailOffset));
        After("tail annotation changes", f => f.Targets[1].Type = f.ULong);
        After("unknown effect inserted", f => f.BeforeTail(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7777 } }));
        After("highword Phi inserted", f => f.Other.Phis.Add(new Node { Op = Op.Phi, Type = VT.I64, Block = f.Other, In = [f.High, f.High] }));
        After("marker return Phi inserted", f => f.LiveReturn(true));
        After("builder binding stale", f => f.Bound = false);
        var graph = RunGraphs(Check);
        Console.WriteLine($"FRAME_CALL_TAIL_SMOKE_PASS positive={positive} negative={negative} hir_graphs={graph.Graphs} generated_il_runtime_cases={graph.Runtime} checks={checks}");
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
            var sigs = Model.Sigs; Reference = sigs.Primitive(Il2CppTypeEnum.Object);
            Pair = new ModelType { Index = Model.Types.Length, Name = "ReferencePair", Namespace = "ClosedCopyFixture",
                Assembly = Base.State.Assembly, Flags = 9, IsValueType = true, BaseType = Base.State.BaseType,
                Sizes = new RawTypeSizes(32, -1, 0, 0) };
            Pair.Sig = sigs.TypeDef(Pair);
            SourceField = new FieldDef { Index = 20, Name = "Source", DeclaringType = Pair, Type = Reference, Offset = 16, Attrs = 6 };
            TokenField = new FieldDef { Index = 21, Name = "Token", DeclaringType = Pair,
                Type = sigs.Primitive(Il2CppTypeEnum.I2), Offset = 24, Attrs = 6 };
            Pair.Fields = [SourceField, TokenField];
            Model.Types = [.. Model.Types, Pair]; Model.Fields = [.. Model.Fields, SourceField, TokenField];
            Producer = new MethodDef { Index = 0, Name = "Produce", DeclaringType = Base.State,
                ReturnType = Pair.Sig, Flags = MethodDef.Static | 6, Address = 0x2000 };
            Caller = new MethodDef { Index = 1, Name = "CopyCallTail", DeclaringType = Base.State,
                ReturnType = Reference, Flags = MethodDef.Static | 6, Address = 0x1000 };
            Base.State.Methods = [Producer, Caller]; Model.Methods = [Producer, Caller];
            Model.MethodsByAddress.Add(Producer.Address, [Producer]);
        }
    }

    private sealed class Fixture
    {
        internal readonly Metadata Data = new();
        internal readonly LayoutCalculator Layouts;
        internal readonly TypeSig Object, Short, UShort, Long, ULong;
        internal readonly Function Function = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0 }, Other = new() { Id = 1 };
        internal readonly HBlock Hir = new();
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
        internal readonly Node Producer, Low, High, Mark;
        internal readonly Node[] Stores;
        internal readonly HLocal Receiver, TailReceiver;
        internal readonly HLocal[] Targets;
        internal readonly HCall Invocation;
        internal readonly HField ReferenceField, Token;
        internal readonly HAssign Source;
        internal readonly HAssign[] Assignments;
        internal readonly HConv Value, Bits;
        internal readonly SParts LowParts, HighParts;
        internal Sem LowSemantic, HighSemantic;
        internal MethodAbi Abi;
        internal readonly Dictionary<int, TypeSig> Types = [];
        internal readonly Dictionary<(int Offset, string TypeKey), HVar> Variables = [];
        internal readonly Dictionary<int, int> RawCells = [];
        internal readonly HashSet<int> Conflicts = [], ScalarConflicts = [];
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true, ManagedVoid;
        internal int FirstOffset = -32, TailOffset = -24;
        internal LaneProof.Witness? Lane;
        internal Proof.FrameLocalWitness? Reference;
        internal Proof.FrameCallTailWitness? Witness;
        internal Fixture()
        {
            var sigs = Data.Model.Sigs; Layouts = new(Data.Model);
            Object = sigs.Primitive(Il2CppTypeEnum.Object); Short = sigs.Primitive(Il2CppTypeEnum.I2);
            UShort = sigs.Primitive(Il2CppTypeEnum.U2); Long = sigs.Primitive(Il2CppTypeEnum.I8); ULong = sigs.Primitive(Il2CppTypeEnum.U8);
            Function.Blocks.AddRange([Block, Other]); Function.Params[31] = Stack;
            Producer = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1000,
                Aux = new CallInfo { Target = Data.Producer.Address } };
            Low = new Node { Op = Op.Proj, Type = VT.I64, Block = Block, In = [Producer], Imm = CallResult.IntReturn };
            High = new Node { Op = Op.Proj, Type = VT.I64, Block = Block, In = [Producer], Imm = CallResult.IntReturn2 };
            Stores = [new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1008, In = [At(FirstOffset), Low] },
                new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1008, In = [At(TailOffset), High] }];
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1010,
                In = [Stores[0].In[0]], Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.AddRange([Producer, Low, High, .. Stores, Mark]);
            Receiver = new HLocal(new HVar { Type = Data.Pair.Sig, AddressTaken = true }) { Type = Data.Pair.Sig };
            TailReceiver = new HLocal(Receiver.Variable) { Type = Data.Pair.Sig };
            Invocation = new HCall { Method = Data.Producer, Type = Data.Pair.Sig };
            Source = new HAssign(new HLocal(Receiver.Variable) { Type = Data.Pair.Sig }, Invocation) { Address = Producer.Addr };
            ReferenceField = new HField { Object = Receiver, Field = Data.SourceField, Type = Object, DeclaringType = Data.Pair.Sig };
            Token = new HField { Object = TailReceiver, Field = Data.TokenField, Type = Short, DeclaringType = Data.Pair.Sig };
            Bits = new HConv(HConvKind.U2, Token) { Type = UShort }; Value = new HConv(HConvKind.U8, Bits) { Type = ULong };
            Targets = [new HLocal(new HVar { Type = Object, AddressTaken = true }) { Type = Object },
                new HLocal(new HVar { Type = Long, AddressTaken = true }) { Type = Long }];
            Assignments = [new HAssign(Targets[0], ReferenceField) { Address = Stores[0].Addr },
                new HAssign(Targets[1], Value) { Address = Stores[1].Addr }];
            Hir.Statements.AddRange([Source, .. Assignments]);
            LowParts = new SParts([new Part(0, 8, ReferenceField)], 8); HighParts = new SParts([new Part(0, 2, Token)], 8);
            LowSemantic = LowParts; HighSemantic = HighParts;
            Types[FirstOffset] = Object;
            Variables[(FirstOffset, Object.Key)] = Targets[0].Variable; Variables[(TailOffset, Long.Key)] = Targets[1].Variable;
            Abi = new Aapcs64Abi(Data.Model, Layouts).For(Data.Producer, [], []); Record();
        }
        internal Node At(int offset) => new() { Op = Op.Add, Type = VT.I64, Block = Block,
            In = [Stack, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
        internal void Record()
        {
            Lane = LaneProof.Record(Stores[0], LowParts, Source, Hir, Function, Abi, Layouts, Data.Model.Sigs,
                () => Bound && ReferenceEquals(LowSemantic, LowParts), Assignments[0]);
            Reference = Lane == null ? null : Proof.RecordFrameLocal(Stores[0], Assignments[0], ReferenceField,
                Stack, FirstOffset, Targets[0].Variable, Function, Layouts, Data.Model.Sigs, Function.Blocks, null, Lane);
            Witness = Reference == null ? null : Proof.RecordFrameCallTail(Reference, Stores[1], Assignments[1], HighParts,
                Hir, new FrameState(Types, Variables, RawCells, Conflicts, ScalarConflicts), Data.Model,
                () => Bound && ReferenceEquals(LowSemantic, LowParts) && ReferenceEquals(HighSemantic, HighParts));
        }
        internal void MoveTargets(int first, int tail)
        {
            Types.Remove(FirstOffset); Types.Remove(TailOffset); RawCells.Remove(TailOffset);
            Variables.Remove((FirstOffset, Object.Key)); Variables.Remove((TailOffset, Long.Key));
            FirstOffset = first; TailOffset = tail; Types[first] = Object;
            Variables[(first, Object.Key)] = Targets[0].Variable; Variables[(tail, Long.Key)] = Targets[1].Variable;
            Stores[0].In[0] = At(first); Stores[1].In[0] = At(tail); Mark.In[0] = Stores[0].In[0];
        }
        internal void StaleParameterLayout()
        {
            var parameter = new ModelType { Index = Data.Model.Types.Length, Name = "Prefix", Namespace = "ClosedCopyFixture",
                Assembly = Data.Base.State.Assembly, Flags = 9, IsValueType = true, BaseType = Data.Base.State.BaseType,
                Sizes = new RawTypeSizes(24, -1, 0, 0) };
            parameter.Sig = Data.Model.Sigs.TypeDef(parameter);
            parameter.Fields = [new FieldDef { Index = 98, Name = "Word", DeclaringType = parameter, Type = Long, Offset = 16, Attrs = 6 }];
            Data.Model.Types = [.. Data.Model.Types, parameter];
            Data.Producer.Parameters = [new ParamDef { Index = 0, Position = 0, Type = parameter.Sig }];
            Invocation.Arguments = [new HTypeExpr(HTypeOp.Default, parameter.Sig, null) { Type = parameter.Sig }];
            Abi = new Aapcs64Abi(Data.Model, Layouts).For(Data.Producer, [], []);
            if (Layouts.SizeOf(parameter.Sig).Size != 8) throw new InvalidOperationException("stale ABI fixture initial width");
            Record();
            if (Witness == null || !Match()) throw new InvalidOperationException("stale ABI fixture legal 8B parameter baseline");
            parameter.Sizes = new RawTypeSizes(32, -1, 0, 0);
            if (new LayoutCalculator(Data.Model).SizeOf(parameter.Sig).Size != 16)
                throw new InvalidOperationException("stale ABI fixture fresh width");
        }
        internal bool Match() => Witness != null && Proof.CanElide(Witness, Mark, Mark.In[0], Hir, ManagedVoid, Used.Contains);
        internal void BeforeTail(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Stores[1]), node); }
        internal void BeforeMark(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Mark), node); }
        internal void LiveReturn(bool phi)
        {
            var result = new Node { Op = Op.Proj, Type = VT.I64, Block = Other, Imm = CallResult.IntReturn, In = [Mark] };
            Other.Nodes.Add(result); Used.Add(result);
            if (phi) Other.Phis.Add(new Node { Op = Op.Phi, Type = VT.I64, Block = Other, In = [result, result] });
        }
    }
}
