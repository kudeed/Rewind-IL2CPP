using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using ModelType = Rewind.Model.TypeDef;
using Proof = Rewind.Analysis.Recover.ManagedArrayAggregateStoreBarrierProof;

internal static class ArrayAggregateStoreCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(ProofFixture f, string label)
        {
            HStmt[] statements = f.Hir.Statements.ToArray(); Node[] nodes = f.Block.Nodes.ToArray();
            Proof.Witness? proof = f.Record();
            Check(proof != null && f.Match(proof), label);
            Check(statements.SequenceEqual(f.Hir.Statements) && nodes.SequenceEqual(f.Block.Nodes),
                label + " retains every source read, typed store and original order"); _positive++;
        }
        void Reject(string label, Action<ProofFixture> mutate, int kind = 1, bool dynamic = false)
        {
            var f = new ProofFixture(kind, dynamic: dynamic); Proof.Witness? proof = f.Record();
            Check(proof != null, "valid setup: " + label);
            mutate(f); Check(!f.Match(proof!), label); _negative++;
        }
        Accept(new(0), "8B single reference aggregate array store");
        Accept(new(1), "16B aggregate array store with scalar tail padding");
        Accept(new(2), "closed generic reference/scalar aggregate array store");
        Accept(new(1, frame: true), "16B exact frame snapshot array copy");
        Accept(new(2, frame: true), "closed generic frame snapshot array copy");
        Accept(new(1, dynamic: true), "signed Int32 array index preserves exact native scale");
        Accept(new(2, frame: true, dynamic: true), "closed generic indexed frame copy");
        var reversed = new ProofFixture(1, frame: true, reverse: true);
        Accept(reversed, "native high-then-low word stores retain their original order");
        var tail = new ProofFixture(0); tail.Mark.Op = Op.TailCall; tail.ManagedVoid = true;
        Accept(tail, "void managed tail mark has no live physical outputs");

        Reject("source semantic snapshot changed", f => f.Bound = false);
        Reject("array semantic snapshot changed", f => f.Bound = false, kind: 0);
        Reject("wrong machine ABI", f => f.Function.Regs = RegisterModel.Win64);
        Reject("source local type changed", f => f.Source.Variable.Type = f.Data.Base.Long);
        Reject("source local replaced", f => f.Source.Variable = new HVar { Type = f.Data.Element });
        Reject("array local replaced", f => f.Array.Variable = new HVar { Type = f.Data.Array });
        Reject("source local reassigned", f => f.Hir.Statements.Insert(0, new HAssign(
            new HLocal(f.Source.Variable) { Type = f.Data.Element }, new HTypeExpr(HTypeOp.Default, f.Data.Element, null) { Type = f.Data.Element })));
        Reject("array local reassigned", f => f.Hir.Statements.Insert(0, new HAssign(
            new HLocal(f.Array.Variable) { Type = f.Data.Array }, new HConst(null, f.Data.Array))));
        Reject("retained source statement changed in place", f => f.SourceDefinition.Value =
            new HTypeExpr(HTypeOp.Default, f.Data.Element, null) { Type = f.Data.Element });
        Reject("retained array statement changed in place", f => f.ArrayDefinition.Value = new HConst(null, f.Data.Array));
        Reject("retained source is a new call instead of exact snapshot", f => f.Assignment.Value = new HCall { Type = f.Data.Element });
        Reject("retained target changed", f => f.Assignment.Target = f.Source);
        Reject("retained source annotation changed", f => f.Source.Type = f.Data.Base.Long);
        Reject("retained array annotation changed", f => f.Array.Type = f.Data.Base.Object);
        Reject("retained element type changed", f => f.Target.Type = f.Data.Base.Wrapper.Sig);
        Reject("retained index changed", f => f.Target.Index = new HConst(2, f.Data.Base.Int));
        Reject("negative constant index", f => f.Target.Index = new HConst(-1, f.Data.Base.Int));
        Reject("unsigned index annotation", f => f.Target.Index.Type = f.Data.Base.Model.Sigs.Primitive(Il2CppTypeEnum.U4));
        Reject("index local declaration changed", f => ((HLocal)f.Target.Index).Variable.Type = f.Data.Base.Long, dynamic: true);
        Reject("native index changed", f => f.NativeIndex!.Type = VT.I64, dynamic: true);
        Reject("unsigned extension does not prove signed Int32 index", f => f.Extension!.Op = Op.ZExt, dynamic: true);
        Reject("wrong element scale", f => f.Scale!.In[1].Imm = 3, dynamic: true);
        Reject("native index truncation or wrapped scale", f => f.Scale!.Type = VT.I32, dynamic: true);
        Reject("partial native copy", f => f.Block.Nodes.Remove(f.Stores[0]));
        Reject("duplicate native lane", f => f.Stores[1].In[0] = f.Stores[0].In[0]);
        Reject("wrong source lane", f => f.Stores[1].In[1] = f.Values[0]);
        Reject("wrong native array SSA root", f => f.Stores[0].In[0] = f.At(f.Stack, 32));
        Reject("wrong native index", f => f.Stores[0].In[0] = f.At(f.ArrayRoot, 48));
        Reject("truncated stored lane", f => f.Values[0].Type = VT.I32);
        Reject("atomic store has a separate effect", f => f.Stores[0].Aux = "atomic");
        Reject("store original PC changed", f => f.Stores[1].Addr += 4);
        Reject("managed store original PC changed", f => f.Assignment.Address += 4);
        Reject("store order changed", f => { f.Block.Nodes.Remove(f.Stores[0]); f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Mark), f.Stores[0]); });
        Reject("intervening native call", f => f.BeforeMark(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7000 } }));
        Reject("intervening native read", f => f.BeforeMark(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(f.ArrayRoot, 32)] }));
        Reject("intervening native alias store", f => f.BeforeMark(new Node { Op = Op.Store, Type = VT.None, In = [f.At(f.ArrayRoot, 32), f.Values[0]] }));
        Reject("intervening HIR effect", f => f.Hir.Statements.Add(new HEval(new HOpaque("after"))));
        Reject("GC reference offset changed", f => f.Data.Base.Token.Fields[0].Offset += 8);
        Reject("GC reference classification changed", f => f.Data.Base.Token.Fields[0].Type = f.Data.Base.Long);
        Reject("another GC slot added", f => f.Data.Base.Token.Fields[1].Type = f.Data.Base.Object);
        Reject("closed generic argument changed", f => ((GenericInstSig)f.Data.Element).Arguments[0] = f.Data.Base.Object, kind: 2);
        Reject("metadata field membership changed", f => f.Data.Base.Token.Fields = f.Data.Base.Token.Fields[..^1]);
        Reject("metadata packing changed", f => f.Data.Base.Token.PackingSize = 1);
        Reject("marker points into scalar tail", f => f.Mark.In[0] = f.At(f.ArrayRoot, 40));
        Reject("marker raw array root replaced", f => f.Mark.In[0] = f.At(f.Stack, 32));
        Reject("marker indirect", f => ((CallInfo)f.Mark.Aux!).Indirect = true);
        Reject("marker intrinsic", f => ((CallInfo)f.Mark.Aux!).Intrinsic = "unknown");
        Reject("marker has extra input", f => f.Mark.In = [f.Mark.In[0], f.Constant(0)]);
        Reject("marker has extra ABI slot", f => ((CallInfo)f.Mark.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 1)));
        Reject("marker physical result not void", f => f.Mark.Type = VT.I64);
        Reject("nonvoid managed tail", f => f.Mark.Op = Op.TailCall);
        Reject("live marker physical output in another block", f => f.LiveProjection());
        Reject("different EH scope", f => f.Hir.Scope = 7);

        foreach (int kind in new[] { 1, 2 })
        {
            var f = new ProofFixture(kind, frame: true); Proof.Witness? proof = f.Record();
            Check(proof != null, "valid frame copy before source mutation");
            f.Values[0].In[0] = f.At(f.Stack, -24);
            Check(!f.Match(proof!), "frame source lane moved"); _negative++;
            f = new ProofFixture(kind, frame: true); proof = f.Record();
            Check(proof != null, "valid frame copy before order mutation");
            f.Block.Nodes.Remove(f.Values[1]); f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Stores[1]), f.Values[1]);
            Check(!f.Match(proof!), "all source reads precede all destination writes"); _negative++;
        }

        foreach ((string name, GraphFixture fixture, bool expected) in new[]
        {
            ("8B call snapshot", new GraphFixture(0), true),
            ("8B indexed call snapshot", new GraphFixture(0, dynamic: true), true),
            ("16B frame copy", new GraphFixture(1), true),
            ("16B indexed frame copy", new GraphFixture(1, dynamic: true), true),
            ("closed generic frame copy", new GraphFixture(2), true),
            ("closed generic indexed frame copy", new GraphFixture(2, dynamic: true), true),
            ("16B direct pair", new GraphFixture(1, directPair: true), true),
            ("16B indexed direct pair", new GraphFixture(1, dynamic: true, directPair: true), true),
            ("16B pair across constant bounds", new GraphFixture(1, directPair: true, crossBounds: true), true),
            ("16B pair across signed index bounds", new GraphFixture(1, dynamic: true, directPair: true, crossBounds: true), true),
            ("unproved direct-pair helper", new GraphFixture(1, directPair: true, proved: false), false),
            ("partial direct pair", new GraphFixture(1, directPair: true, partial: true), false),
            ("direct pair wrong GC slot", new GraphFixture(1, directPair: true, wrongSlot: true), false),
            ("unsupported direct pair layout", new GraphFixture(2, directPair: true), false),
            ("unproved long array index", new GraphFixture(1, dynamic: true, directPair: true, longIndex: true), false),
            ("different pair producer", new GraphFixture(1, directPair: true, mixedPair: true), false),
            ("unknown barrier contract", new GraphFixture(0, proved: false), false),
            ("wrong 8B marked element", new GraphFixture(0, wrongSlot: true), false),
            ("wrong 16B marked GC slot", new GraphFixture(1, wrongSlot: true), false),
            ("incomplete 16B copy", new GraphFixture(1, partial: true), false),
        })
        {
            HMethod body = fixture.Build(); _graphs++;
            bool marker = body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
            Check(marker != expected, name + " proves only its retained original marker: " + string.Join("; ", body.Problems));
            if (expected)
            {
                Check(body.Problems.Count == 0, name + " clean actual HirBuilder result: " + string.Join("; ", body.Problems));
                string route = fixture.DirectPair ? "paired return fields" : fixture.Data.Size == 8 ? "whole value" : "retained fields";
                Check(body.Notes.Any(note => note.StartsWith("array aggregate store barrier (" + route + "): 0x", StringComparison.Ordinal)),
                    name + " actually enters this rule through the " + route + " builder path");
                if (fixture.DirectPair) fixture.CheckPairedSource(body);
                EmitAndRun(fixture, body);
            }
        }
        PairedProofCases();
        Console.WriteLine($"PASS v14-array-aggregate-store positive={_positive} negative={_negative} graphs={_graphs} clr={_runtime} checks={_checks}");
    }

    private sealed class Data
    {
        internal readonly SingleReferenceMetadata Base = new();
        internal readonly TypeSig Element, Array;
        internal readonly int Size, Kind;
        internal Data(int kind)
        {
            Kind = kind; Size = kind == 0 ? 8 : 16;
            Element = Base.Token.Sig;
            if (kind == 1)
                Base.Token.Fields = [Base.Token.Fields[0], new FieldDef { Index = 90, Name = "Tag", DeclaringType = Base.Token,
                    Type = Base.Model.Sigs.Primitive(Il2CppTypeEnum.I2), Offset = 24, Attrs = 6 }];
            else if (kind == 2)
            {
                var parameter = new Rewind.Model.GenericParam { Index = 91, Name = "T", Position = 0, OwnerType = Base.Token };
                Base.Token.Name = "Token`1"; Base.Token.GenericParameters = [parameter];
                Base.Token.Fields[0].Offset = -1;
                Base.Token.Fields = [Base.Token.Fields[0], new FieldDef { Index = 90, Name = "Tag", DeclaringType = Base.Token,
                    Type = Base.Model.Sigs.GenericParam(parameter), Offset = -1, Attrs = 6 }];
                Element = Base.Model.Sigs.GenericInst(Base.Token, [Base.Int]);
            }
            Base.Model.Fields = [.. Base.State.Fields, .. Base.Token.Fields, .. Base.Wrapper.Fields];
            Array = Base.Model.Sigs.SzArray(Element);
        }
    }

    private sealed class ProofFixture
    {
        internal readonly Data Data;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new(), Other = new();
        internal readonly HBlock Hir = new();
        internal readonly HLocal Source, Array;
        internal readonly HElement Target;
        internal readonly HAssign Assignment, SourceDefinition, ArrayDefinition;
        internal readonly Node ArrayRoot, Stack, Mark;
        internal readonly Node[] Values, Stores;
        internal readonly Node? NativeIndex, Extension, Scale;
        internal readonly List<Proof.Lane> Lanes = [];
        internal readonly List<Node> Members = [];
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true, ManagedVoid;
        private readonly bool _frame;

        internal ProofFixture(int kind, bool frame = false, bool dynamic = false, bool reverse = false)
        {
            Data = new(kind); _frame = frame;
            Function.Blocks.AddRange([Block, Other]);
            ArrayRoot = new Node { Op = Op.Param, Type = VT.I64, Imm = 0 };
            Stack = new Node { Op = Op.Param, Type = VT.I64, Imm = 31 };
            Function.Params[0] = ArrayRoot; Function.Params[31] = Stack;
            Array = new HLocal(new HVar { Type = Data.Array }) { Type = Data.Array };
            Source = new HLocal(new HVar { Type = Data.Element, AddressTaken = frame }) { Type = Data.Element };
            ArrayDefinition = new HAssign(new HLocal(Array.Variable) { Type = Data.Array }, new HArg(0) { Type = Data.Array }) { Address = 0x1000 };
            SourceDefinition = new HAssign(new HLocal(Source.Variable) { Type = Data.Element }, new HArg(1) { Type = Data.Element }) { Address = 0x1004 };
            Hir.Statements.AddRange([ArrayDefinition, SourceDefinition]);
            HExpr index = new HConst(0, Data.Base.Int);
            Node start = At(ArrayRoot, 32);
            if (dynamic)
            {
                index = new HLocal(new HVar { Type = Data.Base.Int }) { Type = Data.Base.Int };
                NativeIndex = new Node { Op = Op.Param, Type = VT.I32, Imm = 2 };
                Extension = new Node { Op = Op.SExt, Type = VT.I64, In = [NativeIndex] };
                Scale = new Node { Op = Op.Shl, Type = VT.I64, In = [Extension, Constant(Data.Size == 8 ? 3 : 4)] };
                start = new Node { Op = Op.Add, Type = VT.I64, In = [start, Scale] };
                Function.Params[2] = NativeIndex;
            }
            Target = new HElement { Array = Array, Index = index, Type = Data.Element };
            Values = Enumerable.Range(0, Data.Size / 8).Select(i => frame
                ? new Node { Op = Op.Load, Type = VT.I64, Block = Block, Addr = (ulong)(0x1010 + i * 4), In = [At(Stack, -32 + i * 8)] }
                : new Node { Op = Op.Param, Type = VT.I64, Imm = 3 + i }).ToArray();
            Stores = Enumerable.Range(0, Data.Size / 8).Select(i => new Node
                { Op = Op.Store, Type = VT.None, Block = Block, Addr = (ulong)(0x1020 + i * 4), In = [At(start, i * 8), Values[i]] }).ToArray();
            int[] order = reverse ? Enumerable.Range(0, Stores.Length).Reverse().ToArray() : Enumerable.Range(0, Stores.Length).ToArray();
            if (frame) { Block.Nodes.AddRange(Values); Members.AddRange(Values); }
            foreach (int i in order) { Block.Nodes.Add(Stores[i]); Members.Add(Stores[i]); Lanes.Add(new(Stores[i], Stores[i].In[0], Values[i], i * 8, 8)); }
            Assignment = new HAssign(Target, Source) { Address = Stores[order[^1]].Addr }; Hir.Statements.Add(Assignment);
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1030, In = [start],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.Add(Mark);
        }
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
        internal void BeforeMark(Node node) { node.Block = Block; node.Addr = 0x1028; Block.Nodes.Insert(Block.Nodes.IndexOf(Mark), node); }
        internal void LiveProjection()
        {
            var projection = new Node { Op = Op.Proj, Type = VT.I64, Block = Other, In = [Mark], Imm = CallResult.IntReturn };
            Other.Nodes.Add(projection); Used.Add(projection);
        }
        internal Proof.Witness? Record() => Proof.Record(Function, Hir, Assignment, ArrayRoot, Lanes, Members,
            new LayoutCalculator(Data.Base.Model), Data.Base.Model.Sigs, 32, () => Bound, _frame ? Stack : null, -32, NativeIndex);
        internal bool Match(Proof.Witness proof) => Proof.CanElide(proof, Mark, Mark.In[0], Hir, ManagedVoid, Used.Contains);
    }

    private static void PairedProofCases()
    {
        foreach (bool cross in new[] { false, true })
        {
            var f = new PairedProofFixture(cross);
            HStmt[] retained = f.Hir.Statements.ToArray();
            Proof.Witness? proof = f.Record();
            Check(proof != null && f.Match(proof), cross ? "existing pair survives original bounds block" : "existing pair in original block");
            Check(retained.SequenceEqual(f.Hir.Statements), "paired source proof leaves all original HIR untouched"); _positive++;
        }
        void Refuse(string name, Action<PairedProofFixture> change, bool frozen = false)
        {
            var f = new PairedProofFixture(true);
            Proof.Witness? original = f.Record();
            Check(original != null && f.Match(original), "valid paired setup: " + name);
            change(f);
            Proof.Witness? after = frozen ? original : f.Record();
            Check(after == null || !f.Match(after), name); _negative++;
        }
        Refuse("paired source semantic binding changed", f => f.Bound = false);
        Refuse("paired source definition removed", f => f.Emitted.Statements.Remove(f.Produced));
        Refuse("paired source redefined before array store", f => f.Emitted.Statements.Insert(1,
            new HAssign(f.Source, new HTypeExpr(HTypeOp.Default, f.Data.Element, null) { Type = f.Data.Element })));
        Refuse("paired source field modified after production", f => f.Emitted.Statements.Insert(1,
            new HAssign(f.Field(f.Source, 1), new HConst((short)9, f.Data.Base.Token.Fields[1].Type))));
        Refuse("paired invocation appears twice in HIR", f => f.Emitted.Statements.Insert(1, new HEval(f.Invocation)));
        Refuse("paired original invocation replaced by another producer", f => f.Produced.Value =
            new HCall { Method = f.ProducerMethod, DeclaringType = f.Data.Base.Host.Sig,
                Arguments = f.Invocation.Arguments, Type = f.Data.Element });
        Refuse("paired source target replaced", f => f.Produced.Target = new HLocal(new HVar { Type = f.Data.Element }) { Type = f.Data.Element });
        Refuse("paired source variable removed from owner", f => f.Body.Locals.Remove(f.Source.Variable));
        Refuse("paired source address escapes", f => f.Emitted.Statements.Insert(1, new HEval(new HAddressOf(f.Source))));
        Refuse("paired source escapes through implicit byref argument", f => f.Escape(false));
        Refuse("paired source escapes as value-type instance receiver", f => f.Escape(true));
        Refuse("paired source wrong declared type", f => f.Source.Variable.Type = f.Data.Base.Long);
        Refuse("paired source no longer retained value-type local", f => f.Source.Variable.AddressTaken = false);
        Refuse("paired producer removed from native block", f => f.Entry.Nodes.Remove(f.Producer));
        Refuse("paired source low lane comes from different producer", f => f.Low.In[0] =
            new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x9000 } });
        Refuse("paired source x1 projection selects x0", f => f.High.Imm = CallResult.IntReturn);
        Refuse("paired source high projection in different block", f => f.High.Block = f.Destination);
        Refuse("paired producer ABI no longer pair", f => f.Abi.Return = ReturnKind.StructInRegister);
        Refuse("paired producer ABI incomplete size", f => f.Abi.ReturnSize = 8);
        Refuse("paired producer fully shared runtime ABI", f => f.Abi.UsesFullySharedRuntime = true);
        Refuse("paired producer declared return disagrees", f => f.ProducerMethod.ReturnType = f.Data.Base.Long);
        Refuse("paired producer HIR position changed after capture", f =>
        { f.Emitted.Statements.Remove(f.Produced); f.Emitted.Statements.Add(f.Produced); }, frozen: true);
        Refuse("paired source annotation changed after capture", f => f.Source.Type = null, frozen: true);
        Refuse("paired producer speculative inputs changed after capture", f =>
            ((CallInfo)f.Producer.Aux!).SpeculativeStackInputs = new() { [f.Producer.In[0]] = (0, f.ArrayRoot) }, frozen: true);
        Refuse("paired producer call binding changed after capture", f => ((CallInfo)f.Producer.Aux!).Target += 4, frozen: true);
        Refuse("paired producer ABI parameter binding changed after capture", f =>
            f.Abi.Params[0] = f.Abi.Params[0] with { Position = 4 }, frozen: true);
        Refuse("paired producer HIR argument snapshot changed after capture", f =>
            f.Invocation.Arguments[0] = new HConst(null, f.Data.Base.Object), frozen: true);
        Refuse("paired producer no longer dominates array block", f => f.BypassProducer());
        Refuse("paired source crosses native exception scope", f => f.Destination.Scope = 0);
        Refuse("paired source crosses HIR exception scope", f => f.Hir.Scope = 0);
        Refuse("paired producer HIR native PC disagrees", f => f.Produced.Address += 4);
        Refuse("paired whole tail not preserved", f => f.Writes[1].Value = new HConst((short)0, f.Data.Base.Token.Fields[1].Type));
        Refuse("paired tail copied from different source", f => f.Writes[1].Value =
            f.Field(new HLocal(new HVar { Type = f.Data.Element }) { Type = f.Data.Element }, 1));
        Refuse("paired byte truncation is not a preserved Int16 tail", f => f.Writes[1].Value =
            new HConv(HConvKind.I1, f.Writes[1].Value) { Type = f.Data.Base.Token.Fields[1].Type });
        Refuse("paired field suffix interrupted by observable HIR", f => f.Hir.Statements.Insert(f.Hir.Statements.Count - 1,
            new HEval(new HConst(1, f.Data.Base.Int))));
        Refuse("paired only one native word stored", f => f.Destination.Nodes.Remove(f.HighStore));
        Refuse("paired fields reference different array", f =>
            ((HField)f.Writes[1].Target).Object = new HElement { Array = new HArg(4) { Type = f.Data.Array },
                Index = new HConst(0, f.Data.Base.Int), Type = f.Data.Element });
    }

    private sealed class PairedProofFixture
    {
        internal readonly Data Data = new(1);
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Entry = new() { Id = 0 }, Destination;
        internal readonly HBlock Emitted = new() { Id = 0 }, Hir;
        internal readonly HMethod Body = new();
        internal readonly HLocal Source;
        internal readonly HElement Target;
        internal readonly HAssign Produced;
        internal readonly HAssign[] Writes;
        internal readonly HCall Invocation;
        internal readonly MethodDef ProducerMethod;
        internal readonly MethodAbi Abi;
        internal readonly Node Producer, Low, High, LowStore, HighStore, ArrayRoot, Mark;
        private readonly LayoutCalculator _layouts;
        internal bool Bound = true;

        internal PairedProofFixture(bool cross)
        {
            _layouts = new(Data.Base.Model);
            Destination = cross ? new Block { Id = 1 } : Entry;
            Hir = cross ? new HBlock { Id = 1 } : Emitted;
            Function.Blocks.Add(Entry); Body.Blocks.Add(Emitted);
            if (cross)
            {
                Function.Blocks.Add(Destination); Body.Blocks.Add(Hir);
                Entry.Succs.Add(Destination); Destination.Preds.Add(Entry);
            }
            Source = new HLocal(new HVar { Type = Data.Element, AddressTaken = true }) { Type = Data.Element };
            Body.Locals.Add(Source.Variable);
            ProducerMethod = new MethodDef { Name = "Produce", DeclaringType = Data.Base.Host,
                Flags = 6 | MethodDef.Static, Address = 0x2000, ReturnType = Data.Element,
                Parameters = [new ParamDef { Position = 0, Type = Data.Base.Object }] };
            Abi = new Aapcs64Abi(Data.Base.Model, _layouts).For(ProducerMethod, [], []);
            Invocation = new HCall { Method = ProducerMethod, DeclaringType = Data.Base.Host.Sig,
                Arguments = [new HArg(1) { Type = Data.Base.Object }], Type = Data.Element };
            Produced = new HAssign(Source, Invocation) { Address = 0x1004 }; Emitted.Statements.Add(Produced);
            Node argument = new() { Op = Op.Param, Type = VT.I64, Imm = 1 };
            ArrayRoot = new Node { Op = Op.Param, Type = VT.I64, Imm = 0 };
            Function.Params[0] = ArrayRoot; Function.Params[1] = argument;
            Producer = new Node { Op = Op.Call, Type = VT.None, Block = Entry, Addr = 0x1004,
                In = [argument, Constant(0)], Aux = new CallInfo { Target = 0x2000,
                    Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] } };
            Low = new Node { Op = Op.Proj, Type = VT.I64, Block = Entry, Addr = 0x1004, In = [Producer], Imm = CallResult.IntReturn };
            High = new Node { Op = Op.Proj, Type = VT.I64, Block = Entry, Addr = 0x1004, In = [Producer], Imm = CallResult.IntReturn2 };
            Entry.Nodes.AddRange([Producer, Low, High]);
            if (cross)
            {
                Entry.Nodes.Add(new Node { Op = Op.Jump, Type = VT.None, Block = Entry, Addr = 0x1008 });
                Emitted.Statements.Add(new HJump(Hir) { Address = 0x1008 });
            }
            Node address = At(ArrayRoot, 32);
            LowStore = new Node { Op = Op.Store, Type = VT.None, Block = Destination, Addr = 0x1080, In = [address, Low] };
            HighStore = new Node { Op = Op.Store, Type = VT.None, Block = Destination, Addr = 0x1084, In = [At(address, 8), High] };
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Destination, Addr = 0x1088, In = [address],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Destination.Nodes.AddRange([LowStore, HighStore, Mark]);
            Target = new HElement { Array = new HArg(0) { Type = Data.Array }, Index = new HConst(0, Data.Base.Int), Type = Data.Element };
            Writes = [new HAssign(Field(Target, 0), Field(Source, 0)) { Address = LowStore.Addr },
                new HAssign(Field(Target, 1), Field(Source, 1)) { Address = HighStore.Addr }];
            Hir.Statements.AddRange(Writes);
        }
        internal HField Field(HExpr root, int index) => new() { Object = root, Field = Data.Base.Token.Fields[index],
            DeclaringType = Data.Element, Type = Data.Base.Token.Fields[index].Type };
        private static Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        private static Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
        internal Proof.Witness? Record()
        {
            var source = new Proof.PairedSource(Producer, Low, High, Produced, Invocation, Source, Abi, Emitted, Body, new Cfg(Function));
            return Proof.RecordPairedFields(Function, Hir, Target, Source, ArrayRoot, LowStore, HighStore,
                Writes[0], Writes[1], source, _layouts, Data.Base.Model.Sigs, () => Bound);
        }
        internal bool Match(Proof.Witness proof) => Proof.CanElide(proof, Mark, Mark.In[0], Hir, false, _ => false);
        internal void BypassProducer()
        {
            var entry = new Block { Id = 2 };
            Function.Blocks.Insert(0, entry);
            entry.Succs.AddRange([Entry, Destination]); Entry.Preds.Add(entry); Destination.Preds.Add(entry);
            entry.Nodes.Add(new Node { Op = Op.Branch, Type = VT.None, Block = entry, Addr = 0x1000,
                In = [new Node { Op = Op.Param, Type = VT.I1, Imm = 2 }] });
        }
        internal void Escape(bool receiver)
        {
            var method = new MethodDef { DeclaringType = Data.Base.Host, Name = "Escape", Flags = (ushort)(6 | (receiver ? 0 : MethodDef.Static)),
                ReturnType = Data.Base.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = receiver ? [] : [new ParamDef { Position = 0, Type = Data.Base.Model.Sigs.ByRef(Data.Element) }] };
            Emitted.Statements.Insert(1, new HEval(new HCall { Method = method,
                This = receiver ? Source : null, Arguments = receiver ? [] : [Source], Type = method.ReturnType }));
        }
    }

    private sealed class GraphFixture
    {
        internal readonly Data Data;
        internal readonly MethodDef Caller, Producer;
        internal readonly MethodDef? BoundsExceptionConstructor;
        internal readonly bool Dynamic, DirectPair, CrossBounds;
        private readonly ProgramAnalysis _analysis;
        private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        private readonly ulong _producerPc, _markerPc;
        internal GraphFixture(int kind, bool dynamic = false, bool proved = true, bool wrongSlot = false, bool partial = false,
            bool directPair = false, bool crossBounds = false, bool longIndex = false, bool mixedPair = false)
        {
            Data = new(kind); Dynamic = dynamic; DirectPair = directPair; CrossBounds = crossBounds;
            Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Data.Base.Host, Flags = 6 | MethodDef.Static,
                ReturnType = Data.Element, Parameters = [
                    new ParamDef { Position = 0, Name = "array", Type = Data.Array },
                    new ParamDef { Position = 1, Name = "input", Type = Data.Base.Object },
                    new ParamDef { Position = 2, Name = "index", Type = longIndex ? Data.Base.Long : Data.Base.Int }] };
            Producer = new MethodDef { Index = 1, Name = "Produce", DeclaringType = Data.Base.Host, Flags = 6 | MethodDef.Static,
                Address = 0x2000, ReturnType = Data.Element,
                Parameters = [new ParamDef { Position = 0, Name = "input", Type = Data.Base.Object }] };
            Data.Base.Host.Methods = [Caller, Producer]; Data.Base.Model.Methods = [Caller, Producer];
            Data.Base.Model.MethodsByAddress.Add(Producer.Address, [Producer]);
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            if (crossBounds)
            {
                var exception = new ModelType { Index = Data.Base.Model.Types.Max(t => t.Index) + 1,
                    Name = "IndexOutOfRangeException", Namespace = "System", Flags = 1,
                    Assembly = Data.Base.Model.FindType("System.Exception")!.Assembly,
                    BaseType = Data.Base.Model.FindType("System.Exception")!.Sig };
                exception.Sig = Data.Base.Model.Sigs.TypeDef(exception);
                BoundsExceptionConstructor = new MethodDef { Index = 2, Name = ".ctor", DeclaringType = exception,
                    Flags = 6, ReturnType = Data.Base.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [] };
                exception.Methods = [BoundsExceptionConstructor];
                Data.Base.Model.Types = [.. Data.Base.Model.Types, exception];
                Data.Base.Model.Methods = [Caller, Producer, BoundsExceptionConstructor];
                var registry = (Dictionary<string, ModelType>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Data.Base.Model)!;
                registry.Add(exception.ReflectionName, exception);
                helpers.Add(0x8000, new HelperInfo(HelperKind.ThrowIndexOutOfRange, 0, false, true, "exact bounds failure"));
            }
            _analysis = new(Data.Base.Model, helpers);
            var block = new Block { Id = 0, Start = 0x1000, End = crossBounds ? 0x1080UL : 0x1100UL }; _function.Blocks.Add(block);
            Node Param(int register) { Node n = _function.NewNode(Op.Param, VT.I64, null); n.Imm = register; _function.Params[register] = n; return n; }
            Node Add(Op op, VT type, params Node[] inputs)
            { Node n = _function.NewNode(op, type, block, inputs); n.Addr = block.Start + (ulong)(block.Nodes.Count + 1) * 4; block.Nodes.Add(n); return n; }
            Node Constant(long value, VT type = VT.I64) { Node n = _function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
            Node At(Node root, long offset) => Add(Op.Add, VT.I64, root, Constant(offset));
            Node array = Param(0), argument = Param(1), index = Param(2), stack = Param(31);
            Node producer = Add(Op.Call, VT.None, argument, Constant(0));
            _producerPc = producer.Addr;
            producer.Aux = new CallInfo { Target = Producer.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            Node low = Add(Op.Proj, VT.I64, producer); low.Imm = CallResult.IntReturn;
            Node? high = null;
            if (Data.Size == 16)
            {
                Node highProducer = producer;
                if (mixedPair)
                {
                    highProducer = Add(Op.Call, VT.None, argument, Constant(0));
                    highProducer.Aux = new CallInfo { Target = Producer.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
                }
                high = Add(Op.Proj, VT.I64, highProducer); high.Imm = CallResult.IntReturn2;
            }
            Node? narrow = dynamic && !longIndex ? Add(Op.Trunc, VT.I32, index) : null;
            Block? failure = null;
            if (crossBounds)
            {
                Node length = Add(Op.Load, VT.I32, At(array, 24));
                Node invalid = Add(Op.CmpLeU, VT.I1, length, narrow ?? Constant(0, VT.I32));
                Add(Op.Branch, VT.None, invalid);
                var continuation = new Block { Id = 1, Start = 0x1080, End = 0x10C0 };
                failure = new Block { Id = 2, Start = 0x10C0, End = 0x1100 };
                block.Succs.AddRange([failure, continuation]);
                continuation.Preds.Add(block); failure.Preds.Add(block);
                _function.Blocks.AddRange([continuation, failure]); block = continuation;
            }
            Node address = At(array, 32);
            if (dynamic)
            {
                Node extended = longIndex ? index : Add(Op.SExt, VT.I64, narrow!);
                Node scaled = Add(Op.Shl, VT.I64, extended, Constant(Data.Size == 8 ? 3 : 4));
                address = Add(Op.Add, VT.I64, address, scaled);
            }
            if (Data.Size == 8) Add(Op.Store, VT.None, address, low);
            else if (directPair)
            {
                Add(Op.Store, VT.None, address, low);
                if (!partial) Add(Op.Store, VT.None, At(address, 8), high!);
            }
            else
            {
                Node from = At(stack, -32), fromHigh = At(stack, -24);
                Add(Op.Store, VT.None, from, low); Add(Op.Store, VT.None, fromHigh, high!);
                Node readLow = Add(Op.Load, VT.I64, from), readHigh = Add(Op.Load, VT.I64, fromHigh);
                Add(Op.Store, VT.None, address, readLow);
                if (!partial) Add(Op.Store, VT.None, At(address, 8), readHigh);
            }
            Node mark = Add(Op.Call, VT.None, wrongSlot ? At(address, 8) : address); _markerPc = mark.Addr;
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Add(Op.Return, VT.None, high == null ? [low] : [low, high]);
            if (failure != null)
            {
                block = failure;
                Node throwing = Add(Op.Call, VT.None);
                throwing.Aux = new CallInfo { Target = 0x8000, NoReturn = true };
                Add(Op.Unreachable, VT.None);
            }
        }
        internal HMethod Build() => new HirBuilder(_analysis, new LiftedMethod { Method = Caller,
            Abi = _analysis.Abi.For(Caller, [], []), Function = _function, Normalization = new NormalizeResult() },
            knownFrameTypes: Data.Size == 16 && !DirectPair ? new Dictionary<int, TypeSig> { [-32] = Data.Element } : null).Build();

        internal void CheckPairedSource(HMethod body)
        {
            var producers = new List<(HBlock Block, HStmt Statement, HCall Call)>();
            foreach (HBlock block in body.Blocks)
            foreach (HStmt statement in block.Statements)
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HCall call && ReferenceEquals(call.Method, Producer)) producers.Add((block, statement, call));
                });
            Check(producers.Count == 1 && producers[0].Statement.Address == _producerPc,
                "paired builder retains exactly the original producer at its original PC");
            Check(body.Notes.Contains($"array aggregate store barrier (paired return fields): 0x{_markerPc:X}"),
                "direct SParts fixture proves its exact original barrier PC");
            if (CrossBounds)
            {
                HBlock producedIn = producers[0].Block;
                Check(producedIn.Statements.Any(s => s is HBranch) &&
                    body.Blocks.Any(b => !ReferenceEquals(b, producedIn) &&
                        b.Statements.Any(s => s is HAssign { Target: HElement or HField })),
                    "paired producer remains before the original bounds branch and separate element-store block");
            }
        }
    }

    private static void EmitAndRun(GraphFixture fixture, HMethod body)
    {
        string name = "ArrayAggregate_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Base.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        if (fixture.BoundsExceptionConstructor is { } boundsConstructor)
            methods.Add(boundsConstructor, core.MainModule.GetType("System.IndexOutOfRangeException").Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0));
        foreach (ModelType type in fixture.Data.Base.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));
        var host = new TypeDefinition("ArrayAggregateFixture", "Host", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        var token = new TypeDefinition("ArrayAggregateFixture", fixture.Data.Base.Token.Name,
            Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
            module.ImportReference(typeof(ValueType)));
        module.Types.Add(host); module.Types.Add(token); types.Add(fixture.Data.Base.Host, host); types.Add(fixture.Data.Base.Token, token);
        TypeReference resultType = token;
        if (fixture.Data.Kind == 2)
        {
            token.GenericParameters.Add(new GenericParameter("T", token));
            var closed = new GenericInstanceType(token); closed.GenericArguments.Add(module.TypeSystem.Int32); resultType = closed;
        }
        var source = new FieldDefinition("Source", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Object);
        token.Fields.Add(source); fields.Add(fixture.Data.Base.Token.Fields[0], source);
        FieldDefinition? tag = null;
        if (fixture.Data.Size == 16)
        {
            tag = new FieldDefinition("Tag", Mono.Cecil.FieldAttributes.Public,
                fixture.Data.Kind == 2 ? token.GenericParameters[0] : module.TypeSystem.Int16);
            token.Fields.Add(tag); fields.Add(fixture.Data.Base.Token.Fields[1], tag);
        }
        FieldReference OnResult(FieldDefinition field) => fixture.Data.Kind == 2
            ? new FieldReference(field.Name, field.FieldType, resultType) : field;
        var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
        var fail = new FieldDefinition("Fail", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Boolean);
        host.Fields.Add(calls); host.Fields.Add(fail);
        var produce = new MethodDefinition("Produce", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, resultType);
        produce.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        host.Methods.Add(produce); methods.Add(fixture.Producer, produce);
        var result = new VariableDefinition(resultType); produce.Body.Variables.Add(result); produce.Body.InitLocals = true;
        var il = produce.Body.GetILProcessor(); var success = Instruction.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
        il.Emit(OpCodes.Ldsfld, fail); il.Emit(OpCodes.Brfalse, success);
        il.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!)); il.Emit(OpCodes.Throw);
        il.Append(success); il.Emit(OpCodes.Ldloca, result); il.Emit(OpCodes.Initobj, resultType);
        il.Emit(OpCodes.Ldloca, result); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Stfld, OnResult(source));
        if (tag != null) { il.Emit(OpCodes.Ldloca, result); il.Emit(OpCodes.Ldc_I4, 37); if (fixture.Data.Kind == 1) il.Emit(OpCodes.Conv_I2); il.Emit(OpCodes.Stfld, OnResult(tag)); }
        il.Emit(OpCodes.Ldloc, result); il.Emit(OpCodes.Ret);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, resultType);
        run.Parameters.Add(new ParameterDefinition("array", Mono.Cecil.ParameterAttributes.None, new ArrayType(resultType)));
        run.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        run.Parameters.Add(new ParameterDefinition("index", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
        host.Methods.Add(run); methods.Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Base.Model).Emit(fixture.Caller, body);
        Check(error == null, "array aggregate generated CLR body emits: " + error);
        Check(run.Body.Instructions.Count(i => i.Operand is MethodReference method && method.Name == "Produce") == 1,
            "array aggregate invokes original producer exactly once");
        Check(run.Body.Instructions.Any(i => i.OpCode.Code is Code.Stelem_Any or Code.Stobj or Code.Stfld),
            "array aggregate retains typed CLR assignment and GC barrier");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference method && method.DeclaringType.Name == "__Rewind"),
            "array aggregate emits no placeholder helper");
        using var stream = new MemoryStream(); assembly.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type hostType = loaded.GetType("ArrayAggregateFixture.Host", true)!;
        Type elementType = loaded.GetType("ArrayAggregateFixture." + fixture.Data.Base.Token.Name, true)!;
        if (fixture.Data.Kind == 2) elementType = elementType.MakeGenericType(typeof(int));
        MethodInfo invoke = hostType.GetMethod("Run")!;
        FieldInfo count = hostType.GetField("Calls")!, shouldFail = hostType.GetField("Fail")!;
        int destination = fixture.Dynamic ? 1 : 0;
        foreach (object? input in new object?[] { new object(), null })
        {
            Array array = Array.CreateInstance(elementType, 3); count.SetValue(null, 0); shouldFail.SetValue(null, false);
            object value = invoke.Invoke(null, [array, input, destination])!;
            Check(ReferenceEquals(elementType.GetField("Source")!.GetValue(value), input), "CLR returned source identity/null preserved");
            Check(ReferenceEquals(elementType.GetField("Source")!.GetValue(array.GetValue(destination)), input), "CLR exact array element reference/null preserved");
            if (fixture.Data.Size == 16) Check(Convert.ToInt32(elementType.GetField("Tag")!.GetValue(array.GetValue(destination))) == 37,
                "CLR complete scalar tail preserved");
            Check((int)count.GetValue(null)! == 1, "CLR original producer runs once"); _runtime++;
        }
        void Throws(Array? target, int index, bool producerFails, Type expected, string label)
        {
            count.SetValue(null, 0); shouldFail.SetValue(null, producerFails); Exception? caught = null;
            try { invoke.Invoke(null, [target, new object(), index]); }
            catch (TargetInvocationException e) { caught = e.InnerException; }
            Check(caught?.GetType() == expected, label + " keeps exact exception");
            Check((int)count.GetValue(null)! == 1, label + " preserves source evaluation before destination check"); _runtime++;
        }
        Throws(null, destination, false, typeof(NullReferenceException), "null destination");
        Throws(Array.CreateInstance(elementType, 0), destination, false, typeof(IndexOutOfRangeException), "out-of-range destination");
        if (fixture.Dynamic) Throws(Array.CreateInstance(elementType, 3), -1, false, typeof(IndexOutOfRangeException), "negative dynamic index");
        Throws(null, destination, true, typeof(InvalidOperationException), "producer failure before null destination");
        Throws(Array.CreateInstance(elementType, 0), destination, true, typeof(InvalidOperationException), "producer failure before bounds failure");
        if (fixture.Dynamic) Throws(Array.CreateInstance(elementType, 3), -1, true, typeof(InvalidOperationException), "producer failure before negative bounds failure");
        Array unchanged = Array.CreateInstance(elementType, 3); object prior = Activator.CreateInstance(elementType)!;
        object sentinel = new(); elementType.GetField("Source")!.SetValue(prior, sentinel);
        if (fixture.Data.Size == 16) elementType.GetField("Tag")!.SetValue(prior, Convert.ChangeType(91, elementType.GetField("Tag")!.FieldType));
        unchanged.SetValue(prior, destination);
        Throws(unchanged, destination, true, typeof(InvalidOperationException), "producer failure before store");
        Check(ReferenceEquals(elementType.GetField("Source")!.GetValue(unchanged.GetValue(destination)), sentinel),
            "throwing producer leaves original destination unchanged");
        if (fixture.Data.Size == 16) Check(Convert.ToInt32(elementType.GetField("Tag")!.GetValue(unchanged.GetValue(destination))) == 91,
            "throwing producer leaves original scalar tail unchanged");
    }
}
