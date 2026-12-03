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
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using ModelType = Rewind.Model.TypeDef;
using Proof = Rewind.Analysis.Recover.ManagedFrameSingleReferenceCopyBarrierProof;

internal static class FrameSingleReferenceCopyCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _positive, _negative, _graphs, _runtime, _checks;
    private static void Check(bool condition, string label)
    { _checks++; if (!condition) throw new InvalidOperationException("frame-to-this: " + label); }

    internal static void Run()
    {
        void Accept(string name, Fixture f)
        {
            var statements = f.Hir.Statements.ToArray(); var nodes = f.Block.Nodes.ToArray();
            Proof.Witness? proof = f.Record();
            Check(proof != null && f.Match(proof), name);
            Check(statements.SequenceEqual(f.Hir.Statements) && nodes.SequenceEqual(f.Block.Nodes), name + " retains original evaluation");
            _positive++;
        }
        Accept("complete original frame value", new());
        Accept("nested single reference value", new(nested: true));
        var adjacent = new Fixture();
        adjacent.Types[-72] = adjacent.Data.Long; adjacent.Types[-56] = adjacent.Data.Long;
        adjacent.Variables[(-72, adjacent.Data.Long.Key)] = new HVar { Type = adjacent.Data.Long };
        adjacent.Variables[(-56, adjacent.Data.Long.Key)] = new HVar { Type = adjacent.Data.Long };
        adjacent.RawCells[-80] = 8; adjacent.RawCells[-48] = 8;
        adjacent.Conflicts.Add(-128); adjacent.ScalarConflicts.Add(-112);
        Accept("disjoint adjacent cells and distant conflicts", adjacent);
        var tail = new Fixture(voidCaller: true); tail.Mark.Op = Op.TailCall;
        Accept("void tail exact mark", tail);
        void Reject(string name, Action<Fixture> change)
        {
            var f = new Fixture(); Proof.Witness? proof = f.Record();
            Check(proof != null && f.Match(proof), name + " baseline");
            change(f); Check(!f.Match(proof!), name); _negative++;
        }
        Reject("source semantic provenance lost", f => f.Bound = false);
        Reject("wrong architecture register set", f => f.Function.Regs = RegisterModel.Win64);
        Reject("caller changed to static", f => f.Caller.Flags |= MethodDef.Static);
        Reject("caller declaring owner replaced", f => f.Caller.DeclaringType = f.Data.Wrapper);
        Reject("caller convention unknown", f => f.Abi.Known = false);
        Reject("caller shared runtime", f => f.Abi.UsesFullySharedRuntime = true);
        Reject("caller shared return buffer", f => f.Abi.UsesFullySharedReturnBuffer = true);
        Reject("caller this register changed", f => f.ChangeThis(a => a with { Position = 1 }));
        Reject("caller this width changed", f => f.ChangeThis(a => a with { Size = 4 }));
        Reject("caller this pass changed", f => f.ChangeThis(a => a with { Pass = PassKind.Indirect }));
        Reject("caller this type changed", f => f.ChangeThis(a => a with { Type = f.Data.Token.Sig }));
        Reject("caller duplicate this", f => f.Abi.Params.Add(f.Abi.This!));
        Reject("original native this identity replaced", f => f.Function.Params[0] = f.Parameter(0));
        Reject("original native SP identity replaced", f => f.Function.Params[31] = f.Parameter(31));
        Reject("native this is a reload", f => { f.Receiver.Op = Op.Load; f.Receiver.In = [f.Stack]; });
        Reject("source narrow load", f => f.Load.Type = VT.I32);
        Reject("source atomic load", f => f.Load.Aux = "atomic");
        Reject("source no longer native load", f => f.Load.Op = Op.Add);
        Reject("source frame address moved", f => f.Load.In[0] = f.At(f.Stack, -72));
        Reject("source addend mutated", f => f.Load.In[0].In[1].Imm = -72);
        Reject("source in different native block", f => f.Load.Block = f.Other);
        Reject("source PC changed", f => f.Load.Addr += 4);
        Reject("source load dead", f => f.Load.Dead = true);
        Reject("source load disappeared", f => f.Block.Nodes.Remove(f.Load));
        Reject("native store disappeared", f => f.Block.Nodes.Remove(f.Store));
        Reject("native store reversed before load", f => { f.Block.Nodes.Remove(f.Store); f.Block.Nodes.Insert(0, f.Store); });
        Reject("native store atomic", f => f.Store.Aux = "atomic");
        Reject("native stored value replaced", f => f.Store.In[1] = f.Parameter(1));
        Reject("native destination moved", f => f.Store.In[0] = f.At(f.Receiver, 32));
        Reject("native store PC changed", f => f.Store.Addr += 4);
        Reject("intervening source read", f => f.InsertBefore(f.Store, new Node { Op = Op.Load, Type = VT.I64, In = [f.Stack] }));
        Reject("intervening source call", f => f.InsertBefore(f.Store, new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x9000 } }));
        Reject("intervening native store", f => f.InsertBefore(f.Mark, new Node { Op = Op.Store, In = [f.Stack, f.Constant(0)] }));
        Reject("intervening native read before mark", f => f.InsertBefore(f.Mark, new Node { Op = Op.Load, Type = VT.I64, In = [f.Stack] }));
        Reject("source frame type removed", f => f.Types.Remove(-64));
        Reject("source frame type changed", f => f.Types[-64] = f.Data.Wrapper.Sig);
        Reject("source frame variable removed", f => f.Variables.Clear());
        Reject("source frame variable replaced", f => f.Variables[(-64, f.Source.Type!.Key)] = new HVar { Type = f.Source.Type! } );
        Reject("source variable expression replaced", f => f.Source.Variable = new HVar { Type = f.Source.Type!, AddressTaken = true });
        Reject("source variable declaration changed", f => f.Source.Variable.Type = f.Data.Long);
        Reject("source annotation removed", f => f.Source.Type = null);
        Reject("source annotation conflicts", f => f.Source.Type = f.Data.Wrapper.Sig);
        Reject("source not addressable frame owner", f => f.Source.Variable.AddressTaken = false);
        Reject("source exact conflict", f => f.Conflicts.Add(-64));
        Reject("source interior conflict", f => f.Conflicts.Add(-60));
        Reject("source interior scalar conflict", f => f.ScalarConflicts.Add(-57));
        Reject("raw cell overlaps source", f => f.RawCells[-68] = 8);
        Reject("raw cell inside source", f => f.RawCells[-60] = 4);
        Reject("raw cell starts at source", f => f.RawCells[-64] = 8);
        Reject("typed frame starts inside source", f => f.Types[-60] = f.Data.Int);
        Reject("typed frame overlaps from earlier start", f => f.Types[-68] = f.Data.Long);
        Reject("distinct frame variable overlaps from earlier start", f => f.Variables[(-68, f.Data.Long.Key)] = new HVar { Type = f.Data.Long });
        Reject("distinct frame variable starts inside source", f => f.Variables[(-60, f.Data.Int.Key)] = new HVar { Type = f.Data.Int });
        Reject("same HVar wrong type key at same offset", f => f.Variables[(-64, f.Data.Long.Key)] = f.Source.Variable);
        Reject("same HVar aliases another disjoint offset", f => f.Variables[(-32, f.Source.Type!.Key)] = f.Source.Variable);
        Reject("whole HIR assignment removed", f => f.Hir.Statements.Clear());
        Reject("another HIR assignment follows", f => f.Hir.Statements.Add(new HAssign(f.Target, f.Source)));
        Reject("whole HIR assignment address changed", f => f.Assignment.Address += 4);
        Reject("whole HIR target replaced", f => f.Assignment.Target = new HLocal(f.Source.Variable) { Type = f.Source.Type });
        Reject("whole HIR source replaced", f => f.Assignment.Value = new HLocal(f.Source.Variable) { Type = f.Source.Type });
        Reject("HIR scope changed", f => f.Hir.Scope = 1);
        Reject("managed this index changed", f => f.Owner.Index = 0);
        Reject("managed this annotation changed", f => f.Owner.Type = f.Data.Token.Sig);
        Reject("field receiver replaced", f => f.Target.Object = new HArg(-1) { Type = f.Data.State.Sig });
        Reject("field identity changed", f => f.Target.Field = f.Data.State.Fields[4]);
        Reject("field annotation changed", f => f.Target.Type = f.Data.Wrapper.Sig);
        Reject("field declaring annotation changed", f => f.Target.DeclaringType = f.Data.Wrapper.Sig);
        Reject("owner becomes reference class", f => f.Data.State.IsValueType = false);
        Reject("source becomes reference class", f => f.Data.Token.IsValueType = false);
        Reject("source becomes byref-like", f => f.Data.Token.IsByRefLike = true);
        Reject("source grows beyond one slot", f => f.Data.Token.Sizes = new RawTypeSizes(32, -1, 0, 0));
        Reject("source GC leaf replaced by numeric bits", f => f.Data.Token.Fields[0].Type = f.Data.Long);
        Reject("source GC leaf moves", f => f.Data.Token.Fields[0].Offset = 24);
        Reject("source gets an overlapping extra leaf", f => f.Data.Token.Fields = [.. f.Data.Token.Fields, new FieldDef {
            DeclaringType = f.Data.Token, Name = "Alias", Type = f.Data.Object, Offset = 16, Attrs = 6 }]);
        Reject("source leaf becomes static", f => f.Data.Token.Fields[0].Attrs |= FieldDef.Static);
        Reject("target raw field offset moves", f => f.Target.Field.Offset += 8);
        Reject("owner sibling layout moves across target", f => f.Data.State.Fields[4].Offset = f.Target.Field.Offset);
        Reject("target raw field type changed", f => f.Target.Field.Type = f.Data.Wrapper.Sig);
        Reject("target becomes static", f => f.Target.Field.Attrs |= FieldDef.Static);
        Reject("marker addresses wrong GC slot", f => f.Mark.In[0] = f.At(f.Receiver, 32));
        Reject("marker moves to different block", f => f.Mark.Block = f.Other);
        Reject("marker removed", f => f.Block.Nodes.Remove(f.Mark));
        Reject("marker indirect", f => ((CallInfo)f.Mark.Aux!).Indirect = true);
        Reject("marker intrinsic", f => ((CallInfo)f.Mark.Aux!).Intrinsic = "unknown");
        Reject("marker noreturn", f => ((CallInfo)f.Mark.Aux!).NoReturn = true);
        Reject("marker has extra argument", f => f.Mark.In = [f.Mark.In[0], f.Constant(0)]);
        Reject("marker ABI slot changed", f => ((CallInfo)f.Mark.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("marker physically nonvoid", f => f.Mark.Type = VT.I64);
        Reject("marker has no original address", f => f.Mark.Addr = 0);
        Reject("nonvoid managed tail", f => f.Mark.Op = Op.TailCall);
        Reject("live physical marker return in another block", f => f.LiveProjection(false));
        Reject("live physical marker return in phi list", f => f.LiveProjection(true));

        void RejectBefore(string name, Action<Fixture> change)
        {
            var f = new Fixture(); change(f); Check(f.Record() == null, name + " rejected at capture"); _negative++;
        }
        RejectBefore("reference-class destination", f => f.Data.State.IsValueType = false);
        RejectBefore("reference-class source", f => f.Data.Token.IsValueType = false);
        RejectBefore("numeric-only source", f => f.Data.Token.Fields[0].Type = f.Data.Long);
        RejectBefore("incomplete larger source", f => f.Data.Token.Sizes = new RawTypeSizes(32, -1, 0, 0));
        RejectBefore("unproved overlapping source leaf", f => f.Data.Token.Fields = [.. f.Data.Token.Fields,
            new FieldDef { DeclaringType = f.Data.Token, Name = "Extra", Type = f.Data.Object, Offset = 16, Attrs = 6 }]);
        RejectBefore("source raw field offset changed before capture", f => f.Data.Token.Fields[0].Offset = 24);
        RejectBefore("pre-existing wrong frame type key", f => f.Variables[(-64, f.Data.Long.Key)] = f.Source.Variable);
        RejectBefore("pre-existing same variable at later offset", f => f.Variables[(-32, f.Source.Type!.Key)] = f.Source.Variable);
        RejectBefore("pre-existing earlier typed overlap", f => f.Types[-68] = f.Data.Long);
        RejectBefore("pre-existing raw overlap", f => f.RawCells[-60] = 4);
        RejectBefore("pre-existing source conflict", f => f.Conflicts.Add(-60));
        foreach (int offset in new[] { -65, -60, 0, 8 })
        { Check(new Fixture().Record(offset) == null, "wrong/unaligned/nonnegative frame source offset " + offset); _negative++; }

        foreach (bool variablesOnly in new[] { false, true })
        {
            var before = new Fixture();
            if (variablesOnly) before.Variables[(-80, before.Data.Wrapper.Sig.Key)] = new HVar { Type = before.Data.Wrapper.Sig };
            else before.Types[-80] = before.Data.Wrapper.Sig;
            Check(before.Layouts.SizeOf(before.Data.Wrapper.Sig).Size == 8, "prime earlier frame extent cache");
            before.Data.Wrapper.Sizes = new RawTypeSizes(48, -1, 0, 0);
            Check(before.Record() == null, "prior frame grows into source before capture: variablesOnly=" + variablesOnly); _negative++;
        }
        var prior = new Fixture(); prior.Types[-80] = prior.Data.Wrapper.Sig;
        Proof.Witness? priorProof = prior.Record(); Check(priorProof != null, "prior disjoint layout before capture");
        prior.Data.Wrapper.Sizes = new RawTypeSizes(48, -1, 0, 0);
        Check(!prior.Match(priorProof!), "cached earlier frame extent cannot grow into source"); _negative++;

        CheckInitialInternedFrameSignature();

        byte[] fragment = Convert.FromHexString("a214669460da073728008052680200b9e85740f9e00313aa080c05f8e1031faa41f3f397");
        Check(Convert.ToHexString(SHA256.HashData(fragment)).ToLowerInvariant() ==
            "b3f634ecbf5e7ec9929785dd734f102510e3a913aa733d9ebaff9d8e17c4ba5d", "original 021A6 native window");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fragment.AsSpan(16)), 0x22309E4) is
            { Op: A64Op.Ldr, Rd: 8, Rn: A64Instruction.Sp, Size: 8, Imm: 168, Mode: A64Mode.Offset }, "original complete frame load");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fragment.AsSpan(24)), 0x22309EC) is
            { Op: A64Op.Str, Rd: 8, Rn: 0, Size: 8, Imm: 80, Mode: A64Mode.PreIndex }, "original complete value-this store");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fragment.AsSpan(32)), 0x22309F4) is
            { Op: A64Op.Bl, Target: 0x1F2D6F8 }, "original mark-only helper");

        foreach (var test in new (string Name, GraphFixture Fixture, bool Accepted)[] {
            ("ordinary frame whole copy", new(), true), ("nested frame whole copy", new(nested: true), true),
            ("unknown marker contract", new(proved: false), false), ("wrong marked slot", new(wrongSlot: true), false),
            ("narrow native source", new(narrow: true), false), ("native read separates load and store", new(intervening: true), false),
            ("native this spill reload requires separate proof", new(spillReceiver: true), false),
        })
        {
            HMethod body = test.Fixture.Build(); CheckGraph(test.Name, body, test.Accepted, test.Fixture.Data);
            if (test.Accepted && !test.Fixture.Nested) EmitAndRun(test.Fixture.Data, test.Fixture.Caller, body);
        }
        foreach (bool proved in new[] { true, false })
        {
            var f = new NativeFixture(proved); HMethod body = f.Build();
            CheckGraph("original native frame/store fragment proved=" + proved, body, proved, f.Data);
            if (proved) EmitAndRun(f.Data, f.Caller, body);
        }
        Console.WriteLine($"FRAME_SINGLE_REFERENCE_COPY_SMOKE_PASS positive={_positive} negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime} checks={_checks}");
    }

    private static void CheckInitialInternedFrameSignature()
    {
        var f = new Fixture(); SigFactory sigs = f.Data.Model.Sigs;
        var large = new ModelType { Index = 90, Name = "Large", IsValueType = true, Assembly = f.Data.State.Assembly,
            BaseType = f.Data.State.BaseType, Flags = ModelType.SequentialLayout, Sizes = new RawTypeSizes(48, -1, 0, 0) };
        large.Sig = sigs.TypeDef(large);
        large.Fields = Enumerable.Range(0, 4).Select(i => new FieldDef { DeclaringType = large,
            Name = "N" + i, Type = f.Data.Long, Offset = 16 + i * 8, Attrs = 6 }).ToArray();
        ModelType GenericValue(int index, int variableIndex, string name)
        {
            var type = new ModelType { Index = index, Name = name, IsValueType = true, Assembly = f.Data.State.Assembly,
                BaseType = f.Data.State.BaseType, Flags = ModelType.SequentialLayout };
            type.GenericParameters = [new GenericParam { Index = variableIndex, Position = 0, Name = "T", OwnerType = type }];
            type.Sig = sigs.TypeDef(type); return type;
        }
        ModelType box = GenericValue(91, 910, "Box`1"), wrapper = GenericValue(92, 920, "FrameWrapper`1");
        box.Fields = [new FieldDef { DeclaringType = box, Name = "Value", Type = sigs.GenericParam(box.GenericParameters[0]), Offset = 16, Attrs = 6 }];
        wrapper.Fields = [new FieldDef { DeclaringType = wrapper, Name = "Box",
            Type = sigs.GenericInst(box, [sigs.GenericParam(wrapper.GenericParameters[0])]), Offset = 16, Attrs = 6 }];
        f.Data.Model.Types = [.. f.Data.Model.Types, large, box, wrapper];
        f.Data.Model.Fields = [.. f.Data.Model.Fields, .. large.Fields, .. box.Fields, .. wrapper.Fields];
        GenericInstSig root = sigs.GenericInst(wrapper, [large.Sig]), interned = sigs.GenericInst(box, [large.Sig]);
        f.Types[-80] = sigs.GenericInst(wrapper, [f.Data.Token.Sig]);
        Proof.Witness? valid = f.Record();
        Check(valid != null && f.Match(valid), "canonical disjoint generic frame extent remains supported"); _positive++;
        Check(new LayoutCalculator(f.Data.Model).SizeOf(root).Size == 32, "earlier canonical generic frame spans 32 bytes");
        interned.Arguments[0] = f.Data.Token.Sig; // Key is still Box<Large> in the shared factory.
        f.Types[-80] = root;
        Check(f.Layouts.SizeOf(root).Size == 8 && new LayoutCalculator(f.Data.Model).SizeOf(root).Size == 8,
            "shared stale intern defeats old and fresh extent-only calculations");
        Check(f.Record() == null, "noncanonical instantiated field cannot conceal earlier-frame overlap"); _negative++;
    }

    private static void CheckGraph(string name, HMethod body, bool accepted, SingleReferenceMetadata data)
    {
        _graphs++; bool residual = body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
        Check(residual != accepted, name + ": " + string.Join("; ", body.Problems));
        if (!accepted) return;
        Check(body.Problems.Count == 0, name + " no other opaque markers");
        Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
            a.Target is HField field && ReferenceEquals(field.Field, data.State.Fields[3]) && a.Value is HLocal),
            name + " keeps original whole-value local assignment");
    }

    private sealed class Fixture
    {
        internal readonly SingleReferenceMetadata Data = new();
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new(), Other = new() { Id = 1 };
        internal readonly HBlock Hir = new();
        internal readonly Node Receiver = new() { Op = Op.Param, Type = VT.I64, Imm = 0 };
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
        internal readonly Node Load, Store, Mark;
        internal readonly MethodDef Caller;
        internal readonly MethodAbi Abi;
        internal readonly LayoutCalculator Layouts;
        internal readonly HArg Owner;
        internal readonly HLocal Source;
        internal readonly HField Target;
        internal readonly HAssign Assignment;
        internal readonly Dictionary<int, TypeSig> Types = [];
        internal readonly Dictionary<(int Offset, string TypeKey), HVar> Variables = [];
        internal readonly Dictionary<int, int> RawCells = [];
        internal readonly HashSet<int> Conflicts = [], ScalarConflicts = [];
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true, ManagedVoid;
        internal Fixture(bool nested = false, bool voidCaller = false)
        {
            TypeSig type = nested ? Data.Wrapper.Sig : Data.Token.Sig; Data.State.Fields[3].Type = type;
            Caller = MakeCaller(Data, type, voidCaller); Layouts = new(Data.Model); Abi = new Aapcs64Abi(Data.Model, Layouts).For(Caller, [], []);
            Function.Params[0] = Receiver; Function.Params[31] = Stack; Function.Blocks.AddRange([Block, Other]);
            Load = new Node { Op = Op.Load, Type = VT.I64, Block = Block, Addr = 0x1020, In = [At(Stack, -64)] };
            Store = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1030, In = [At(Receiver, 24), Load] };
            Mark = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1038, In = [At(Receiver, 24)],
                Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Owner = new HArg(-1) { Type = Data.State.Sig };
            Source = new HLocal(new HVar { Type = type, AddressTaken = true }) { Type = type };
            Target = new HField { Object = Owner, Field = Data.State.Fields[3], Type = type, DeclaringType = Data.State.Sig };
            Assignment = new HAssign(Target, Source) { Address = Store.Addr }; Hir.Statements.Add(Assignment);
            Types[-64] = type; Variables[(-64, type.Key)] = Source.Variable; Block.Nodes.AddRange([Load, Store, Mark]); ManagedVoid = voidCaller;
        }
        internal Node Parameter(int position) => new() { Op = Op.Param, Type = VT.I64, Imm = position };
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
        internal void ChangeThis(Func<AbiParam, AbiParam> change)
        { int at = Abi.Params.FindIndex(a => a.Role == ParamRole.This); Abi.Params[at] = change(Abi.Params[at]); }
        internal void InsertBefore(Node before, Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(before), node); }
        internal void LiveProjection(bool phi)
        {
            var n = new Node { Op = Op.Proj, Type = VT.I64, Block = Other, In = [Mark], Imm = CallResult.IntReturn };
            if (phi) Other.Phis.Add(n); else Other.Nodes.Add(n); Used.Add(n);
        }
        internal Proof.Witness? Record(int sourceOffset = -64) => Proof.Record(Store, Assignment, Receiver, Stack, sourceOffset, Caller, Abi, Function, Hir,
            new(Types, Variables, RawCells, Conflicts, ScalarConflicts), Data.Model, Layouts, Data.Model.Sigs, () => Bound);
        internal bool Match(Proof.Witness proof) => Proof.CanElide(proof, Mark, Mark.In[0], Hir, ManagedVoid, Used.Contains);
    }

    private static MethodDef MakeCaller(SingleReferenceMetadata data, TypeSig type, bool voidCaller = false)
    {
        var caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = data.State, Flags = 6,
            ReturnType = voidCaller ? data.Model.Sigs.Primitive(Il2CppTypeEnum.Void) : type,
            Parameters = [new ParamDef { Position = 0, Name = "input", Type = type }] };
        data.Host.Methods = []; data.State.Methods = [caller]; data.Model.Methods = [caller]; return caller;
    }
    private static Helpers MarkHelpers(bool proved)
    {
        var helpers = new Helpers(); helpers.Add(HirFixture.Barrier,
            new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing mark-only contract")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        return helpers;
    }

    private sealed class GraphFixture
    {
        internal readonly SingleReferenceMetadata Data = new();
        internal readonly MethodDef Caller;
        internal readonly bool Nested;
        private readonly ProgramAnalysis _analysis;
        private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        private readonly TypeSig _type;
        internal GraphFixture(bool nested = false, bool proved = true, bool wrongSlot = false, bool narrow = false,
            bool intervening = false, bool spillReceiver = false)
        {
            Nested = nested; _type = nested ? Data.Wrapper.Sig : Data.Token.Sig; Data.State.Fields[3].Type = _type;
            Caller = MakeCaller(Data, _type); _analysis = new(Data.Model, MarkHelpers(proved));
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1100 }; _function.Blocks.Add(block);
            Node Param(int position) { Node n = _function.NewNode(Op.Param, VT.I64, null); n.Imm = position; _function.Params[position] = n; return n; }
            Node Add(Op op, VT type, params Node[] inputs)
            { Node n = _function.NewNode(op, type, block, inputs); n.Addr = 0x1000 + (ulong)block.Nodes.Count * 4; block.Nodes.Add(n); return n; }
            Node Constant(long value) { Node n = _function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
            Node At(Node root, long offset) => Add(Op.Add, VT.I64, root, Constant(offset));
            Node receiver = Param(0), argument = Param(1), stack = Param(31);
            Node source = At(stack, -64); Add(Op.Store, VT.None, source, argument);
            if (spillReceiver) { Node spill = At(stack, -40); Add(Op.Store, VT.None, spill, receiver); receiver = Add(Op.Load, VT.I64, spill); }
            Node loaded = Add(Op.Load, narrow ? VT.I32 : VT.I64, source);
            if (intervening) Add(Op.Load, VT.I64, At(stack, -112));
            Node destination = At(receiver, 24); Add(Op.Store, VT.None, destination, loaded);
            Node mark = Add(Op.Call, VT.None, wrongSlot ? At(receiver, 32) : destination);
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node result = Add(Op.Load, VT.I64, destination); Add(Op.Return, VT.None, result);
        }
        internal HMethod Build() => new HirBuilder(_analysis, new LiftedMethod { Method = Caller,
            Abi = _analysis.Abi.For(Caller, [], []), Function = _function, Normalization = new NormalizeResult() },
            knownFrameTypes: new Dictionary<int, TypeSig> { [-64] = _type }).Build();
    }

    private sealed class NativeFixture
    {
        internal readonly SingleReferenceMetadata Data;
        internal readonly MethodDef Caller;
        private readonly ProgramAnalysis _analysis;
        private readonly Function _function;
        internal NativeFixture(bool proved)
        {
            const ulong originalStart = 0x22309E4;
            byte[] original = Convert.FromHexString("e85740f9e00313aa080c05f8e1031faa41f3f397");
            uint[] setup = [0xD10383FFu, 0xF90057E1u, 0xAA0003F3u];
            byte[] memory = new byte[setup.Length * 4 + original.Length + 12];
            for (int i = 0; i < setup.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(i * 4), setup[i]);
            original.CopyTo(memory, setup.Length * 4); int after = setup.Length * 4 + original.Length;
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after), 0xF9402A60u); // ldr x0,[x19,#80]
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 4), 0x910383FFu);
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 8), 0xD65F03C0u);
            var image = new ClosedAggregateCopyImage(memory, originalStart - (ulong)(setup.Length * 4));
            Data = new(image); Data.State.Fields[3].Offset = 96; Data.State.Sizes = new RawTypeSizes(128, -1, 0, 0);
            Caller = MakeCaller(Data, Data.Token.Sig); _analysis = new(Data.Model, MarkHelpers(proved));
            var lifter = new A64Lifter(new Context(image)); _function = lifter.Lift(image.MemoryStart);
            Check(lifter.UnsupportedCounts.Count == 0 && _function.Problems.Count == 0, "frozen frame fragment lifts");
            foreach (Node ret in _function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [ret.In[0]];
            ParkedAddresses.Canonicalize(_function); DeadCode.Run(_function);
        }
        internal HMethod Build() => new HirBuilder(_analysis, new LiftedMethod { Method = Caller,
            Abi = _analysis.Abi.For(Caller, [], []), Function = _function, Normalization = new NormalizeResult() },
            knownFrameTypes: new Dictionary<int, TypeSig> { [-56] = Data.Token.Sig }).Build();
        private sealed class Context(NativeImage image) : ILiftContext
        {
            public NativeImage Image => image;
            public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == HirFixture.Barrier;
            public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
            public bool IsNoReturn(ulong target) => false;
            public CallReturn ReturnOf(ulong target) => CallReturn.Void;
            public CallShape? ShapeOf(ulong target) => target == HirFixture.Barrier ? new CallShape {
                Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4],
                Returns = CallReturn.Void, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } : null;
        }
    }

    private static void EmitAndRun(SingleReferenceMetadata data, MethodDef caller, HMethod body)
    {
        string name = "FrameSingleReference_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));
        foreach (ModelType definition in new[] { data.Host, data.Token, data.Wrapper, data.State })
        {
            var emitted = new TypeDefinition("FrameSingleReferenceFixture", definition.Name,
                Mono.Cecil.TypeAttributes.Public | (definition.IsValueType ? Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout : 0),
                definition.IsValueType ? module.ImportReference(typeof(ValueType)) : module.TypeSystem.Object);
            module.Types.Add(emitted); types.Add(definition, emitted);
            foreach (FieldDef field in definition.Fields)
            {
                TypeReference type = field.Type.Definition is ModelType named ? types[named] : field.Type switch {
                    PrimitiveSig { Element: Il2CppTypeEnum.I4 } => module.TypeSystem.Int32,
                    PrimitiveSig { Element: Il2CppTypeEnum.I8 } => module.TypeSystem.Int64,
                    PrimitiveSig { Element: Il2CppTypeEnum.R4 } => module.TypeSystem.Single,
                    _ => module.TypeSystem.Object };
                var created = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, type);
                emitted.Fields.Add(created); fields.Add(field, created);
            }
        }
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, types[data.Token]);
        run.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, types[data.Token]));
        types[data.State].Methods.Add(run); methods.Add(caller, run);
        string? error = new BodyEmitter(emitter, data.Model).Emit(caller, body);
        Check(error == null, "complete frame-copy method emits: " + error);
        Check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Stfld && i.Operand is FieldReference field && field.Name == "Value"),
            "generated caller keeps complete typed target store");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference method && method.DeclaringType.Name == "__Rewind"),
            "generated caller has no opaque marker stub");
        using var stream = new MemoryStream(); assembly.Write(stream); var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type state = loaded.GetType("FrameSingleReferenceFixture.State", true)!, token = loaded.GetType("FrameSingleReferenceFixture.Token", true)!;
        object owner = Activator.CreateInstance(state)!; state.GetField("Pad0")!.SetValue(owner, 123);
        foreach (object? reference in new object?[] { new object(), new object(), null })
        {
            object input = Activator.CreateInstance(token)!; token.GetField("Source")!.SetValue(input, reference);
            object returned = state.GetMethod("Run")!.Invoke(owner, [input])!;
            Check(ReferenceEquals(token.GetField("Source")!.GetValue(returned), reference), "CLR returns exact frame reference/null");
            Check(ReferenceEquals(token.GetField("Source")!.GetValue(state.GetField("Value")!.GetValue(owner)), reference), "CLR retains complete target value and clears old reference");
            Check((int)state.GetField("Pad0")!.GetValue(owner)! == 123, "CLR independent sibling remains unchanged"); _runtime++;
        }
    }
}
