using System.Buffers.Binary;
using System.Security.Cryptography;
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
using Rewind.Runtime;
using Copy = Rewind.Analysis.Recover.ManagedClosedAggregateCopyBarrierProof;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using Lane = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Lane;
using ModelType = Rewind.Model.TypeDef;

internal static partial class ClassClosedAggregateCopyCases
{
    private static int _checks, _positive, _negative, _graphs;
    private static void Check(bool condition, string label)
    { if (!condition) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(string label, ProofFixture fixture)
        {
            Node[] native = fixture.Block.Nodes.ToArray();
            HStmt[] hir = fixture.Hir.Statements.ToArray();
            Check(fixture.Match(), label);
            Check(native.SequenceEqual(fixture.Block.Nodes) && hir.SequenceEqual(fixture.Hir.Statements),
                label + " observes the retained copy without changing it");
            _positive++;
        }
        void Reject(string label, Action<ProofFixture> mutation, bool recapture = false)
        {
            var fixture = new ProofFixture();
            Check(fixture.Match(), label + " starts with a valid witness");
            mutation(fixture);
            if (recapture) fixture.Record();
            Check(!fixture.Match(), label);
            _negative++;
        }
        foreach (bool whole in new[] { false, true })
        {
            Accept("two scalar lanes through original class this, whole=" + whole, new(whole: whole));
            Accept("equivalent reversed lane order, whole=" + whole, new(reverse: true, whole: whole));
            Accept("one complete reference lane, whole=" + whole, new(narrow: true, whole: whole));
        }
        Reject("ordinary value-owner rule cannot silently authorize a class", f => f.Record(includeOwner: false));
        Reject("original native parameter identity", f => f.Function.Params[0] = new Node { Op = Op.Param, Type = VT.I64 });
        Reject("original native parameter register", f => f.Receiver.Imm = 1);
        Reject("source frame is the original stack parameter", f => f.Function.Params[f.Function.Regs.StackPointer] = f.Receiver);
        Reject("source stack parameter provenance", f => f.Stack.Aux = "other");
        Reject("phi is not original this", f => f.Receiver.Op = Op.Phi);
        Reject("parameter auxiliary provenance", f => f.Receiver.Aux = "other");
        Reject("original function register model", f => f.Function.Regs = RegisterModel.Win64);
        Reject("witness cannot be transplanted to a new block inventory", f => f.Function.Blocks = [f.Block]);
        Reject("original method address", f => f.Data.Caller.Address++);
        Reject("caller cannot become static", f => f.Data.Caller.Flags |= MethodDef.Static);
        Reject("caller definition belongs to original model", f => f.Data.Model.Methods = []);
        Reject("owner definition belongs to original model", f => f.Data.Model.Types[0] = f.Data.Model.Types[1]);
        Reject("owner definition index is frozen", f => f.Data.State.Index = -1);
        Reject("owner cannot become a value type", f => f.Data.State.IsValueType = true);
        Reject("owner base cannot change", f => f.Data.State.BaseType = f.Data.Base.Awaiter.Sig);
        Reject("class field inventory is frozen", f => f.Data.State.Fields = [f.Data.Current]);
        Reject("original target field belongs to model", f => f.Data.Model.Fields[f.Data.Current.Index] = f.Data.State.Fields[0]);
        Reject("field offset cannot use a stale layout", f => f.Data.Current.Offset += 8);
        Reject("static field cannot inherit instance proof", f => f.Data.Current.Attrs |= 0x10);
        Reject("field declaration owner is frozen", f => f.Data.Current.DeclaringType = f.Data.Base.Task);
        Reject("source annotation cannot invent an aggregate", f => f.Source.Type = f.Data.String);
        Reject("source declaration cannot be retagged", f => f.Source.Variable.Type = f.Data.String);
        Reject("source frame remains addressable", f => f.Source.Variable.AddressTaken = false);
        Reject("owner annotation cannot override ABI", f => f.Owner.Type = f.Data.String);
        Reject("target annotation cannot replace closed type", f => f.Target.Type = f.Data.Base.Task.Sig);
        Reject("target declaring type cannot change", f => f.Target.DeclaringType = f.Data.Base.Awaiter.Sig);
        Reject("original HArg receiver cannot be substituted", f =>
            f.Target.Object = new HArg(-1) { Type = f.Data.State.Sig });
        Reject("closed generic arguments remain canonical", f =>
            ((GenericInstSig)f.Data.Aggregate).Arguments[0] = f.Data.String);
        Reject("nested generic field metadata is frozen", f => f.Data.Reference.Type = f.Data.Integer);
        Reject("byref-like aggregate cannot inhabit a class", f => f.Data.Base.Task.IsByRefLike = true, true);
        Reject("boxed/unboxed offset mismatch", f => f.Stores[0].In[0] = f.At(f.Receiver, 8), true);
        Reject("partial destination copy", f => f.Stores[1].Dead = true, true);
        Reject("overlapping destination lanes", f => f.Stores[1].In[0] = f.Stores[0].In[0], true);
        Reject("source and destination offsets must agree", f => f.Loads[1].In[0] = f.At(f.Stack, -16), true);
        Reject("full width source load", f => f.Loads[0].Type = VT.I32, true);
        Reject("load cannot be moved after first store", f =>
        { f.Block.Nodes.Remove(f.Loads[1]); f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Stores[0]) + 1, f.Loads[1]); });
        Reject("intervening call remains an effect", f => f.BeforeMark(new Node
            { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x1234 } }));
        Reject("intervening native load remains an effect", f => f.BeforeMark(new Node
            { Op = Op.Load, Type = VT.I64, In = [f.Stack] }));
        Reject("retained HIR value cannot be replaced", f => f.Writes[0].Value = new HConst(null, f.Data.String));
        Reject("extra HIR evaluation prevents elision", f => f.Hir.Statements.Add(new HEval(new HOpaque("later"))));
        Reject("mark must name the actual GC leaf", f => f.Mark.In[0] = f.At(f.Receiver, 32));
        Reject("mark cannot name a different object", f => f.Mark.In[0] = f.At(new Node { Op = Op.Param, Type = VT.I64 }, 24));
        Reject("mark cannot accept an extra source argument", f => f.Mark.In = [f.Mark.In[0], f.Constant(0)]);
        Reject("live physical helper result remains diagnostic", f =>
        {
            var projection = new Node { Op = Op.Proj, Type = VT.I64, In = [f.Mark],
                Imm = CallResult.IntReturn, Block = f.Block };
            f.Block.Nodes.Add(projection); f.Used.Add(projection);
        });

        foreach (bool renamed in new[] { false, true })
        foreach (bool split in new[] { false, true })
        {
            var fixture = new NativeFixture(renamed: renamed, split: split);
            Check(fixture.CopyLoads.Length == 2 && fixture.CopyStores.Length == 2 &&
                fixture.CopyLoads.All(n => n.Type == VT.I64) &&
                fixture.CopyStores.All(n => n.In[1] is { Op: Op.Load, Type: VT.I64 }),
                "real Q instructions remain two complete I64 source/store lanes");
            if (!renamed)
            {
                Check(Convert.ToHexString(SHA256.HashData(fixture.Fragment)).ToLowerInvariant() ==
                    "6b9e460ef5d0aec70bec67d6b96b440b4018441d13e5a09f9c2536d5c43fb5dc", "06001C8D original five-instruction copy fragment SHA");
                Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fixture.Fragment), NativeFixture.CopyPc)
                    is { Op: A64Op.Ldr, Vector: true, Size: 16 }, "original Q load at 0x21DF4FC");
                Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fixture.Fragment.AsSpan(12)), NativeFixture.CopyPc + 12)
                    is { Op: A64Op.Str, Vector: true, Size: 16, Rn: 19, Imm: 24 }, "original class-field Q store at 0x21DF508");
            }
            HMethod body = fixture.Build(); _graphs++;
            if (body.Problems.Count != 0) Console.Error.WriteLine(HirPrinter.Canonical(body));
            Check(body.Problems.Count == 0, "actual class copy graph: " + string.Join("; ", body.Problems));
            Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                a.Address == NativeFixture.CopyPc + 12 && ContainsCurrent(a.Target, fixture.Data.Current)),
                "original class-field write and its native PC remain");
            Check(!body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                a.Target is HField field && ReferenceEquals(field.Field, fixture.Data.Current) &&
                a.Value is HTypeExpr { Op: HTypeOp.Default }), "complete typed copy is not replaced with default");
            _positive++;
        }
        foreach (var fixture in new[] { new NativeFixture(proved: false), new NativeFixture(wrongMark: true) })
        {
            HMethod body = fixture.Build(); _graphs++;
            Check(body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "unproved helper or scalar mark keeps original graph diagnostic");
            _negative++;
        }
        Console.WriteLine($"CLASS_CLOSED_AGGREGATE_COPY_PASS positive={_positive} negative={_negative} hir_graphs={_graphs} checks={_checks}");
    }

    private static bool ContainsCurrent(HExpr expression, FieldDef current)
    {
        for (int depth = 0; depth < 8 && expression is HField field; depth++)
        {
            if (ReferenceEquals(field.Field, current)) return true;
            if (field.Object == null) return false;
            expression = field.Object;
        }
        return false;
    }

    private sealed class Data
    {
        internal readonly ClosedAggregateCopyMetadata Base;
        internal Il2CppModel Model => Base.Model;
        internal ModelType State => Base.State;
        internal readonly TypeSig Aggregate, String, Integer;
        internal readonly FieldDef Current, Reference, Value;
        internal readonly MethodDef Caller;
        internal readonly int Size;
        internal Data(NativeImage? image = null, bool narrow = false, bool canonicalObject = false)
        {
            Base = new(false, image, canonicalObject: canonicalObject); Size = narrow ? 8 : 16;
            String = Model.Sigs.Primitive(Il2CppTypeEnum.String);
            Integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            Aggregate = Model.Sigs.GenericInst(Base.Task, [Integer]);
            Reference = Base.Task.Fields[0]; Reference.Type = String;
            Value = Base.Task.Fields[1];
            Base.Task.Fields = narrow ? [Reference] : [Reference, Value];
            State.IsValueType = false; State.Flags = 1;
            State.BaseType = Model.Types.Single(t => t.Namespace == "System" && t.Name == "Object").Sig;
            Current = new FieldDef { Name = "Current", DeclaringType = State, Type = Aggregate, Offset = 24, Attrs = 6 };
            State.Fields = [
                new FieldDef { Name = "State", DeclaringType = State, Type = Integer, Offset = 16, Attrs = 6 },
                Current,
                new FieldDef { Name = "Thread", DeclaringType = State, Type = Integer, Offset = 24 + Size, Attrs = 6 }];
            Model.Fields = [.. State.Fields, .. Base.Task.Fields, .. Base.Awaiter.Fields];
            for (int i = 0; i < Model.Fields.Length; i++) Model.Fields[i].Index = i;
            Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = State, Flags = 6,
                Address = image?.MemoryStart ?? 0x1000, ReturnType = String,
                Parameters = [new ParamDef { Position = 0, Name = "label", Type = String },
                    new ParamDef { Position = 1, Name = "value", Type = Integer }] };
            Model.Methods = [Caller]; State.Methods = [Caller];
        }
        internal HField Field(HExpr owner, FieldDef field) => new()
        {
            Object = owner, Field = field, DeclaringType = owner.Type,
            Type = Model.Sigs.Substitute(field.Type, owner.Type is GenericInstSig g ? g.Arguments : [], []),
        };
    }

    private sealed class ProofFixture
    {
        internal readonly Data Data;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000 };
        internal readonly Block Block = new() { Id = 7, Start = 0x1000, End = 0x1100 };
        internal readonly HBlock Hir = new() { Id = 7 };
        internal readonly Node Receiver = new() { Op = Op.Param, Type = VT.I64, Imm = 0 };
        internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = A64Lifter.VarSp };
        internal readonly HArg Owner;
        internal readonly HField Target;
        internal readonly HLocal Source;
        internal readonly Node[] Loads, Stores;
        internal readonly HAssign[] Writes;
        internal readonly Node Mark;
        internal readonly HashSet<Node> Used = [];
        internal readonly LayoutCalculator Layouts;
        internal readonly MethodAbi Abi;
        internal readonly bool Whole;
        internal readonly int[] Order;
        internal Copy.Witness? Witness;

        internal ProofFixture(bool reverse = false, bool whole = false, bool narrow = false, bool canonicalObject = false)
        {
            Data = new(narrow: narrow, canonicalObject: canonicalObject); Whole = whole;
            Function.Blocks.Add(Block); Function.Params[0] = Receiver;
            Function.Params[Function.Regs.StackPointer] = Stack;
            Layouts = new(Data.Model); Abi = new Aapcs64Abi(Data.Model, Layouts).For(Data.Caller, [], []);
            Owner = new HArg(-1) { Type = Data.State.Sig }; Target = Data.Field(Owner, Data.Current);
            Source = new HLocal(new HVar { Type = Data.Aggregate, AddressTaken = true }) { Type = Data.Aggregate };
            Writes = Data.Base.Task.Fields.Select(f => new HAssign(Data.Field(Target, f), Data.Field(Source, f))).ToArray();
            Order = narrow ? [0] : reverse ? [1, 0] : [0, 1];
            Loads = Enumerable.Range(0, Data.Size / 8).Select(i => new Node { Op = Op.Load, Type = VT.I64,
                Block = Block, Addr = 0x1004, In = [At(Stack, -32 + i * 8)] }).ToArray();
            Stores = Enumerable.Range(0, Data.Size / 8).Select(i => new Node { Op = Op.Store,
                Block = Block, Addr = 0x1008, In = [At(Receiver, 24 + i * 8), Loads[i]] }).ToArray();
            if (Whole) Hir.Statements.Add(new HAssign(Target, Source) { Address = 0x1008 });
            else foreach (int index in Order) Hir.Statements.Add(Writes[index]);
            Mark = new Node { Op = Op.Call, Block = Block, Addr = 0x100C, In = [At(Receiver, 24)],
                Aux = new CallInfo { Target = NativeFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.AddRange([.. Order.Select(i => Loads[i]), .. Order.Select(i => Stores[i]), Mark]);
            Record();
        }
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
        internal void BeforeMark(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Mark), node); }
        internal void Record(bool includeOwner = true)
        {
            var owner = includeOwner ? Copy.CaptureClassOwner(Data.Model, Layouts, Function, Data.Caller, Abi,
                Owner, Target, Receiver) : null;
            if (Whole)
            {
                Witness = Copy.RecordWhole(Block.Nodes.Where(n => n.Op is Op.Load or Op.Store).ToArray(),
                    (HAssign)Hir.Statements.Single(), Receiver, Stack, -32, Target, Owner, Source,
                    Layouts, Data.Model.Sigs, 8, Function.Blocks, owner);
                return;
            }
            var lanes = new List<Lane>();
            foreach (int index in Order)
            {
                Lane? lane = ManagedAggregateCopyBarrierProof.Capture(Stores[index], [Writes[index]]);
                if (lane == null) { Witness = null; return; }
                lanes.Add(lane);
            }
            Witness = Copy.Record(lanes, Receiver, Stack, -32, Target, Owner, Source, Layouts,
                Data.Model.Sigs, 8, Function.Blocks, owner);
        }
        internal bool Match() => Witness != null &&
            Copy.CanElide(Witness, Mark, Mark.In.FirstOrDefault(), Hir, true, Used.Contains);
    }

    private sealed class NativeFixture
    {
        internal const ulong CopyPc = 0x21DF4FC, Barrier = 0x1F2D6F8;
        internal readonly Data Data;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function;
        internal readonly Node[] CopyLoads, CopyStores;
        internal readonly byte[] Fragment;
        internal NativeFixture(bool renamed = false, bool split = false, bool proved = true, bool wrongMark = false,
            bool canonicalObject = false, bool constructor = false)
        {
            // These five instructions are saved from original 06001C8D. The setup
            // supplies an already typed stack value without running the original model.
            int register = renamed ? 21 : 19, vector = renamed ? 3 : 0;
            uint[] copy = [0x3DC003E0u | (uint)vector,
                0x91000000u | (uint)((wrongMark ? 32 : 24) << 10) | (uint)(register << 5),
                0xAA1F03E1u, 0x3C818000u | (uint)(register << 5) | (uint)vector, 0x97F5387Bu];
            Fragment = new byte[copy.Length * 4];
            for (int i = 0; i < copy.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Fragment.AsSpan(i * 4), copy[i]);
            uint[] setup = [0xD10083FFu, 0xAA0003E0u | (uint)register, 0xA9007FFFu, 0xF90003E1u, 0xB9000BE2u];
            if (constructor) setup = [0xD10083FFu, 0xAA0003E0u | (uint)register, 0xA9007FFFu,
                0x910003E0u, 0xAA1F03E3u, 0x943368D5u];
            if (split) setup = [.. setup, 0x14000001u];
            if (constructor)
            {
                ulong pc = CopyPc - (ulong)(setup.Length * 4) + 20;
                setup[5] = 0x94000000u | (uint)(((long)0x2EB984C - (long)pc) >> 2) & 0x03ffffffu;
            }
            byte[] memory = new byte[setup.Length * 4 + Fragment.Length + 12];
            for (int i = 0; i < setup.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(i * 4), setup[i]);
            Fragment.CopyTo(memory, setup.Length * 4);
            int after = setup.Length * 4 + Fragment.Length;
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after), 0xF9400C00u | (uint)(register << 5));
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 4), 0x910083FFu);
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 8), 0xD65F03C0u);
            var image = new ClosedAggregateCopyImage(memory, CopyPc - (ulong)(setup.Length * 4));
            Data = new(image, canonicalObject: canonicalObject);
            if (constructor)
            {
                var ctor = new MethodDef { Index = 1, Name = ".ctor", DeclaringType = Data.Base.Task,
                    Flags = 6, ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                    Parameters = [new ParamDef { Position = 0, Name = "text", Type = Data.String },
                        new ParamDef { Position = 1, Name = "value", Type = Data.Model.Sigs.GenericParam(Data.Base.Task.GenericParameters[0]) }] };
                var instance = new MethodInst { Method = ctor, SpecIndex = 0, Address = 0x2EB984C,
                    ClassArguments = [Data.Integer] };
                Data.Model.Methods = [Data.Caller, ctor]; Data.Base.Task.Methods = [ctor];
                Data.Model.MethodInsts = [instance]; Data.Model.InstsByAddress[instance.Address] = [instance];
            }
            var helpers = new Helpers();
            helpers.Add(Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing exact mark-only contract")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            Analysis = new(Data.Model, helpers);
            var lifter = new A64Lifter(new Context(image, constructor)); Function = lifter.Lift(image.MemoryStart);
            if (lifter.UnsupportedCounts.Count != 0 || Function.Problems.Count != 0)
                throw new InvalidOperationException("class-copy fragment lift: " + string.Join("; ", Function.Problems));
            foreach (Node ret in Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [ret.In[0]];
            ParkedAddresses.Canonicalize(Function); DeadCode.Run(Function);
            CopyLoads = Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Load && n.Addr == CopyPc).ToArray();
            CopyStores = Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Store && n.Addr == CopyPc + 12).ToArray();
        }
        internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Data.Caller,
            Abi = Analysis.Abi.For(Data.Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
            knownFrameTypes: new Dictionary<int, TypeSig> { [-32] = Data.Aggregate }).Build();
        private sealed class Context(NativeImage image, bool constructor) : ILiftContext
        {
            public NativeImage Image => image;
            public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == Barrier || constructor && address == 0x2EB984C;
            public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
            public bool IsNoReturn(ulong target) => false;
            public CallShape? ShapeOf(ulong target) => target == Barrier ? new CallShape
            { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4],
                Returns = CallReturn.Void, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } :
                constructor && target == 0x2EB984C ? new CallShape { Count = 4,
                    Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)],
                    IsFloat = new bool[4], IsDouble = new bool[4], Returns = CallReturn.Void } : null;
            public CallReturn ReturnOf(ulong target) => CallReturn.Void;
        }
    }
}
