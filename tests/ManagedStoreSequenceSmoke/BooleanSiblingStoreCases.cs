using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using Proof = Rewind.Analysis.Recover.ManagedParametricReferenceStoreBarrierProof;

// The central runner builds and executes these fixtures. This source does not
// claim any new original-method hit or a validated exported assembly.
internal static partial class BooleanSiblingStoreCases
{
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        for (int mode = 0; mode < 6; mode++)
        {
            var f = new Fixture(mode);
            Node[] native = f.Block.Nodes.ToArray(); HStmt[] managed = f.Hir.Statements.ToArray();
            Check(f.Match(), "exact original byte bool siblings, mode=" + mode);
            Check(native.SequenceEqual(f.Block.Nodes) && managed.SequenceEqual(f.Hir.Statements),
                "the proof leaves original source, normalization and field effects in place");
            Check(f.Witness?.BooleanSibling != null, "bool uses its dedicated storage and ABI witness");
            _positive++;
        }
        var narrow = new Fixture(2);
        narrow.Stores[1].In[1].In[0] = new Node { Op = Op.Trunc, Type = VT.I32, In = [narrow.Parameters[2]] };
        narrow.Record(); Check(narrow.Match(), "declared bool through the exact I64/I32/I8 incoming path"); _positive++;
        var instance = new Fixture(2, instance: true);
        Check(instance.Match(), "instance bool argument index differs from its exact physical register position"); _positive++;
        var maskedInstance = new Fixture(4, instance: true);
        Check(maskedInstance.Match(), "original byte mask keeps the instance bool argument ABI"); _positive++;
        var local = new Fixture(2);
        var variable = new HVar { Type = local.Data.Owner.Sig, Name = "retainedOwner" };
        local.SetRoot(new HLocal(variable) { Type = variable.Type }); local.Record();
        Check(local.Match(), "existing stable local owner contract can retain bool siblings"); _positive++;
        variable.AddressTaken = true;
        Check(!local.Match(), "escaped local owner invalidates the Boolean witness"); _negative++;

        void Reject(string label, Action<Fixture> change, int mode = 2, bool rerecord = false)
        {
            var f = new Fixture(mode); Check(f.Match(), label + ": baseline");
            change(f); if (rerecord) f.Record();
            Check(!f.Match(), label); _negative++;
        }
        foreach (byte bad in new byte[] { 2, 255 })
            Reject("noncanonical bool byte " + bad, f => {
                f.Stores[1].In[1].Imm = bad; ((HConst)f.Bindings[1]).Value = bad;
            }, mode: 1, rerecord: true);
        Reject("true cannot stand for raw zero", f => f.Stores[1].In[1].Imm = 0, mode: 1, rerecord: true);
        Reject("byte bool storage cannot widen to Int32", f => f.Stores[1].In[1].Type = VT.I32, rerecord: true);
        Reject("incoming byte must originate in the exact I64 argument", f => f.Parameters[2].Type = VT.I32, rerecord: true);
        Reject("unproved narrow I16 truncation is not a bool ABI", f =>
            f.Stores[1].In[1].In[0] = new Node { Op = Op.Trunc, Type = VT.I16, In = [f.Parameters[2]] }, rerecord: true);
        Reject("a wide mask before truncation is outside this exact byte-store proof", f =>
            f.Stores[1].In[1].In[0] = new Node { Op = Op.And, Type = VT.I64,
                In = [f.Parameters[2], new Node { Op = Op.Const, Type = VT.I64, Imm = 1 }] }, rerecord: true);
        foreach (int mask in new[] { 0, 2, 255 })
            Reject("only the original one-bit byte mask qualifies: " + mask,
                f => f.Stores[1].In[1].In[1].Imm = mask, mode: 4, rerecord: true);
        Reject("byte mask operand cannot have a wider native type",
            f => f.Stores[1].In[1].In[1].Type = VT.I64, mode: 4, rerecord: true);
        Reject("an OR is not the original byte normalization",
            f => f.Stores[1].In[1].Op = Op.Or, mode: 4, rerecord: true);
        Reject("normalizing an arbitrary Int32 parameter does not prove a declared bool source",
            f => f.Data.Caller.Parameters[2].Type = f.Data.Int, mode: 4, rerecord: true);
        Reject("captured mask constant stays frozen", f => {
            var proof = f.BooleanProof(1);
            f.Stores[1].In[1].In[1].Imm = 2;
            Check(!proof.Current(), "Boolean witness itself rejects a changed original mask");
        }, mode: 4);
        Reject("captured masked argument identity stays frozen",
            f => f.Stores[1].In[1].In[0].In[0] = f.Parameters[3], mode: 4);
        Reject("declared Int32 cannot become a bool by annotation", f => f.Data.Caller.Parameters[2].Type = f.Data.Int, rerecord: true);
        Reject("declared byte cannot become a bool by annotation", f => f.Data.Caller.Parameters[2].Type = f.Data.Byte, rerecord: true);
        Reject("unknown caller ABI", f => f.Abi.Known = false, rerecord: true);
        Reject("wrong bool ABI width", f => f.ChangeAbi(p => p with { Size = 4 }), rerecord: true);
        Reject("wrong bool ABI bank", f => f.ChangeAbi(p => p with { Pass = PassKind.Float }), rerecord: true);
        Reject("wrong bool physical register", f => f.ChangeAbi(p => p with { Position = 3 }), rerecord: true);
        Reject("stack parameter is outside the bounded bool ABI", f => f.ChangeAbi(p => p with { Position = 8 }), rerecord: true);
        Reject("duplicate bool argument descriptors", f => f.Abi.Params.Add(f.Abi.Params.Single(p =>
            p.Role == ParamRole.Argument && p.ArgumentIndex == 2)), rerecord: true);
        Reject("fully shared runtime argument mapping stays outside this proof", f => f.Abi.UsesFullySharedRuntime = true, rerecord: true);
        Reject("fully shared return buffer stays outside this proof", f => f.Abi.UsesFullySharedReturnBuffer = true, rerecord: true);
        Reject("canonical incoming parameter identity is required", f =>
            f.Function.Params[f.Function.Regs.IntArgs[2]] = new Node { Op = Op.Param, Type = VT.I64,
                Imm = f.Function.Regs.IntArgs[2] }, rerecord: true);
        Reject("stale input expression", f => f.Stores[1].In[1].In[0] = f.Parameters[3]);
        Reject("stale source argument index", f => ((HArg)f.Assignments[1].Value).Index = 3);
        Reject("stale caller signature", f => f.Data.Caller.Parameters[2].Type = f.Data.Byte);
        Reject("stale caller ABI snapshot", f => f.ChangeAbi(p => p with { ArgumentIndex = 4 }));
        Reject("stale register model", f => f.Function.Regs = RegisterModel.Win64);
        Reject("stale target declaring annotation", f =>
            ((HField)f.Assignments[1].Target).DeclaringType = f.Data.Object);
        Reject("stale owner canonical signature", f => f.Data.Owner.Sig = f.Data.Object);
        Reject("changed separately retained receiver identity", f => {
            var target = (HField)f.Assignments[1].Target;
            target.Object = new HArg(0) { Type = f.Data.Owner.Sig };
            f.Record(); Check(f.Match(), "equal receiver was explicitly captured before mutation");
            ((HArg)target.Object!).Index = 1;
        });
        Reject("same-owner bool field cannot replace the captured target", f => {
            var saved = f.BooleanProof(1);
            ((HField)f.Assignments[1].Target).Field = f.Data.FlagB;
            Check(!saved.Current(), "independent Boolean witness also freezes the exact field identity");
        });
        Reject("stale sibling field offset", f => f.Data.FlagA.Offset++);
        Reject("stale unrelated owner field offset", f => f.Data.Count.Offset++);
        Reject("stale complete field membership", f => f.Data.Owner.Fields = f.Data.Owner.Fields.Skip(1).ToArray());
        Reject("overlapping bool and reference slots", f => f.Data.FlagA.Offset = 32, rerecord: true);
        Reject("explicit owner layout", f => f.Data.Owner.Flags = TypeDef.ExplicitLayout, rerecord: true);
        Reject("bool field cannot itself authorize a GC marker", f => f.Call.In[0] = f.At(f.Data.FlagA.Offset));
        Reject("same displacement on another native owner", f => f.Call.In[0].In[0] =
            new Node { Op = Op.Param, Type = VT.I64, Imm = 6 });
        Reject("different retained managed owner", f => ((HField)f.Assignments[1].Target).Object =
            new HArg(1) { Type = f.Data.Owner.Sig });
        Reject("a loaded owner keeps the existing root refusal", f => {
            f.NativeRoot.Op = Op.Load; f.NativeRoot.In = [f.Parameters[1]];
        }, rerecord: true);
        Reject("value owners are outside the existing class proof", f => f.Data.Owner.IsValueType = true, rerecord: true);
        Reject("native call between the stores and marker", f => f.Insert(new Node {
            Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x3000 } }));
        Reject("native call between the original reference and bool siblings", f =>
            f.Block.Nodes.Insert(1, new Node { Op = Op.Call, Type = VT.None, Block = f.Block,
                Aux = new CallInfo { Target = 0x3000 } }));
        Reject("native read between the stores and marker", f => f.Insert(new Node {
            Op = Op.Load, Type = VT.I64, In = [f.NativeRoot] }));
        Reject("control edge between the stores and marker", f => f.Insert(new Node { Op = Op.Jump }));
        Reject("managed effect between the stores and marker", f => f.Hir.Statements.Add(new HEval(new HOpaque("gap"))));
        Reject("original managed store ordering", f => f.Hir.Statements.Reverse());
        Reject("original native store ordering", f => f.Block.Nodes.Reverse());
        Reject("native exception scope stays captured", f => f.Block.Scope = 0);
        Reject("managed and native exception scope must agree", f => f.Hir.Scope = 0);
        Reject("nonvoid tail marker", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("used physical helper return " + lane, f => {
                var other = new Block { Id = 1 }; f.Function.Blocks.Add(other);
                var node = new Node { Op = Op.Proj, Type = VT.I64, Block = other, In = [f.Call], Imm = lane };
                other.Nodes.Add(node); f.Used.Add(node);
            });
        Reject("bool cannot start a reference witness chain", f => {
            f.Hir.Statements.RemoveAt(0); f.Block.Nodes.Remove(f.Stores[0]);
            f.Stores.RemoveAt(0); f.Assignments.RemoveAt(0); f.Bindings.RemoveAt(0);
        }, rerecord: true);
        for (int mode = 0; mode < 6; mode++)
        {
            var f = new Graph(mode); HMethod body = f.Build(); GraphCheck(f, body, accepted: true);
            EmitAndRun(f, body);
        }
        // A prepared native witness may bind either mask order when the caller
        // supplies the exact bool argument. The actual builder currently keeps
        // a left-constant mask as HBinary, so that input must remain refused.
        foreach (var f in new[] { new Graph(2, proved: false), new Graph(2, gap: true),
            new Graph(5, commutedMask: true) })
            GraphCheck(f, f.Build(), accepted: false);
        Console.WriteLine($"BOOLEAN_SIBLING_STORE_PASS positive={_positive} negative={_negative} graphs={_graphs} clr={_runtime} checks={_checks}; original_hits_not_claimed");
    }

    private static void GraphCheck(Graph f, HMethod body, bool accepted)
    {
        bool barrier = body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
        Check(barrier != accepted, $"fresh builder preserves exactly the helper-capability and intervening-effect boundary; mode={f.Mode}; expected accepted={accepted}; problems={string.Join("; ", body.Problems)}\n{HirPrinter.Canonical(body)}");
        if (accepted) Check(body.Problems.Count == 0, "fresh Boolean builder graph is clean: " + string.Join("; ", body.Problems));
        string[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HField).Select(a => ((HField)a.Target).Field.Name).ToArray();
        Check(stores.SequenceEqual(f.Mode == 3 ? new[] { "Reference", "FlagA", "Count", "FlagB" } :
            new[] { "Reference", "FlagA", "FlagB" }), "fresh builder retains every original typed field store in order");
        _graphs++;
    }

    private sealed class DataModel
    {
        internal readonly Il2CppModel Model;
        internal readonly TypeDef Owner;
        internal readonly TypeSig Object, Bool, Byte, Int, Void;
        internal readonly FieldDef Reference, FlagA, FlagB, Count;
        internal readonly MethodDef Caller, Producer;
        internal DataModel(bool instance = false)
        {
            var seed = new ClosedAggregateCopyMetadata(true); Model = seed.Model; var sigs = Model.Sigs;
            Object = sigs.Primitive(Il2CppTypeEnum.Object); Bool = sigs.Primitive(Il2CppTypeEnum.Boolean);
            Byte = sigs.Primitive(Il2CppTypeEnum.U1); Int = sigs.Primitive(Il2CppTypeEnum.I4);
            Void = sigs.Primitive(Il2CppTypeEnum.Void);
            Owner = new TypeDef { Index = 9990, Namespace = "BooleanSiblingFixture", Name = "Owner", Flags = 1,
                Assembly = seed.State.Assembly, BaseType = Model.Types.Single(t => t.ReflectionName == "System.Object").Sig,
                Sizes = new RawTypeSizes(40, -1, 0, 0) };
            Owner.Sig = sigs.TypeDef(Owner);
            FieldDef Define(string name, TypeSig type, int offset, int index) => new() {
                DeclaringType = Owner, Name = name, Type = type, Offset = offset, Attrs = 6, Index = index };
            Count = Define("Count", Int, 16, 100); FlagA = Define("FlagA", Bool, 24, 101);
            FlagB = Define("FlagB", Bool, 25, 102); Reference = Define("Reference", Object, 32, 103);
            Owner.Fields = [Count, FlagA, FlagB, Reference];
            Caller = new MethodDef { Index = 0, Address = 0x1000, Name = "Run", DeclaringType = Owner,
                Flags = (ushort)((instance ? 0 : MethodDef.Static) | 6), ReturnType = Void,
                Parameters = (instance ? new[] { Object, Bool, Bool, Int } : new[] { Owner.Sig, Object, Bool, Bool, Int }).Select((t, i) =>
                    new ParamDef { Index = i, Position = i, Name = "arg" + i, Type = t }).ToArray() };
            Producer = new MethodDef { Index = 1, Address = 0x2000, Name = "Produce", DeclaringType = Owner,
                Flags = MethodDef.Static | 6, ReturnType = Object,
                Parameters = [new ParamDef { Index = 5, Position = 0, Name = "input", Type = Object }] };
            Owner.Methods = [Caller, Producer]; Model.Types = [.. Model.Types, Owner]; Model.Methods = [Caller, Producer];
            Model.Parameters = [.. Caller.Parameters, .. Producer.Parameters];
            Model.Fields = [.. Model.Types.SelectMany(t => t.Fields)]; Model.MethodsByAddress[0x2000] = [Producer];
        }
        internal HField Field(HExpr owner, FieldDef field) => new() {
            Object = owner, Field = field, DeclaringType = owner.Type, Type = field.Type };
    }

    private sealed class Fixture
    {
        internal readonly DataModel Data;
        internal readonly Function Function = new() { Address = 0x1000, End = 0x1200, Regs = RegisterModel.Arm64 };
        internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1200 };
        internal readonly HBlock Hir = new() { Id = 0 };
        internal readonly LayoutCalculator Layouts;
        internal readonly MethodAbi Abi;
        internal readonly Node[] Parameters = new Node[5];
        internal readonly Node NativeRoot, Call;
        internal HExpr Root;
        internal readonly List<Node> Stores = [];
        internal readonly List<HAssign> Assignments = [];
        internal readonly List<HExpr> Bindings = [];
        internal readonly HashSet<Node> Used = [];
        internal bool ManagedVoid = true;
        internal Proof.Witness? Witness;
        internal Fixture(int mode, bool instance = false)
        {
            Data = new DataModel(instance);
            Layouts = new LayoutCalculator(Data.Model); Abi = new Aapcs64Abi(Data.Model, Layouts).For(Data.Caller, [], []);
            Function.Blocks.Add(Block); Root = new HArg(instance ? -1 : 0) { Type = Data.Owner.Sig };
            for (int i = 0; i < Parameters.Length; i++) {
                int register = Function.Regs.IntArgs[i];
                Parameters[i] = new Node { Op = Op.Param, Type = VT.I64, Imm = register };
                Function.Params.Add(register, Parameters[i]);
            }
            NativeRoot = Parameters[0];
            Add(Data.Reference, Parameters[1], new HArg(instance ? 0 : 1) { Type = Data.Object });
            for (int i = 0; i < 2; i++) {
                HExpr value = mode < 2 ? new HConst(mode == 1, Data.Bool) : new HArg(i + (instance ? 1 : 2)) { Type = Data.Bool };
                HExpr binding = mode < 2 ? new HConst((byte)mode, Data.Byte) : value;
                Node native = mode < 2 ? new Node { Op = Op.Const, Type = VT.I8, Imm = mode } :
                    new Node { Op = Op.Trunc, Type = VT.I8, In = [Parameters[i + 2]] };
                if (mode >= 4)
                {
                    if (mode == 5) native.In[0] = new Node { Op = Op.Trunc, Type = VT.I32, In = [Parameters[i + 2]] };
                    var mask = new Node { Op = Op.Const, Type = VT.I8, Imm = 1 };
                    native = new Node { Op = Op.And, Type = VT.I8,
                        In = mode == 5 ? [mask, native] : [native, mask] };
                }
                Add(i == 0 ? Data.FlagA : Data.FlagB, native, value, binding);
                if (mode == 3 && i == 0) Add(Data.Count,
                    new Node { Op = Op.Trunc, Type = VT.I32, In = [Parameters[4]] }, new HArg(instance ? 3 : 4) { Type = Data.Int });
            }
            Call = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1080,
                In = [At(Data.Reference.Offset)], Aux = new CallInfo { Target = HirFixture.Barrier,
                    Slots = [new(ArgSlotKind.IntReg, 0)] } };
            Block.Nodes.Add(Call); Record();
        }
        internal Node At(int offset) => new() { Op = Op.Add, Type = VT.I64,
            In = [NativeRoot, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
        private void Add(FieldDef field, Node native, HExpr value, HExpr? binding = null)
        {
            ulong pc = 0x1000UL + (ulong)Stores.Count * 4;
            var store = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = pc, In = [At(field.Offset), native] };
            var assignment = new HAssign(Data.Field(Root, field), value) { Address = pc };
            Stores.Add(store); Assignments.Add(assignment); Bindings.Add(binding ?? value);
            Block.Nodes.Add(store); Hir.Statements.Add(assignment);
        }
        internal void Record()
        {
            Witness = null;
            for (int i = 0; i < Stores.Count; i++) Witness = Proof.Record(Stores[i], Assignments[i], Bindings[i], Root, Root,
                NativeRoot, 0, Layouts, Data.Model.Sigs, Function.Blocks, null, Witness, Function, Abi, Data.Caller);
        }
        internal bool Match() => Witness != null && Proof.CanElide(Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
        internal ManagedBooleanSiblingStoreProof.Witness BooleanProof(int index)
        {
            for (Proof.Witness? p = Witness; p != null; p = p.Previous)
                if (ReferenceEquals(p.Store, Stores[index]) && p.BooleanSibling != null) return p.BooleanSibling;
            throw new InvalidOperationException("missing exact Boolean witness");
        }
        internal void SetRoot(HExpr root)
        { Root = root; foreach (HAssign assignment in Assignments) ((HField)assignment.Target).Object = root; }
        internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
        internal void ChangeAbi(Func<AbiParam, AbiParam> change)
        {
            int index = Abi.Params.FindIndex(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 2);
            Abi.Params[index] = change(Abi.Params[index]);
        }
    }

    private sealed class Graph
    {
        internal readonly DataModel Data = new();
        internal readonly int Mode;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function = new() { Address = 0x1000, End = 0x1200, Regs = RegisterModel.Arm64 };
        private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x1200 };
        internal Graph(int mode, bool proved = true, bool gap = false, bool commutedMask = false)
        {
            Mode = mode; var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "exact mark-only") {
                ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            Analysis = new ProgramAnalysis(Data.Model, helpers); Function.Blocks.Add(_block);
            Node[] parameters = Enumerable.Range(0, 5).Select(i => {
                int register = Function.Regs.IntArgs[i];
                var n = new Node { Id = Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = register };
                Function.Params.Add(register, n); return n;
            }).ToArray();
            Node Constant(long value, VT type = VT.I64) => new() {
                Id = Function.NextId++, Op = Op.Const, Type = type, Imm = value };
            Node At(int offset, ulong pc) => Add(Op.Add, VT.I64, pc, [parameters[0], Constant(offset)]);
            Node producer = Add(Op.Call, VT.None, 0x1000, [parameters[1], Constant(0)]);
            producer.Aux = new CallInfo { Target = 0x2000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            Node result = Add(Op.Proj, VT.I64, 0x1000, [producer]); result.Imm = CallResult.IntReturn;
            Add(Op.Store, VT.None, 0x1004, [At(Data.Reference.Offset, 0x1004), result]);
            ulong pc = 0x1008;
            for (int i = 0; i < 2; i++) {
                Node value = mode < 2 ? Constant(mode, VT.I8) : Add(Op.Trunc, VT.I8, pc, [parameters[i + 2]]);
                if (mode >= 4)
                {
                    if (mode == 5)
                    {
                        // Build the original conversion order, before the byte truncation.
                        _block.Nodes.Remove(value);
                        Node word = Add(Op.Trunc, VT.I32, pc, [parameters[i + 2]]);
                        value.In[0] = word; _block.Nodes.Add(value);
                    }
                    Node mask = Constant(1, VT.I8);
                    value = Add(Op.And, VT.I8, pc, commutedMask ? [mask, value] : [value, mask]);
                }
                Add(Op.Store, VT.None, pc, [At(i == 0 ? Data.FlagA.Offset : Data.FlagB.Offset, pc), value]); pc += 4;
                if (mode == 3 && i == 0) {
                    Node count = Add(Op.Trunc, VT.I32, pc, [parameters[4]]);
                    Add(Op.Store, VT.None, pc, [At(Data.Count.Offset, pc), count]); pc += 4;
                }
            }
            if (gap) { Node call = Add(Op.Call, VT.None, pc, []); call.Aux = new CallInfo { Target = 0x3000 }; pc += 4; }
            Node mark = Add(Op.Call, VT.None, pc, [At(Data.Reference.Offset, pc)]);
            mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Add(Op.Return, VT.None, pc + 4, []);
        }
        private Node Add(Op operation, VT type, ulong pc, Node[] inputs)
        {
            var node = new Node { Id = Function.NextId++, Op = operation, Type = type, Addr = pc, Block = _block, In = inputs };
            _block.Nodes.Add(node); return node;
        }
        internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Data.Caller,
            Abi = Analysis.Abi.For(Data.Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
    }
}
