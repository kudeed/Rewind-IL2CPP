using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class SelectStringGraphCases
{
    internal static (int Graphs, int Runtime) Run(Action<bool, string> check)
    {
        int graphs = 0, runtime = 0;
        foreach (bool valueOwner in new[] { false, true })
        foreach (bool inverse in new[] { false, true })
        {
            var fixture = new Fixture(valueOwner, inverse);
            HMethod body = fixture.Build(); string printed = HirPrinter.Canonical(body);
            Console.WriteLine("SELECT_STRING_GRAPH " + valueOwner + "/" + inverse + "\n" + printed);
            check(body.Problems.Count == 0 && !printed.Contains("WriteBarrier", StringComparison.Ordinal),
                "complete builder removes only the exact mark for the retained string Select");
            HAssign[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HField f && ReferenceEquals(f.Field, fixture.Target)).ToArray();
            check(stores.Length == 1 && stores[0].Address == fixture.Store.Addr && stores[0].Value is HSelect,
                "one original conditional string field assignment stays at its native PC");
            check(ReferenceEquals(fixture.Store.In[1], fixture.Select), "the native Select input remains original");
            runtime += SelectStringRuntimeCases.Run(fixture, body, check); graphs++;
        }
        foreach (string mode in new[] { "unproved-helper", "literal-mismatch", "live-return" })
        {
            var fixture = new Fixture(true, true, mode != "unproved-helper");
            if (mode == "literal-mismatch") fixture.Select.In[1] = fixture.Constant(1);
            if (mode == "live-return")
            {
                Node projection = fixture.Add(fixture.Work, Op.Proj, VT.I64, fixture.Mark.Addr, fixture.Mark);
                projection.Imm = CallResult.IntReturn;
                fixture.Work.Nodes.Remove(projection); fixture.Work.Nodes.Insert(fixture.Work.Nodes.IndexOf(fixture.Mark) + 1, projection);
                fixture.Work.Nodes[^1].In = [projection];
            }
            HMethod body = fixture.Build();
            check(HirPrinter.Canonical(body).Contains("WriteBarrier", StringComparison.Ordinal),
                "complete builder keeps the mark: " + mode); graphs++;
        }
        return (graphs, runtime);
    }

    internal sealed class Fixture
    {
        internal readonly Il2CppModel Model;
        internal readonly TypeDef Owner, Panel, Item;
        internal readonly FieldDef Target, Member, Flag;
        internal readonly FieldDef[] Padding;
        internal readonly MethodDef Caller, Produce, Observe;
        internal readonly bool Inverse, ValueOwner;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        internal readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1020 };
        internal readonly Block Work = new() { Id = 1, Start = 0x1020, End = 0x1080 };
        internal readonly Node Store, Mark, Select, Produced;
        internal Fixture(bool valueOwner, bool inverse, bool proved = true)
        {
            ValueOwner = valueOwner; Inverse = inverse;
            var data = new ClosedAggregateCopyMetadata(false); Model = data.Model; var sigs = Model.Sigs;
            TypeSig str = sigs.Primitive(Il2CppTypeEnum.String), boolean = sigs.Primitive(Il2CppTypeEnum.Boolean);
            TypeDef objectDef = Model.Types.Single(t => t.ReflectionName == "System.Object");
            TypeDef valueDef = Model.Types.Single(t => t.ReflectionName == "System.ValueType");
            TypeDef Define(string name, bool value, int index) {
                var d = new TypeDef { Index = index, Name = name, Namespace = "SelectStringFixture",
                    Assembly = data.State.Assembly, Flags = value ? 0x101u | TypeDef.SequentialLayout : 1,
                    IsValueType = value, BaseType = value ? valueDef.Sig : objectDef.Sig,
                    Sizes = new RawTypeSizes(24, -1, 0, 0) }; d.Sig = sigs.TypeDef(d); return d;
            }
            Owner = Define("Owner", valueOwner, Model.Types.Length);
            Panel = Define("Panel", false, Model.Types.Length + 1);
            Item = Define("Reward", false, Model.Types.Length + 2);
            Target = new FieldDef { Index = Model.Fields.Length, Name = "Value", DeclaringType = Owner, Type = str,
                Offset = valueOwner ? 48 : 16, Attrs = 6 };
            // Match the original state-machine shape: a field within a larger
            // byref value owner, not a one-reference whole-aggregate assignment.
            if (valueOwner) Owner.Sizes = new RawTypeSizes(56, -1, 0, 0);
            Padding = valueOwner ? Enumerable.Range(0, 4).Select(i => new FieldDef {
                Index = Model.Fields.Length + 3 + i, Name = "Prefix" + i, DeclaringType = Owner,
                Type = sigs.Primitive(Il2CppTypeEnum.I8), Offset = 16 + 8 * i, Attrs = 6 }).ToArray() : [];
            Member = new FieldDef { Index = Model.Fields.Length + 1, Name = "Item", DeclaringType = Panel, Type = Item.Sig, Offset = 16, Attrs = 6 };
            Flag = new FieldDef { Index = Model.Fields.Length + 2, Name = "Special", DeclaringType = Item, Type = boolean, Offset = 16, Attrs = 6 };
            Owner.Fields = [.. Padding, Target]; Panel.Fields = [Member]; Item.Fields = [Flag];
            Model.Types = [.. Model.Types, Owner, Panel, Item]; Model.Fields = [.. Model.Fields, Target, Member, Flag, .. Padding];
            ParamDef[] Parameters(params TypeSig[] types) => types.Select((t,i) => new ParamDef { Index = i, Position = i, Name = "arg" + i, Type = t }).ToArray();
            Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Owner, Address = 0x1000,
                Flags = 6, ReturnType = str, Parameters = Parameters(Panel.Sig, boolean, boolean) };
            Produce = new MethodDef { Index = 1, Name = "Produce", DeclaringType = Owner, Address = 0x2000,
                Flags = MethodDef.Static | 6, ReturnType = Panel.Sig, Parameters = Parameters(Panel.Sig, boolean) };
            Observe = new MethodDef { Index = 2, Name = "Observe", DeclaringType = Owner, Address = 0x3000,
                Flags = MethodDef.Static | 6, ReturnType = str, Parameters = Parameters(Panel.Sig, str, boolean) };
            Owner.Methods = [Caller, Produce, Observe]; Model.Methods = Owner.Methods;
            Model.MethodsByAddress.Add(Produce.Address, [Produce]); Model.MethodsByAddress.Add(Observe.Address, [Observe]);
            var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(Model)!;
            usages[0x9000] = new MetadataUsage(UsageKind.StringLiteral, 0) { String = "Play" };
            usages[0x9008] = new MetadataUsage(UsageKind.StringLiteral, 1) { String = "PlayBest" };
            var helpers = new Helpers(); helpers.Add(HirFixture.Barrier,
                new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "original mark-only contract")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            Analysis = new ProgramAnalysis(Model, helpers);
            Function.Blocks.AddRange([Entry, Work]); Entry.Succs.Add(Work); Work.Preds.Add(Entry);
            Node receiver = Param(0), input = Param(1), failProduce = Param(2), failObserve = Param(3); Param(4);
            Node produce = Add(Entry, Op.Call, VT.None, 0x1004, input, failProduce, Constant(0));
            produce.Aux = new CallInfo { Target = Produce.Address, Slots =
                [new(ArgSlotKind.IntReg,0),new(ArgSlotKind.IntReg,1),new(ArgSlotKind.IntReg,2)] };
            Produced = Add(Entry, Op.Proj, VT.I64, 0x1004, produce); Produced.Imm = CallResult.IntReturn;
            Add(Entry, Op.Jump, VT.None, 0x101C);
            Node owner = Add(Work, Op.Load, VT.I64, 0x1020, At(Produced, 16, 0x1020));
            Node bit = Add(Work, Op.Load, VT.I8, 0x1024, At(owner, 16, 0x1024));
            Node wide = Add(Work, Op.ZExt, VT.I32, 0x1024, bit);
            Node zero = Function.NewNode(Op.Const, VT.I32, null);
            Node test = Add(Work, inverse ? Op.CmpEq : Op.CmpNe, VT.I1, 0x1028, wide, zero);
            Node yes = Function.NewNode(Op.SlotValue, VT.I64, null); yes.Imm = 0x9000;
            Node no = Function.NewNode(Op.SlotValue, VT.I64, null); no.Imm = 0x9008;
            Select = Add(Work, Op.Select, VT.I64, 0x1028, test, yes, no);
            Store = Add(Work, Op.Store, VT.None, 0x102C, At(receiver, valueOwner ? 32 : 16, 0x102C), Select);
            Mark = Add(Work, Op.Call, VT.None, 0x1030, At(receiver, valueOwner ? 32 : 16, 0x1030));
            Mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg,0)] };
            Node copied = Add(Work, Op.Load, VT.I64, 0x1034, At(receiver, valueOwner ? 32 : 16, 0x1034));
            Node observe = Add(Work, Op.Call, VT.None, 0x1038, Produced, copied, failObserve, Constant(0));
            observe.Aux = new CallInfo { Target = Observe.Address, Slots =
                [new(ArgSlotKind.IntReg,0),new(ArgSlotKind.IntReg,1),new(ArgSlotKind.IntReg,2),new(ArgSlotKind.IntReg,3)] };
            Node result = Add(Work, Op.Proj, VT.I64, 0x1038, observe); result.Imm = CallResult.IntReturn;
            Add(Work, Op.Return, VT.None, 0x103C, result);
        }
        internal Node Constant(long value) { Node n = Function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
        private Node Param(int register) { Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n; }
        internal Node Add(Block block, Op op, VT type, ulong pc, params Node[] inputs)
        { Node n = Function.NewNode(op, type, block, inputs); n.Addr = pc; block.Nodes.Add(n); return n; }
        private Node At(Node root, int offset, ulong pc) => Add(Work, Op.Add, VT.I64, pc, root, Constant(offset));
        internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod {
            Method = Caller, Abi = Analysis.Abi.For(Caller, [], []), Function = Function,
            Normalization = new NormalizeResult() }).Build();
    }
}
