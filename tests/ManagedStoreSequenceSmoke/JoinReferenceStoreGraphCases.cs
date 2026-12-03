using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// The original diamond is built by HirBuilder; the CLR companion emits that whole body.
internal static class JoinReferenceStoreGraphCases
{
    internal static (int Graphs, int Runtime) Run(Action<bool, string> check)
    {
        int graphs = 0, runtime = 0;
        foreach (var (proved, mutation, label, elided) in new (bool, string, string, bool)[]
        {
            (true, "", "original complete diamond", true),
            (false, "", "unproved helper retains marker", false),
            (true, "missing-store", "one branch does not store", false),
            (true, "effect", "extra native effect after branch store", false),
            (true, "different-target", "branches write different field offsets", false),
            (true, "used-return", "physical return remains used", false),
        })
        {
            var fixture = new Fixture(proved);
            if (mutation == "missing-store") fixture.Reference.Nodes.Remove(fixture.ReferenceStore);
            if (mutation == "effect")
            {
                Node effect = fixture.Add(fixture.Reference, Op.Call, VT.None, 0x1052);
                effect.Aux = new CallInfo { Target = 0x7777 };
                fixture.Reference.Nodes.Remove(effect); fixture.Reference.Nodes.Insert(fixture.Reference.Nodes.Count - 1, effect);
            }
            if (mutation == "different-target") fixture.ReferenceStore.In[0].In[1].Imm += 8;
            if (mutation == "used-return")
            {
                Node result = fixture.Add(fixture.Join, Op.Proj, VT.I64, fixture.Mark.Addr, fixture.Mark);
                result.Imm = CallResult.IntReturn;
                fixture.Join.Nodes.Remove(result);
                fixture.Join.Nodes.Insert(fixture.Join.Nodes.IndexOf(fixture.Mark) + 1, result);
                fixture.Join.Nodes[^1].In = [result];
            }
            HMethod body = fixture.Build(); string text = HirPrinter.Canonical(body);
            Console.WriteLine("JOIN_GRAPH " + label + "\n" + text);
            bool marked = text.Contains("WriteBarrier", StringComparison.Ordinal);
            check(marked != elided, label + " marker policy");
            check(fixture.ReferenceStore.In[1] == fixture.Source && fixture.NullStore.In[1].IsConstValue(0),
                label + " original native branch sources retained");
            if (elided)
            {
                check(body.Problems.Count == 0, label + " complete HIR has no problems");
                HAssign[] writes = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Where(a => a.Target is HField field && ReferenceEquals(field.Field, fixture.Target)).ToArray();
                check(writes.Length == 2 && writes.Any(a => a.Value is HConst { Value: null }) &&
                    writes.All(a => a.Address == fixture.NullStore.Addr || a.Address == fixture.ReferenceStore.Addr),
                    label + " original two field assignments and PCs remain");
                check(text.Contains("Produce", StringComparison.Ordinal) && text.Contains("Observe", StringComparison.Ordinal),
                    label + " both observable calls remain");
                runtime += JoinBarrierRuntimeCases.Run(fixture, body, check);
            }
            graphs++;
        }
        return (graphs, runtime);
    }

    internal sealed class Fixture
    {
        internal readonly Il2CppModel Model;
        internal readonly TypeDef Owner;
        internal readonly FieldDef Target;
        internal readonly MethodDef Caller, Produce, Observe;
        internal readonly Function Function = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        internal readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1020 };
        internal readonly Block Null = new() { Id = 1, Start = 0x1030, End = 0x1040 };
        internal readonly Block Join = new() { Id = 2, Start = 0x1070, End = 0x1090 };
        internal readonly Block Reference = new() { Id = 3, Start = 0x1050, End = 0x1060 };
        internal readonly Node Receiver, Input, Source, NullStore, ReferenceStore, Mark;
        internal readonly ProgramAnalysis Program;
        internal Fixture(bool proved = true, NativeImage? image = null, bool stringTarget = false)
        {
            var data = new ClosedAggregateCopyMetadata(false, image); Model = data.Model;
            var sigs = Model.Sigs; TypeSig obj = sigs.Primitive(Il2CppTypeEnum.Object);
            TypeSig boolean = sigs.Primitive(Il2CppTypeEnum.Boolean);
            TypeSig valueType = obj;
            if (stringTarget)
            {
                TypeDef coreObject = Model.Types.Single(t => t.ReflectionName == "System.Object");
                var text = new TypeDef { Index = Model.Types.Length, Name = "String", Namespace = "System",
                    Assembly = coreObject.Assembly, Flags = 0x101, Sizes = new RawTypeSizes(24, -1, 0, 0),
                    BaseType = coreObject.Sig };
                text.Sig = sigs.Primitive(Il2CppTypeEnum.String, text); valueType = text.Sig;
                Model.Types = [.. Model.Types, text];
                var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName",
                    System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)!.GetValue(Model)!;
                names.Add(text.ReflectionName, text);
            }
            Owner = new TypeDef { Index = Model.Types.Length, Name = "JoinOwner", Namespace = "JoinBarrierFixture",
                Assembly = data.State.Assembly, Flags = 1, Sizes = new RawTypeSizes(24, -1, 0, 0),
                BaseType = Model.Types.Single(t => t.Namespace == "System" && t.Name == "Object").Sig };
            Owner.Sig = sigs.TypeDef(Owner);
            Target = new FieldDef { Index = Model.Fields.Length, Name = "Value", DeclaringType = Owner,
                Type = valueType, Offset = 16, Attrs = 6 };
            Owner.Fields = [Target];
            ParamDef[] Parameters(params TypeSig[] types) => types.Select((t, i) =>
                new ParamDef { Index = i, Position = i, Name = "arg" + i, Type = t }).ToArray();
            Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Owner, Address = 0x1000,
                Flags = 6, ReturnType = obj, Parameters = Parameters(obj, boolean, boolean) };
            Produce = new MethodDef { Index = 1, Name = "Produce", DeclaringType = Owner, Address = 0x2000,
                Flags = MethodDef.Static | 6, ReturnType = obj, Parameters = Parameters(obj, boolean) };
            Observe = new MethodDef { Index = 2, Name = "Observe", DeclaringType = Owner, Address = 0x3000,
                Flags = MethodDef.Static | 6, ReturnType = obj, Parameters = Parameters(obj, boolean) };
            Owner.Methods = [Caller, Produce, Observe];
            Model.Types = [.. Model.Types, Owner]; Model.Fields = [.. Model.Fields, Target];
            Model.Methods = Owner.Methods;
            Model.MethodsByAddress.Add(Produce.Address, [Produce]);
            Model.MethodsByAddress.Add(Observe.Address, [Observe]);
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            Program = new(Model, helpers);
            Function.Blocks.AddRange([Entry, Null, Join, Reference]);
            Entry.Succs.AddRange([Null, Reference]); Null.Preds.Add(Entry); Reference.Preds.Add(Entry);
            Null.Succs.Add(Join); Reference.Succs.Add(Join); Join.Preds.AddRange([Null, Reference]);
            Receiver = Parameter(0); Input = Parameter(1);
            Node failProduce = Parameter(2), failObserve = Parameter(3); Parameter(4);
            Node call = Add(Entry, Op.Call, VT.None, 0x1010, Input, failProduce, Constant(0));
            call.Aux = new CallInfo { Target = Produce.Address,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            Source = Add(Entry, Op.Proj, VT.I64, 0x1010, call); Source.Imm = CallResult.IntReturn;
            Node condition = Add(Entry, Op.CmpEq, VT.I1, 0x1018, Source, Constant(0));
            Add(Entry, Op.Branch, VT.None, 0x1018, condition);
            NullStore = Add(Null, Op.Store, VT.None, 0x1030, At(Null, 0x1030), Constant(0));
            Add(Null, Op.Jump, VT.None, 0x1034);
            ReferenceStore = Add(Reference, Op.Store, VT.None, 0x1050, At(Reference, 0x1050), Source);
            Add(Reference, Op.Jump, VT.None, 0x1054);
            Mark = Add(Join, Op.Call, VT.None, 0x1070, At(Join, 0x1070));
            Mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node copied = Add(Join, Op.Load, VT.I64, 0x1074, At(Join, 0x1074));
            Node observe = Add(Join, Op.Call, VT.None, 0x1078, copied, failObserve, Constant(0));
            observe.Aux = new CallInfo { Target = Observe.Address,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            Node result = Add(Join, Op.Proj, VT.I64, 0x1078, observe); result.Imm = CallResult.IntReturn;
            Add(Join, Op.Return, VT.None, 0x1080, result);
        }
        internal Node Parameter(int register)
        {
            Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n;
        }
        internal Node Constant(long value)
        {
            Node n = Function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n;
        }
        internal Node Add(Block block, Op op, VT type, ulong pc, params Node[] inputs)
        {
            Node n = Function.NewNode(op, type, block, inputs); n.Addr = pc; block.Nodes.Add(n); return n;
        }
        private Node At(Block block, ulong pc) => Add(block, Op.Add, VT.I64, pc, Receiver, Constant(Target.Offset));
        internal HMethod Build() => new HirBuilder(Program, new LiftedMethod
        {
            Method = Caller, Abi = Program.Abi.For(Caller, [], []), Function = Function,
            Normalization = new NormalizeResult(),
        }).Build();
    }
}
