using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Matches the frozen 004EF normalized load/add/store/mark shape, including its
// reference field at +40. This is builder entry coverage, not original caller acceptance.
internal static class ArrayReceiverEntryCases
{
    internal static void Run()
    {
        int accepted = 0, retained = 0;
        foreach (bool locals in new[] { false, true })
        foreach (bool proved in new[] { false, true })
        {
            var fixture = new Fixture(locals, proved);
            HMethod body = fixture.Builder.Build();
            bool residue = body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal));
            if (residue == proved)
                throw new InvalidOperationException($"array receiver builder entry locals={locals} proved={proved}; " +
                    fixture.Diagnostic() + "\n" + HirPrinter.Canonical(body));
            if (!body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                a.Target is HField { Object: HElement } && a.Value is HArg { Index: -1 }))
                throw new InvalidOperationException("the original typed receiver field store must remain");
            if (proved) accepted++; else retained++;
        }
        Console.WriteLine($"ARRAY_RECEIVER_ENTRY_SMOKE_PASS accepted={accepted} unproved_retained={retained}");
    }

    private sealed class Fixture
    {
        internal readonly HirBuilder Builder;
        private readonly Node _load, _store;
        internal Fixture(bool locals, bool proved)
        {
            var seed = new ClosedAggregateCopyMetadata(true);
            Il2CppModel model = seed.Model;
            var sigs = model.Sigs;
            TypeSig obj = sigs.Primitive(Il2CppTypeEnum.Object), integer = sigs.Primitive(Il2CppTypeEnum.I4);
            var parent = model.Types.Single(t => t.Namespace == "System" && t.Name == "Object");
            var layer = new TypeDef { Index = 9970, Name = "Layer", Flags = 1, Assembly = seed.State.Assembly,
                BaseType = parent.Sig, Sizes = new RawTypeSizes(32, -1, 0, 0) };
            layer.Sig = sigs.TypeDef(layer);
            var wrapper = new TypeDef { Index = 9971, Name = "Wrapper", Flags = 1, Assembly = seed.State.Assembly,
                BaseType = parent.Sig, Sizes = new RawTypeSizes(56, -1, 0, 0) };
            wrapper.Sig = sigs.TypeDef(wrapper);
            wrapper.Fields = [new FieldDef { DeclaringType = wrapper, Name = "Proxy", Type = obj, Offset = 32, Attrs = 6 },
                new FieldDef { DeclaringType = wrapper, Name = "Layer", Type = layer.Sig, Offset = 40, Attrs = 6 }];
            TypeSig array = sigs.SzArray(wrapper.Sig);
            var caller = new MethodDef { DeclaringType = layer, Name = "Set", Flags = 6,
                ReturnType = sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [
                    new ParamDef { Position = 0, Name = "array", Type = array },
                    new ParamDef { Position = 1, Name = "index", Type = integer }] };
            layer.Methods = [caller]; model.Methods = [caller];
            model.Types = [.. model.Types, layer, wrapper]; model.Fields = [.. model.Fields, .. wrapper.Fields];
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only helper")
                { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new Rewind.Analysis.Arm64.A64CallClobbers(0x1F00, 0, false) });
            var program = new ProgramAnalysis(model, helpers);
            var function = new Function { Regs = RegisterModel.Arm64, Address = 0x2255B34 };
            var entry = new Block { Id = 0, Start = 0x2255B34 };
            function.Blocks.Add(entry);
            Node Parameter(int register) { var node = new Node { Op = Op.Param, Type = VT.I64, Imm = register };
                function.Params.Add(register, node); return node; }
            Node self = Parameter(0), arrayNode = Parameter(1), indexBits = Parameter(2);
            var indexNode = new Node { Op = Op.Trunc, Type = VT.I32, Block = entry, In = [indexBits] };
            entry.Nodes.Add(indexNode);
            Block block = entry;
            if (locals)
            {
                block = new Block { Id = 1, Start = 0x2255B40 };
                function.Blocks.Add(block); entry.Succs.Add(block); block.Preds.Add(entry);
                entry.Nodes.Add(new Node { Op = Op.Jump, Type = VT.None, Block = entry, Addr = 0x2255B38 });
                var arrayPhi = new Node { Op = Op.Phi, Type = VT.I64, Block = block, In = [arrayNode] };
                var indexPhi = new Node { Op = Op.Phi, Type = VT.I32, Block = block, In = [indexNode] };
                block.Phis.Add(arrayPhi); block.Phis.Add(indexPhi); arrayNode = arrayPhi; indexNode = indexPhi;
            }
            Node Add(Op op, VT type, ulong pc, params Node[] input)
            { var n = new Node { Op = op, Type = type, Block = block, Addr = pc, In = input }; block.Nodes.Add(n); return n; }
            Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
            Node extended = Add(Op.SExt, VT.I64, 0x2255B40, indexNode);
            Node scaled = Add(Op.Shl, VT.I64, 0x2255B40, extended, Constant(3));
            Node at = Add(Op.Add, VT.I64, 0x2255B40, arrayNode, scaled);
            Node slot = Add(Op.Add, VT.I64, 0x2255B44, at, Constant(32));
            _load = Add(Op.Load, VT.I64, 0x2255B44, slot);
            Node field = Add(Op.Add, VT.I64, 0x2255B4C, _load, Constant(40));
            _store = Add(Op.Store, VT.None, 0x2255B4C, field, self);
            Node call = Add(Op.Call, VT.None, 0x2255B54, field);
            call.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Add(Op.Return, VT.None, 0x2255B58);
            Builder = new HirBuilder(program, new LiftedMethod { Method = caller,
                Abi = program.Abi.For(caller, [], []), Function = function, Normalization = new NormalizeResult() });
        }

        internal string Diagnostic()
        {
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
            var sem = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", flags)!.GetValue(Builder)!;
            object? witness = typeof(HirBuilder).GetField("_managedStoreBarrier", flags)!.GetValue(Builder);
            string Describe(Sem? value) => value is SVal v ? v.Expr.GetType().Name + ":" + v.Type?.DisplayName : value?.GetType().Name ?? "missing";
            return $"witness={witness?.GetType().Name ?? "missing"} root={Describe(sem.GetValueOrDefault(_load))} " +
                $"source={Describe(sem.GetValueOrDefault(_store.In[1]))}";
        }
    }
}
