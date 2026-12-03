using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ArrayAddressPhiHooks
{
    private static int checks;
    private static int nextType = 31000;
    private static void Check(bool ok, string message)
    {
        checks++;
        if (!ok) throw new InvalidOperationException(message);
    }

    internal static void Run(Il2CppModel model, ProgramAnalysis program)
    {
        checks = 0;
        foreach (bool vector in new[] { false, true })
        {
            var scenario = new Scenario(model, program, vector);
            var (builder, before) = scenario.Build();
            Check(builder.MergedObjects.Contains(scenario.AddressPhi), "deferred array header requests predecessor split");
            Check(before.Problems.Any(p => p.Contains("array address phi requires predecessor split", StringComparison.Ordinal)),
                "unresolved mixed address remains explicit until split succeeds");
            Check(ClassMerges.SplitAt(scenario.Function, builder.MergedObjects), "bounded existing splitter accepts read-only join");
            new Normalizer(program).Cleanup(scenario.Function);
            var (afterBuilder, after) = scenario.Build();
            Check(after.Problems.Count == 0 && afterBuilder.MergedObjects.Count == 0,
                "split complete addresses recover: " + string.Join("; ", after.Problems));
            var expressions = new List<HExpr>();
            foreach (HStmt s in after.Blocks.SelectMany(b => b.Statements))
                FinallyFolding.Visit(s, expressions.Add);
            Check(!expressions.OfType<HOpaque>().Any(), "no unknown native address left");
            Check(expressions.OfType<HElement>().Any(), "ordinary typed array reads remain");
            Check(!after.Locals.Any(v => v.Type is ByRefSig), "no artificial raw array object / interior byref phi");
            Check(!HirPrinter.Canonical(after).Contains("+ -3", StringComparison.Ordinal),
                "no element address before its native array header");
        }

        void Reject(string label, Action<Scenario> mutate)
        {
            var scenario = new Scenario(model, program, false);
            mutate(scenario);
            var (builder, body) = scenario.Build();
            Check(!builder.MergedObjects.Contains(scenario.AddressPhi), label);
        }
        Reject("extra unproved incoming value", s =>
        {
            s.AddressPhi.In = [s.Array, s.Shifted, s.Index];
            s.Join.Preds.Add(s.Entry);
        });
        Reject("cross-EH scope", s => s.Right.Scope = 0);
        Reject("header incomplete", s => s.Displacement.Imm = 16);
        Reject("field beyond element", s => s.Displacement.Imm = 40);
        Reject("wrong element stride", s => s.Stride.Imm = 8);
        Reject("no indexed incoming address", s => s.AddressPhi.In[1] = s.Array);
        Reject("effectful join", s =>
        {
            Node call = s.Function.NewNode(Op.Call, VT.None, s.Join);
            call.Aux = new CallInfo { Target = 0x9000 };
            s.Join.Nodes.Insert(0, call);
        });
        Reject("oversized join", s =>
        {
            for (int i = 0; i < 65; i++)
                s.Join.Nodes.Insert(0, s.Function.NewNode(Op.Const, VT.I64, s.Join));
        });
        Reject("nested address phi excluded", s =>
        {
            var nested = s.Function.NewNode(Op.Phi, VT.I64, s.Right, s.Array);
            s.Right.Phis.Add(nested);
            s.AddressPhi.In[1] = nested;
        });
        Console.WriteLine($"ARRAY_ADDRESS_PHI_V13_PASS checks={checks} positive_builders=2");
    }

    private sealed class Scenario
    {
        internal readonly Function Function;
        internal readonly Block Entry, Left, Right, Join;
        internal readonly Node Array, Index, Shifted, AddressPhi, Displacement, Stride;
        private readonly ProgramAnalysis program;
        private readonly MethodDef method;

        internal Scenario(Il2CppModel model, ProgramAnalysis analysis, bool vector)
        {
            program = analysis;
            var assembly = new AssemblyModel { Name = "ArrayAddressPhiFixture" };
            TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
            TypeSig f4 = model.Sigs.Primitive(Il2CppTypeEnum.R4);
            TypeSig element = i4;
            if (vector)
            {
                var value = new TypeDef { Index = ++nextType, Name = "ThreeFloat" + nextType,
                    IsValueType = true, Flags = 1 | TypeDef.SequentialLayout, Assembly = assembly,
                    Sizes = new RawTypeSizes(28, 12, 0, 0) };
                value.Sig = model.Sigs.TypeDef(value);
                value.Fields = Enumerable.Range(0, 3).Select(i => new FieldDef {
                    Name = "F" + i, DeclaringType = value, Type = f4, Attrs = 6, Offset = 16 + i * 4 }).ToArray();
                element = value.Sig;
            }
            var host = new TypeDef { Index = ++nextType, Name = "Host" + nextType, Assembly = assembly, Flags = 1 };
            host.Sig = model.Sigs.TypeDef(host);
            method = new MethodDef { DeclaringType = host, Name = "ReadSelected", Flags = MethodDef.Static | 6,
                ReturnType = vector ? f4 : i4,
                Parameters = [
                    new ParamDef { Position = 0, Type = new SzArraySig(element) },
                    new ParamDef { Position = 1, Type = i4 },
                    new ParamDef { Position = 2, Type = i4 },
                ] };
            Entry = new Block { Id = 0, Start = 0x1000, End = 0x1040 };
            Left = new Block { Id = 1, Start = 0x1040, End = 0x1080 };
            Right = new Block { Id = 2, Start = 0x1080, End = 0x10C0 };
            Join = new Block { Id = 3, Start = 0x10C0, End = 0x1100 };
            var exit = new Block { Id = 4, Start = 0x1100, End = 0x1140 };
            Function = new Function { Regs = RegisterModel.Arm64, Blocks = [Entry, Left, Right, Join, exit] };
            for (int i = 0; i < 3; i++)
            {
                Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = i; Function.Params[i] = n;
            }
            Array = Function.Params[0]; Index = Function.Params[1];
            Node At(Block block, Op op, VT width, params Node[] inputs)
            {
                Node n = Function.NewNode(op, width, block, inputs);
                n.Addr = block.Start + (ulong)block.Nodes.Count * 4; block.Nodes.Add(n); return n;
            }
            Node C(long value, VT width = VT.I64) { Node n = Function.NewNode(Op.Const, width, null); n.Imm = value; return n; }
            static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
            Node choose = At(Entry, Op.CmpEq, VT.I1, At(Entry, Op.Trunc, VT.I32, Function.Params[2]), C(0, VT.I32));
            At(Entry, Op.Branch, VT.None, choose); Edge(Entry, Left); Edge(Entry, Right);
            At(Left, Op.Jump, VT.None); Edge(Left, Join);
            Node index = At(Right, Op.SExt, VT.I64, At(Right, Op.Trunc, VT.I32, Index));
            Stride = C(vector ? 12 : 4);
            Shifted = At(Right, Op.Add, VT.I64, Array, At(Right, Op.Mul, VT.I64, index, Stride));
            At(Right, Op.Jump, VT.None); Edge(Right, Join);
            AddressPhi = Function.NewNode(Op.Phi, VT.I64, Join, Array, Shifted); Join.Phis.Add(AddressPhi);
            Displacement = C(vector ? 40 : 32);
            Node load = At(Join, Op.Load, VT.I32, At(Join, Op.Add, VT.I64, AddressPhi, Displacement));
            At(Join, Op.Jump, VT.None); Edge(Join, exit);
            Node result = Function.NewNode(Op.Phi, VT.I32, exit, load); exit.Phis.Add(result);
            At(exit, Op.Return, VT.None, vector ? At(exit, Op.BitsToF, VT.F32, result) : result);
        }

        internal (HirBuilder, HMethod) Build()
        {
            var builder = new HirBuilder(program, new LiftedMethod {
                Normalization = new NormalizeResult(), Method = method, Abi = program.Abi.For(method, [], []), Function = Function });
            return (builder, builder.Build());
        }
    }
}
