using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class SnapshotBoundaryCases
{
    internal static int Run()
    {
        int checks = 0;
        void Check(bool ok, string why) { checks++; if (!ok) throw new Exception(why); }
        foreach (VT width in new[] { VT.I32, VT.I64 })
        {
            var nullable = new Fixture(Il2CppTypeEnum.Boolean);
            var model = nullable.Model();
            var assembly = new AssemblyModel { Name = "SnapshotBoundaryFixture" };
            var carrier = new TypeDef { Index = 10, Name = "Carrier", Flags = 1, Assembly = assembly,
                Sizes = new RawTypeSizes(24, 8, 0, 0) };
            carrier.Sig = model.Sigs.TypeDef(carrier);
            var field = new FieldDef { Index = 10, Name = "Value", DeclaringType = carrier,
                Type = nullable.Type, Attrs = 6, Offset = 16 };
            carrier.Fields = [field];
            var caller = new MethodDef { Index = 10, Name = "ReadThenMutate", DeclaringType = carrier,
                Flags = MethodDef.Static | 6, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Boolean),
                Parameters = [new ParamDef { Position = 0, Type = carrier.Sig }] };
            // An ordinary managed call can modify Carrier.Value. The recovery
            // has no purity contract for it and cannot move a field read across it.
            var mutate = new MethodDef { Index = 11, Name = "Mutate", DeclaringType = carrier,
                Flags = MethodDef.Static | 6, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Position = 0, Type = carrier.Sig }], Address = 0x3000 };
            carrier.Methods = [caller, mutate]; assembly.Types = [carrier];
            model.Types = [nullable.Owner, carrier];
            model.Methods = [nullable.Getter, nullable.PayloadGetter, caller, mutate];
            model.Fields = [.. nullable.Owner.Fields, field];
            model.Assemblies = [nullable.Owner.Assembly, assembly];
            model.MethodsByAddress[mutate.Address] = [mutate];
            var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            var block = new Block { Id = 0, Start = 0x2000, End = 0x2100 };
            var function = new Function { Regs = RegisterModel.Arm64, Address = block.Start, End = block.End, Blocks = [block] };
            Node parameter = function.NewNode(Op.Param, VT.I64, null);
            parameter.Imm = 0; function.Params[0] = parameter;
            Node Constant(long value, VT type)
            { Node n = function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
            Node Add(Op operation, VT type, params Node[] inputs)
            {
                Node n = function.NewNode(operation, type, block, inputs);
                n.Addr = block.Start + 4 * (ulong)block.Nodes.Count; block.Nodes.Add(n); return n;
            }
            Node address = Add(Op.Add, VT.I64, parameter, Constant(field.Offset, VT.I64));
            Node load = Add(Op.Load, VT.I16, address);
            Node snapshot = Add(Op.ZExt, width, load);
            Node mutation = Add(Op.Call, VT.None, parameter);
            mutation.Aux = new CallInfo { Target = mutate.Address, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
            Node flag = Add(Op.And, width, snapshot, Constant(255, width));
            Node hasValue = Add(Op.CmpNe, VT.I1, flag, Constant(0, width));
            Node payload = Add(Op.CmpLtU, VT.I1, Constant(255, width), snapshot);
            Node both = Add(Op.And, VT.I1, hasValue, payload);
            Add(Op.Return, VT.None, both);
            var builder = new HirBuilder(program, new LiftedMethod { Method = caller,
                Abi = program.Abi.For(caller, [], []), Function = function, Normalization = new NormalizeResult() });
            // Full ordinary Build: binding, materialization decisions, statement
            // scheduling, both real numeric hooks and HIR cleanup all participate.
            HMethod body = builder.Build();
            const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
            var materialized = (HashSet<Node>)typeof(HirBuilder).GetField("_materialize", hidden)!.GetValue(builder)!;
            var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", hidden)!.GetValue(builder)!;
            Check(materialized.Contains(snapshot) && !materialized.Contains(load),
                "Fixture did not exercise the materialized conversion boundary.");
            Check(semantics[snapshot] is SVal { Expr: HLocal }, "Conversion did not create a saved value.");
            HVar saved = ((HLocal)((SVal)semantics[snapshot]).Expr).Variable;
            Check(ReferenceEquals(saved.Type, nullable.Type), "Saved conversion lost its complete nullable type.");
            Check(body.Problems.Count == 0 && body.Blocks.Count == 1,
                "Full snapshot recovery failed: " + string.Join("; ", body.Problems));
            List<HStmt> statements = body.Blocks[0].Statements;
            int savedAt = statements.FindIndex(s => s is HAssign { Target: HLocal target, Value: HField read } &&
                ReferenceEquals(target.Variable, saved) && ReferenceEquals(read.Field, field));
            int mutationAt = statements.FindIndex(s => s is HEval { Expression: HCall call } && ReferenceEquals(call.Method, mutate));
            int returnedAt = statements.FindIndex(s => s is HReturn);
            Check(savedAt >= 0 && savedAt < mutationAt && mutationAt < returnedAt,
                "Original read, observable mutation and later result were reordered.");
            var expressions = Expressions(body);
            Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, mutate)) == 1 &&
                expressions.OfType<HField>().Count(f => ReferenceEquals(f.Field, field)) == 1,
                "Original producer or effect was erased, duplicated or reread.");
            HCall[] reads = expressions.OfType<HCall>().Where(c =>
                ReferenceEquals(c.Method, nullable.Getter) || ReferenceEquals(c.Method, nullable.PayloadGetter)).ToArray();
            Check(reads.Length == 2 && reads.All(c => c.This is HLocal local && ReferenceEquals(local.Variable, saved)),
                "Flag/payload read did not use the same pre-mutation snapshot.");
            Check(!expressions.OfType<HOpaque>().Any(), "A marker replaced snapshot semantics.");
            Check(ReferenceEquals(mutation.In[0], parameter) && ReferenceEquals(snapshot.In[0], load),
                "The source graph or observable call operands were rewritten.");
        }
        return checks;
    }

    private static List<HExpr> Expressions(HMethod method)
    {
        Type visitor = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.FinallyFolding", true)!;
        MethodInfo visit = visitor.GetMethod("Visit", BindingFlags.Static | BindingFlags.NonPublic,
            null, [typeof(HStmt), typeof(Action<HExpr>)], null)!;
        var result = new List<HExpr>(); Action<HExpr> add = result.Add;
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements)) visit.Invoke(null, [statement, add]);
        return result;
    }
}
