using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal static class JoinByRefStoreGraphCases
{
    internal sealed class Fixture
    {
        internal readonly JoinReferenceStoreGraphCases.Fixture Base;
        internal Il2CppModel Model => Base.Model;
        internal TypeDef Owner => Base.Owner;
        internal FieldDef Target => Base.Target; // Runtime model mapping; the recovered store uses the byref parameter.
        internal MethodDef Caller => Base.Caller;
        internal MethodDef Produce => Base.Produce;
        internal MethodDef Observe => Base.Observe;
        internal Function Function => Base.Function;
        internal Block Entry => Base.Entry;
        internal Block Null => Base.Null;
        internal Block Reference => Base.Reference;
        internal Block Join => Base.Join;
        internal Node Input => Base.Input;
        internal Node Source => Base.Source;
        internal Node NullStore => Base.NullStore;
        internal Node ReferenceStore => Base.ReferenceStore;
        internal Node Mark => Base.Mark;
        internal ProgramAnalysis Program => Base.Program;
        internal readonly Node Destination;
        internal readonly TypeSig Element, PointerType;
        internal Fixture(bool proved = true, NativeImage? image = null, bool fallthrough = false)
        {
            Base = new(proved, image);
            Element = Model.Sigs.Primitive(Il2CppTypeEnum.Object); PointerType = Model.Sigs.ByRef(Element);
            Caller.Parameters = [.. Caller.Parameters,
                new ParamDef { Index = 3, Position = 3, Name = "output", Type = PointerType }];
            Destination = Base.Parameter(4); Base.Parameter(5);
            Node loaded = Join.Nodes.Single(n => n.Op == Op.Load);
            foreach (Node address in new[] { NullStore.In[0], ReferenceStore.In[0], Mark.In[0], loaded.In[0] }.Distinct())
                address.In = [Destination, Base.Constant(0)];
            if (fallthrough)
            {
                Reference.Nodes[^1].Addr = ReferenceStore.Addr;
                Reference.End = ReferenceStore.Addr + 4; Join.Start = Reference.End;
            }
        }
        internal Node Constant(long value) => Base.Constant(value);
        internal HMethod Build() => Base.Build();
    }

    internal static (int Graphs, int Runtime) Run(Action<bool, string> check)
    {
        int graphs = 0, runtime = 0;
        foreach (var (proved, mutation, elided) in new (bool, string, bool)[]
        {
            (true, "", true), (false, "", false), (true, "missing-store", false),
            (true, "effect", false), (true, "offset", false), (true, "other-parameter", false),
            (true, "fallthrough-offset", true), (true, "fallthrough-pre-index", true),
            (true, "fallthrough-gap", false), (true, "fallthrough-branch", false),
        })
        {
            bool fallthrough = mutation.StartsWith("fallthrough-", StringComparison.Ordinal);
            ClosedAggregateCopyImage? image = null;
            if (fallthrough)
            {
                byte[] bytes = new byte[0x100];
                uint word = mutation == "fallthrough-pre-index" ? 0xF8000C80u : 0xF9000080u; // str x0,[x4,#0](!)
                if (mutation == "fallthrough-branch") word = 0x14000001u;
                BitConverter.GetBytes(word).CopyTo(bytes, 0x50);
                image = new ClosedAggregateCopyImage(bytes, 0x1000);
            }
            var fixture = new Fixture(proved, image, fallthrough);
            if (mutation == "fallthrough-gap") fixture.Join.Start += 4;
            if (mutation == "missing-store") fixture.Reference.Nodes.Remove(fixture.ReferenceStore);
            if (mutation == "effect")
            {
                var effect = new Node { Op = Op.Call, Type = VT.None, Block = fixture.Reference,
                    Addr = 0x1052, Aux = new CallInfo { Target = 0x7777 } };
                fixture.Reference.Nodes.Insert(fixture.Reference.Nodes.Count - 1, effect);
            }
            if (mutation == "offset") fixture.ReferenceStore.In[0].In[1].Imm = 8;
            if (mutation == "other-parameter") fixture.ReferenceStore.In[0].In[0] = fixture.Input;
            HMethod body = fixture.Build(); string text = HirPrinter.Canonical(body);
            Console.WriteLine("JOIN_BYREF_GRAPH " + mutation + "\n" + text);
            check(text.Contains("WriteBarrier", StringComparison.Ordinal) != elided,
                "out-reference graph marker policy " + mutation);
            if (elided)
            {
                check(body.Problems.Count == 0, "complete byref graph has no problems");
                HAssign[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Where(a => a.Target is HDeref { Pointer: HArg { Index: 3 } }).ToArray();
                check(stores.Length == 2 && stores.Any(a => a.Value is HConst { Value: null }) &&
                    stores.All(a => a.Address == fixture.NullStore.Addr || a.Address == fixture.ReferenceStore.Addr),
                    "two original complete byref stores and PCs retained");
                runtime += JoinByRefBarrierRuntimeCases.Run(fixture, body, check);
            }
            graphs++;
        }
        return (graphs, runtime);
    }
}
