using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

if (args is ["--group", "captured-rethrow"])
{
    CapturedRethrowCases.Run();
    return;
}
if (args.Length != 0) throw new ArgumentException("Unknown caught-exception group");

void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
var run = typeof(Normalizer).Assembly.GetType("Rewind.Analysis.Recover.CaughtExceptionFacts", true)!
    .GetMethod("Run", BindingFlags.Static | BindingFlags.NonPublic)!;
Node C(long n) => new() { Op = Op.Const, Type = VT.I64, Imm = n };
Node Wrapper(int region) => new() { Op = Op.Idiom, Type = VT.I64, Imm = (long)IdiomKind.CaughtWrapper, Aux = region };
Node Load(Node from) => new() { Op = Op.Load, Type = VT.I64, In = [from] };
bool Prove(Node source, Op op = Op.CmpEq)
{
    var comparison = new Node { Op = op, Type = VT.I1, In = [source, C(0)] };
    var block = new Block { Nodes = [comparison] };
    var fn = new Function { Blocks = [block] };
    bool changed = (bool)run.Invoke(null, [fn])!;
    return changed && comparison.Op == Op.Const && comparison.Imm == (op == Op.CmpEq ? 0 : 1);
}
var caught = Load(Wrapper(0));
Check(Prove(caught), "Caught exception cannot take null-success continuation");
Check(Prove(caught, Op.CmpNe), "Caught exception preserves rethrow edge");
Check(!Prove(Wrapper(0)), "Wrapper is not itself the managed exception");
Check(!Prove(Load(C(123))), "Arbitrary load must not acquire non-null fact");
var phi = new Node { Op = Op.Phi, Type = VT.I64, In = [caught, Load(Wrapper(1))] };
Check(Prove(phi), "All caught-exception merge remains non-null");
phi.In[1] = C(0); Check(!Prove(phi), "Normal null path in finally must survive");
phi.In[1] = phi; Check(Prove(phi), "Identity backedge preserves established exception");
phi.In = [phi]; Check(!Prove(phi), "Unseeded cyclic phi is not proof");
Console.WriteLine("CAUGHT_EXCEPTION_PASS exact-wrapper nullable-merge identity-loop unknown-pointer");
