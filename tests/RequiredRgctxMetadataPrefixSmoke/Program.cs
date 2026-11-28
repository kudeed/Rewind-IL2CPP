using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

void Check(bool value, string reason) { if (!value) throw new InvalidDataException(reason); }
var core = typeof(Normalizer).GetMethod("RgctxInitializationRegionCore", BindingFlags.Static | BindingFlags.NonPublic)!;
var previous = typeof(Normalizer).GetMethod("RgctxInitializationRegion", BindingFlags.Static | BindingFlags.NonPublic)!;
Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
Node N(Block block, Op op, VT type, params Node[] inputs)
{
    var n = new Node { Op = op, Type = type, In = inputs, Block = block };
    (op == Op.Phi ? block.Phis : block.Nodes).Add(n); return n;
}
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }

foreach (string mode in new[] { "actual28177-pattern", "no-prefix", "unknown-prefix-call", "nonconstant-slot", "noreturn-prefix", "wrong-method", "metadata-only", "metadata-result", "game-store", "different-live-output", "scope-mismatch" })
{
    var head = new Block { Id = 0 }; var prefix = new Block { Id = 1 }; var initialize = new Block { Id = 2 }; var join = new Block { Id = 3 };
    Edge(head, join); Edge(head, prefix); Edge(prefix, join); Edge(prefix, initialize); Edge(initialize, join);
    var method = N(head, Op.Param, VT.I64);
    var address = N(head, Op.Add, VT.I64, method, C(0x38));
    var value = N(head, Op.Load, VT.I64, address);
    var test = N(head, Op.CmpNe, VT.I1, value, C(0)); N(head, Op.Branch, VT.None, test);
    var metadata = new List<Node>();
    if (mode != "no-prefix")
    for (int i = 0; i < 7; i++)
    {
        var call = N(prefix, Op.Call, VT.None, C(0x5363600 + i * 8));
        call.Aux = new CallInfo { Target = 0x23419c0 }; metadata.Add(call);
    }
    if (mode == "nonconstant-slot") metadata[0].In[0] = method;
    if (mode == "noreturn-prefix") ((CallInfo)metadata[0].Aux!).NoReturn = true;
    if (mode == "metadata-result") N(prefix, Op.Proj, VT.I64, metadata[0]);
    if (mode == "game-store") N(prefix, Op.Store, VT.None, address, C(1));
    var reread = N(prefix, Op.Load, VT.I64, address);
    var retest = N(prefix, Op.CmpNe, VT.I1, reread, C(0)); N(prefix, Op.Branch, VT.None, retest);
    var init = N(initialize, Op.Call, VT.None, mode == "wrong-method" ? C(999) : method); init.Aux = new CallInfo { Target = 0x237a810 };
    if (mode == "metadata-only") initialize.Nodes.Remove(init);
    var finalRead = N(initialize, Op.Load, VT.I64, address); N(initialize, Op.Jump, VT.None);
    N(join, Op.Phi, VT.I64, value, reread, finalRead);
    if (mode == "different-live-output") N(join, Op.Phi, VT.I64, C(1), C(1), C(2));
    if (mode == "scope-mismatch") prefix.Scope = 1;
    Func<Node, Node> resolve = n => n;
    Func<Node, bool> actualInitializer = n => n == init;
    Func<Node, bool> knownMetadata = n => mode != "unknown-prefix-call" && metadata.Contains(n);
    Func<Node, Node?> firstArgument = n => n.In.FirstOrDefault();
    var allNodes = new[] { head, prefix, initialize, join }.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
    var before = allNodes.Select(n => n.In.ToArray()).ToArray();
    object?[] inputs = [head, 0x38, resolve, actualInitializer, firstArgument, null, false, knownMetadata];
    bool found = (bool)core.Invoke(null, inputs)!;
    bool expected = mode is "actual28177-pattern" or "no-prefix";
    Check(found == expected, "Metadata prefix proof mismatch: " + mode);
    Check(allNodes.Select((n, i) => n.In.SequenceEqual(before[i])).All(x => x), "Matcher changed original native inputs");
    if (found) Check(inputs[5] == test && inputs[6] is true, "Original condition or hot successor direction differs");
    if (mode == "actual28177-pattern")
        Check(!(bool)previous.Invoke(null, [head, 0x38, resolve, actualInitializer, firstArgument, null, false])!, "Old matcher must retain the real prefix-ordering failure");
    if (mode == "no-prefix")
        Check((bool)previous.Invoke(null, [head, 0x38, resolve, actualInitializer, firstArgument, null, false])!, "Existing initializer-only matcher must remain identical");
}
Console.WriteLine("GENERIC_CONTEXT_METADATA_PREFIX_PASS nested-same-method=2 negatives=9; model=0 Lift=0 Recover=0");
