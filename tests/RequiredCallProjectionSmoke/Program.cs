using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Original binary and metadata required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "projection-fixture"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var int32 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var @void = model.Sigs.Primitive(Il2CppTypeEnum.Void);
var owner = new TypeDef { Name = "ProjectionFixture", Index = -1, Assembly = new AssemblyModel { Name = "ProjectionFixture" } };
owner.Sig = model.Sigs.TypeDef(owner);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
object Invoke(HirBuilder b, string name, params object[] values) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, values)!;
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }

foreach (bool bind in new[] { false, true })
{
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; fn.Blocks = [block];
    var call = fn.NewNode(Op.Call, VT.None, block); call.Aux = new CallInfo(); block.Nodes.Add(call);
    var result = fn.NewNode(Op.Proj, VT.I64, block, call); result.Imm = CallResult.IntReturn; block.Nodes.Add(result);
    var narrow = fn.NewNode(Op.Trunc, VT.I32, block, result); block.Nodes.Add(narrow);
    var widen = fn.NewNode(Op.SExt, VT.I64, block, narrow); block.Nodes.Add(widen);
    var stride = fn.NewNode(Op.Const, VT.I64, null); stride.Imm = 124;
    var scaled = fn.NewNode(Op.Mul, VT.I64, block, widen, stride); block.Nodes.Add(scaled);
    var read = fn.NewNode(Op.Load, VT.I32, block, scaled); block.Nodes.Add(read);
    var phi = fn.NewNode(Op.Phi, VT.I64, block, scaled); block.Phis.Add(phi);
    var otherCall = fn.NewNode(Op.Call, VT.None, block); otherCall.Aux = new CallInfo(); block.Nodes.Add(otherCall);
    var otherResult = fn.NewNode(Op.Proj, VT.I64, block, otherCall); block.Nodes.Add(otherResult);
    var method = new MethodDef { Name = "Caller", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = @void };
    var b = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    var meanings = (IDictionary)typeof(HirBuilder).GetField("_sem", access)!.GetValue(b)!;
    var positions = (Dictionary<Node, int>)typeof(HirBuilder).GetField("_position", access)!.GetValue(b)!;
    for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
    var hblock = new HBlock { Id = 0 };
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(b, hblock);
    Invoke(b, "Peek", scaled);
    Check(meanings[narrow]!.GetType().Name == "SJunk", "The fixture must reproduce the original speculative unknown conversion");
    object MakeValue(HExpr expr) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, expr)!;
    object protectedMeaning = MakeValue(new HConst(17, int32));
    meanings[read] = protectedMeaning; meanings[phi] = protectedMeaning;
    Invoke(b, "Peek", otherResult);
    if (bind)
    {
        var getter = new MethodDef { Name = "OriginalGetter", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = int32 };
        Invoke(b, "FinishCall", call, new HCall { Method = getter, Arguments = [], Type = int32 }, ReturnKind.Integer, int32, false);
        Check(!meanings.Contains(narrow) && !meanings.Contains(widen) && !meanings.Contains(scaled), "Only provisional pure computations must be invalidated");
        object recalculated = Invoke(b, "Eval", scaled);
        HExpr expression = (HExpr)recalculated.GetType().GetField("Expr")!.GetValue(recalculated)!;
        bool HasUnknown(HExpr value) => value switch
        {
            HOpaque => true,
            HConv conversion => HasUnknown(conversion.Operand),
            HBinary binary => HasUnknown(binary.Left) || HasUnknown(binary.Right),
            _ => false,
        };
        Check(!HasUnknown(expression), "The original getter result must feed the original signed conversion and 124-byte stride");
        Check(hblock.Statements.Single() is HAssign { Value: HCall { Method: var original } } && ReferenceEquals(original, getter), "Keep exactly one original effectful getter at its call site");
        Check(((IDictionary)typeof(HirBuilder).GetField("_heldProblems", access)!.GetValue(b)!).Count == 0, "Discarded speculative diagnostics must be recomputed from the now-bound original input");
    }
    else
    {
        Invoke(b, "ForgetUnboundCallConsumers", otherResult);
        Check(meanings[narrow]!.GetType().Name == "SJunk", "An unrelated call cannot resolve or clear the still-unbound getter");
    }
    Check(ReferenceEquals(meanings[read], protectedMeaning) && ReferenceEquals(meanings[phi], protectedMeaning), "Memory snapshots and phi meanings must retain their scheduling and bindings");
    Check(meanings[otherResult]!.GetType().Name == "SJunk", "A genuinely unbound call remains unknown");
}
Console.WriteLine("CALL_PROJECTION_PASS original-effectful-getter signed-stride unbound unrelated memory phi");
