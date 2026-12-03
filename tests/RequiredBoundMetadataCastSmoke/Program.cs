using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

// Same-class, nested-merge, different-class, one-unknown and call-result cases
// adapted from MetadataPhiJoinSmoke at 397c6624. The production resolver here is
// the pre-existing local MetadataInput/MergedMetadata; no upstream duplicate.
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Expected original native library and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "original-metadata-cast-schema"),
    File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var method = model.Methods.Single(m => m.Index == 30230);
int checks = 0;
void Check(bool value, string reason) { if (!value) throw new InvalidDataException(reason); checks++; }
Check(method.Token == 0x0600160a && method.DeclaringType.FullName == "PhysicsReplicaBench.ReplicaSolverBuffers" &&
    method.Name == "Rent" && method.GenericParameters.Length == 1 && method.IsStatic, "Exact original Rent<T> identity");
TypeSig[] methodArguments = [model.Sigs.GenericParam(method.GenericParameters[0])];
var abi = analysis.Abi.For(method, [], methodArguments);
var own = abi.Params.Single(p => p.Role == ParamRole.MethodInfo);
var returned = abi.ReturnType as GenericInstSig;
Console.WriteLine("BOUND_METADATA_CAST_ABI " + System.Text.Json.JsonSerializer.Serialize(new
{
    abi.Known, Return = abi.Return.ToString(), abi.ReturnSize, ReturnTypeKey = abi.ReturnType.Key,
    DefinitionIndex = abi.ReturnType.Definition?.Index, DefinitionFullName = abi.ReturnType.Definition?.FullName,
    DefinitionReflectionName = abi.ReturnType.Definition?.ReflectionName,
    TypeArguments = returned?.Arguments.Select(a => a.Key).ToArray(), MethodInfoPosition = own.Position,
    MethodInfoPass = own.Pass.ToString(), MethodInfoSize = own.Size,
}));
Check(abi.Known, "Original generic ABI is known");
Check(abi.Return == ReturnKind.StructInRegisterPair && abi.ReturnSize == 16,
    "Original 30230 returns the exact 16-byte struct in a register pair");
Check(returned != null && returned.Definition.Index == 5918 && ReferenceEquals(returned.Definition, model.Types[5918]) &&
    returned.Definition.ReflectionName == "Unity.Collections.NativeArray`1" && returned.Key == "G5918<V904>" &&
    returned.Arguments.Length == 1 && returned.Arguments[0].Key == methodArguments[0].Key,
    "Exact original NativeArray type definition 5918 and method parameter T904");
Check(own.Position == 2 && own.Pass == PassKind.Integer && own.Size == 8,
    "Original MethodInfo argument remains the eight-byte x2 ABI input");
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
var bind = typeof(HirBuilder).GetMethod("BindParametersAndCasts", hidden)!;
var semField = typeof(HirBuilder).GetField("_sem", hidden)!;
var castsField = typeof(HirBuilder).GetField("_castTypes", hidden)!;
var klassType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SKlass", true)!;

// This focused stage is invoked outside RecoverAt. Reproduce only its exact
// symbolic-own-parameter scope (MethodPipeline.cs), not a synthetic layout or
// a full recovery. Without that scope RgctxValue must reject open V904.
var ownParametersField = typeof(HirBuilder).GetField("OwnParameters", BindingFlags.Static | BindingFlags.NonPublic)!;
HashSet<GenericParam> ownParameters = methodArguments.OfType<GenericParamSig>().Select(p => p.Parameter).ToHashSet();
Check(ownParameters.Count == 1 && ownParameters.Single().Index == 904 &&
    ReferenceEquals(ownParameters.Single().OwnerMethod, method), "Exact original method owns symbolic T904");
var originalRgctx = model.RgctxOf(method.DeclaringType.Assembly.ImageName, method.Token);
Check(originalRgctx.Count > 1 && originalRgctx[1].Kind == RgctxKind.Class && originalRgctx[1].Type != null,
    "Original method RGCTX slot one is an actual class descriptor");
TypeSig inflatedClass = model.Sigs.Substitute(originalRgctx[1].Type!, [], methodArguments);
Console.WriteLine("BOUND_METADATA_CAST_CONTEXT " + System.Text.Json.JsonSerializer.Serialize(new
{
    MethodInfoField = 0x38, SlotIndex = 1, SlotOffset = 8, SlotKind = originalRgctx[1].Kind.ToString(),
    OpenTypeKey = originalRgctx[1].Type!.Key, InflatedTypeKey = inflatedClass.Key,
    OwnParameterIndices = ownParameters.Select(p => p.Index).OrderBy(i => i).ToArray(),
}));
Check(inflatedClass.Key == abi.ReturnType.Key, "Original RGCTX slot names the exact returned NativeArray<T904>");
object? priorOwnParameters = ownParametersField.GetValue(null);
try
{
    foreach (string mode in new[] { "missing-own-scope", "direct-rgctx", "dead-phi", "nested-dead-phi", "same-class-metadata", "different-class",
        "unknown-arm", "call-result-arm", "unbound-method-info", "wrong-rgctx-field", "unknown-rgctx-slot", "unreachable-check" })
    {
        ownParametersField.SetValue(null, mode == "missing-own-scope" ? null : ownParameters);
        var entry = new Block { Id = 0 }; var left = new Block { Id = 1 }; var right = new Block { Id = 2 };
        var join = new Block { Id = 3 }; var absent = new Block { Id = 4 };
        void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
        Edge(entry, left); Edge(entry, right); Edge(left, join); Edge(right, join);
        var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, left, right, join, absent] };
        Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        Node N(Block block, Op op, VT type, params Node[] input)
        {
            var node = new Node { Op = op, Type = type, In = input, Block = block, Dead = true };
            (op == Op.Phi ? block.Phis : block.Nodes).Add(node); return node;
        }
        var info = new Node { Op = Op.Param, Type = VT.I64, Imm = 2 };
        if (mode != "unbound-method-info") fn.Params[2] = info;
        var context = N(entry, Op.Load, VT.I64, N(entry, Op.Add, VT.I64, info, C(mode == "wrong-rgctx-field" ? 0x30 : 0x38)));
        var klass = N(entry, Op.Load, VT.I64, N(entry, Op.Add, VT.I64, context, C(mode == "unknown-rgctx-slot" ? 0x8000 : 8)));
        var second = new Node { Op = Op.Param, Type = VT.I64 };
        Node selected = klass;
        if (mode is not ("direct-rgctx" or "missing-own-scope"))
        {
            Node arm = mode is "same-class-metadata" or "different-class" ? second :
                mode == "unknown-arm" ? new Node { Op = Op.Undef, Type = VT.I64 } :
                mode == "call-result-arm" ? new Node { Op = Op.Proj, Type = VT.I64 } : klass;
            selected = N(join, Op.Phi, VT.I64, klass, arm);
            if (mode == "nested-dead-phi") selected = N(join, Op.Phi, VT.I64, selected, klass);
        }
        N(entry, Op.Branch, VT.None, new Node { Op = Op.Const, Type = VT.I1, Imm = 1 }).Dead = false;
        N(left, Op.Jump, VT.None).Dead = false; N(right, Op.Jump, VT.None).Dead = false;
        N(join, Op.Return, VT.None).Dead = false;
        var subject = new Node { Op = Op.Param, Type = VT.I64, Imm = 50 };
        var originalCheck = new Node { Op = Op.Const, Type = VT.I64, Imm = 77, Block = join };
        var normal = new NormalizeResult();
        normal.Casts.Add(new CastFact(mode == "unreachable-check" ? absent : join, subject, selected, originalCheck, [originalCheck]));
        var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, MethodArguments = methodArguments,
            Abi = abi, Function = fn, Normalization = normal });
        var sem = (IDictionary)semField.GetValue(builder)!;
        if (mode is "same-class-metadata" or "different-class")
            sem[second] = Activator.CreateInstance(klassType, [mode == "same-class-metadata" ? abi.ReturnType : method.DeclaringType.Sig]);
        var nodes = fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Append(info).ToArray();
        var before = nodes.Select(n => (n.Op, n.Type, n.Dead, Inputs: n.In.ToArray())).ToArray();
        bind.Invoke(builder, null);
        var casts = (IDictionary)castsField.GetValue(builder)!;
        bool accepted = casts.Contains(subject);
        bool expected = mode is "direct-rgctx" or "dead-phi" or "nested-dead-phi" or "same-class-metadata";
        Check(accepted == expected, mode + ": only exact bound original metadata may establish a cast");
        if (accepted)
        {
            var types = (IEnumerable<TypeSig>)casts[subject]!;
            Check(types.Single().Key == abi.ReturnType!.Key, mode + ": retained exact NativeArray<T> instantiation");
        }
        Check(nodes.Select((n, i) => n.Op == before[i].Op && n.Type == before[i].Type && n.Dead == before[i].Dead &&
            n.In.SequenceEqual(before[i].Inputs)).All(x => x), mode + ": original native graph remains unchanged");
        Check(ReferenceEquals(normal.Casts[0].From, originalCheck) && ReferenceEquals(normal.Casts[0].Over![0], originalCheck),
            mode + ": original cast timing evidence remains unchanged");
    }
}
finally
{
    ownParametersField.SetValue(null, priorOwnParameters);
}
Check(ReferenceEquals(ownParametersField.GetValue(null), priorOwnParameters), "Original thread parameter scope restored");
Console.WriteLine($"BOUND_METADATA_CAST_PASS {checks} original30230 ABI-before-cast dead-identical-phi unknown-different-unreachable-rejected Lift=0 Recover=0");
