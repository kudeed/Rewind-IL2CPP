using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

int checks = 0, builderCases = 0;
void Check(bool value, string detail) { checks++; if (!value) throw new Exception(detail); }
foreach (NativeCase sample in new[] { NativeCases.FireEffect, NativeCases.GameState })
{
    bool Prove(string mutation) => Arm64ReceiverProof.IsUnused(new CodeImage(sample, mutation), sample.Start, sample.End,
        arglessThrow: target => target == 0x1F2D9EC, allowVoidReturn: !sample.Boolean);
    Check(Prove(""), sample.Name + " exact original incoming-x0 proof");
    foreach (string mutation in new[] { "cold-read", "warm-read", "call-before-kill" })
        Check(!Prove(mutation), sample.Name + " rejects native mutation " + mutation);
    foreach (string mutation in new[] { "", "public", "cross-owner", "virtual", "static-caller", "wrong-bl",
                 "cold-read", "warm-read", "call-before-kill", "ambiguous-target", "narrow-slot", "non-leaf-slot", "parameter" })
    {
        var fixture = new Fixture(sample, mutation);
        HMethod body = fixture.Build(); builderCases++;
        HCall[] calls = body.Blocks.SelectMany(b => b.Statements).Select(s => s switch
        {
            HEval { Expression: HCall c } => c,
            HAssign { Value: HCall c } => c,
            _ => null
        }).OfType<HCall>().ToArray();
        bool restored = calls.Any(c => ReferenceEquals(c.Method, fixture.Target) &&
            ReferenceEquals(c.ReceiverIndependentTarget, fixture.Target) && c.This is HArg { Index: -1 });
        Check(restored == (mutation.Length == 0), sample.Name + " receiver proof " + mutation + ": " + string.Join("; ", body.Problems));
        if (mutation.Length == 0)
        {
            Check(body.Problems.Count == 0, sample.Name + " no residual gap: " + string.Join("; ", body.Problems));
            Check(calls.Select(c => c.Method.Name).SequenceEqual(new[] { "Before", "Target", "After" }),
                sample.Name + " keeps surrounding observable calls in native order");
            HCall target = calls.Single(c => ReferenceEquals(c.Method, fixture.Target));
            Check(!target.Virtual && target.Arguments.Length == 0 && target.Type?.Key == fixture.Target.ReturnType.Key,
                sample.Name + " exact direct target signature and return kind");
            if (sample.Boolean)
                Check(body.Blocks.SelectMany(b => b.Statements).OfType<HReturn>().Any(s => s.Value != null),
                    "Boolean native result remains observed by the caller");
        }
        else
            Check(!body.Notes.Any(n => n.StartsWith("receiver-independent proven metadata stale x0", StringComparison.Ordinal)),
                sample.Name + " cannot record a metadata proof for rejected input " + mutation);
    }
}
Console.WriteLine($"METADATA_STALE_RECEIVER_PASS checks={checks} builder_cases={builderCases} original_native_callees=2");

internal sealed class Fixture
{
    private readonly Il2CppModel model;
    private readonly ProgramAnalysis analysis;
    private readonly MethodDef caller;
    private readonly Function function;
    internal readonly MethodDef Target;
    internal Fixture(NativeCase sample, string mutation)
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        var image = new CodeImage(sample, mutation);
        var mdConstructor = typeof(MetadataFile).GetConstructor(flags, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binaryConstructor = typeof(Il2CppBinary).GetConstructor(flags, null, [typeof(NativeImage), typeof(int)], null)!;
        var metadata = (MetadataFile)mdConstructor.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)binaryConstructor.Invoke([image, MetaVersion.V31_1]);
        model = new Il2CppModel(image, metadata, binary);
        var assembly = new AssemblyModel { Name = "MetadataStaleReceiverFixture", ImageName = "MetadataStaleReceiverFixture.dll" };
        TypeDef Owner(int index, string name)
        {
            var type = new TypeDef { Index = index, Name = name, Namespace = "Fixture", Assembly = assembly, Flags = 1 };
            type.Sig = model.Sigs.TypeDef(type); return type;
        }
        TypeDef owner = Owner(1, "Owner"), other = Owner(2, "Other");
        TypeSig returned = model.Sigs.Primitive(sample.Boolean ? Il2CppTypeEnum.Boolean : Il2CppTypeEnum.Void);
        caller = new MethodDef { Index = 1, Name = "Run", Address = sample.Call - 8, DeclaringType = owner,
            Flags = (ushort)(6 | (mutation == "static-caller" ? MethodDef.Static : 0)), ReturnType = returned };
        Target = new MethodDef { Index = 2, Name = "Target", Address = sample.Start,
            DeclaringType = mutation == "cross-owner" ? other : owner, ReturnType = returned,
            Flags = (ushort)((mutation == "public" ? 6 : 1) | (mutation == "virtual" ? MethodDef.Virtual : 0)) };
        if (mutation == "parameter") Target.Parameters = [new ParamDef { Position = 0, Type = model.Sigs.Primitive(Il2CppTypeEnum.I4) }];
        MethodDef Marker(int index, string name, ulong address) => new() { Index = index, Name = name, Address = address,
            DeclaringType = owner, Flags = MethodDef.Static | 6, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
        MethodDef before = Marker(3, "Before", 0x212B910), after = Marker(4, "After", 0x212B920);
        owner.Methods = [caller, Target, before, after];
        foreach (MethodDef method in new[] { Target, before, after }) model.MethodsByAddress[method.Address] = [method];
        if (mutation == "ambiguous-target") model.MethodsByAddress[Target.Address].Add(new MethodDef
        {
            Index = 5, Name = "OtherTarget", DeclaringType = owner, ReturnType = returned, Flags = 1, Address = Target.Address
        });
        var helpers = new RuntimeHelpers();
        helpers.Add(0x1F2D9EC, new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "exact original null throw"));
        analysis = new ProgramAnalysis(model, helpers);
        analysis.Defaults.Slots[0x3000] = other;
        var block = new Block { Id = 0, Start = sample.Call - 8, End = sample.Call + 16 };
        function = new Function { Address = block.Start, End = block.End, Regs = RegisterModel.Arm64, Blocks = [block] };
        if (!caller.IsStatic)
        {
            Node incoming = function.NewNode(Op.Param, VT.I64, null); incoming.Imm = 0; function.Params[0] = incoming;
        }
        Node Add(Op op, VT type, ulong address, params Node[] inputs)
        {
            Node node = function.NewNode(op, type, block, inputs); node.Addr = address; block.Nodes.Add(node); return node;
        }
        Node Zero() { Node node = function.NewNode(Op.Const, VT.I64, null); node.Imm = 0; return node; }
        Node Call(MethodDef method, ulong at, params Node[] inputs)
        {
            Node node = Add(Op.Call, VT.None, at, inputs);
            node.Aux = new CallInfo { Target = method.Address, Slots = Enumerable.Range(0, inputs.Length)
                .Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            return node;
        }
        Call(before, sample.Call - 8, Zero());
        Node slot = function.NewNode(Op.SlotValue, mutation == "narrow-slot" ? VT.I32 : VT.I64, null);
        slot.Imm = 0x3000;
        if (mutation == "non-leaf-slot") slot.In = [Zero()];
        Node call = mutation == "parameter" ? Call(Target, sample.Call, slot, Zero(), Zero()) : Call(Target, sample.Call, slot, Zero());
        Node? result = null;
        if (sample.Boolean) { result = Add(Op.Proj, VT.I64, sample.Call, call); result.Imm = CallResult.IntReturn; }
        Call(after, sample.Call + 4, Zero());
        Add(Op.Return, VT.None, sample.Call + 8, result == null ? [] : [result]);
    }
    internal HMethod Build() => new HirBuilder(analysis, new LiftedMethod { Method = caller, Function = function,
        Abi = analysis.Abi.For(caller, [], []), Normalization = new NormalizeResult() }).Build();
}
