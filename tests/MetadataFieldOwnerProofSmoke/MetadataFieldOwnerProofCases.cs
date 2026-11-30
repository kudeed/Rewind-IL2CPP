using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

/// <summary>
/// B16 immutable metadata proof regressions. This group does not run native recovery.
/// It must be invoked only by the centrally gated affected-test entry.
/// </summary>
internal static class MetadataFieldOwnerProofCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks;
    private static void Check(bool value, string reason)
    { if (!value) throw new InvalidOperationException(reason); _checks++; }

    internal static void Run()
    {
        foreach (string mode in new[] { "class-context", "cached-junk", "method-context",
            "same-phi", "self-definition" })
        {
            var fixture = new Fixture(mode);
            SFieldInfo? result = fixture.Resolve();
            Check(result != null && ReferenceEquals(result.Field, fixture.Field),
                mode + " exact declaration, including static prefix");
            Check(result!.DeclaringType is GenericInstSig g &&
                ReferenceEquals(g.Definition, fixture.FieldOwner) &&
                g.Arguments is [GenericParamSig own] &&
                ReferenceEquals(own.Parameter, fixture.Parameter),
                mode + " preserves original generic parameter identity");
            Check(fixture.Unchanged(), mode + " proof did not emit/cache managed values");
        }
        foreach (string mode in new[] { "wrong-kind", "slot-oob", "unaligned-slot",
            "wrong-fields-offset", "foreign-same-name-parameter", "partial-context",
            "foreign-method", "missing-range", "unknown-descriptor", "different-phi",
            "malformed-phi", "cycle", "volatile-load", "erased-owner",
            "cached-foreign-origin", "cached-volatile-load", "cached-different-phi", "forged-slot-cache" })
        {
            var fixture = new Fixture(mode);
            Check(fixture.Resolve() == null, mode + " remains unproved");
            Check(fixture.Unchanged(), mode + " rejection preserves existing semantic cache");
        }
        Console.WriteLine($"ARM64_METADATA_FIELD_OWNER_PROOF_SMOKE_PASS checks={_checks}");
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new {
            suite = "metadata-owner-proof", pass = true, checks = _checks, runtime_cases = 0 }));
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image()
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = 0x1000; Memory = new byte[0x1000];
        }
    }

    private sealed class Fixture
    {
        internal readonly FieldDef Field;
        internal readonly TypeDef FieldOwner;
        internal readonly GenericParam Parameter;
        private readonly HirBuilder _builder;
        private readonly Node _fieldInfo;
        private readonly Dictionary<Node, Sem> _sem;
        private readonly Dictionary<Node, Sem> _before;
        private readonly GenericParam[] _own;

        internal Fixture(string mode)
        {
            var image = new Image();
            var metaCtor = typeof(MetadataFile).GetConstructor(Private, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!;
            var binaryCtor = typeof(Il2CppBinary).GetConstructor(Private, null,
                [typeof(NativeImage), typeof(int)], null)!;
            var model = new Il2CppModel(image,
                (MetadataFile)metaCtor.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
                (Il2CppBinary)binaryCtor.Invoke([image, MetaVersion.V31_1]));
            var assembly = new AssemblyModel { Name = "MetadataOwnerFixture", ImageName = "MetadataOwnerFixture.dll" };
            var current = new TypeDef { Index = 0, Token = 0x02000001, Name = "Current",
                Namespace = "Fixture", Assembly = assembly, Flags = 1 };
            current.Sig = model.Sigs.TypeDef(current);
            FieldOwner = new TypeDef { Index = 1, Token = 0x02000002, Name = "FieldOwner",
                Namespace = "Fixture", Assembly = assembly, Flags = 1 };
            FieldOwner.Sig = model.Sigs.TypeDef(FieldOwner);
            Parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = current };
            current.GenericParameters = [Parameter];
            var fieldParameter = new GenericParam { Index = 1, Position = 0, Name = "T", OwnerType = FieldOwner };
            FieldOwner.GenericParameters = [fieldParameter];
            var caller = new MethodDef { Index = 0, Token = 0x06000001, Name = "Read",
                DeclaringType = current, Flags = MethodDef.Static | 6,
                ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.I8) };
            if (mode == "method-context")
            {
                current.GenericParameters = [];
                Parameter.IsMethodParameter = true; Parameter.OwnerType = null; Parameter.OwnerMethod = caller;
                caller.GenericParameters = [Parameter];
            }
            Field = new FieldDef { Index = 1, Token = 0x04000002, Name = "Data",
                DeclaringType = FieldOwner, Attrs = 6, Type = model.Sigs.Primitive(Il2CppTypeEnum.I8), Offset = 0 };
            FieldOwner.Fields = [
                new FieldDef { Index = 0, Token = 0x04000001, Name = "Prefix",
                    DeclaringType = FieldOwner, Attrs = FieldDef.Static | 6, Type = Field.Type, Offset = 0 },
                Field ];
            current.Methods = [caller]; model.Types = [current, FieldOwner]; model.Methods = [caller];
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(model)!;
            names[current.ReflectionName] = current; names[FieldOwner.ReflectionName] = FieldOwner;

            GenericParam slotParameter = mode is "foreign-same-name-parameter" or "cached-foreign-origin"
                ? new GenericParam { Index = 2, Position = 0, Name = "T", OwnerType = FieldOwner }
                : Parameter;
            TypeSig slotType = model.Sigs.GenericInst(FieldOwner, [model.Sigs.GenericParam(slotParameter)]);
            if (mode == "erased-owner") slotType = FieldOwner.Sig;
            var items = new[] { new RgctxItem(mode == "wrong-kind" ? RgctxKind.Type : RgctxKind.Class, slotType, null) };
            var ranges = new Dictionary<(string, uint), RgctxItem[]>();
            if (mode != "missing-range")
                ranges[(assembly.ImageName, mode == "method-context" ? caller.Token : current.Token)] = items;
            typeof(Il2CppModel).GetField("_rgctx", Private)!.SetValue(model, ranges);

            var analysis = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            var function = new Function { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1800 };
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1800 }; function.Blocks.Add(block);
            Node Add(Op op, VT type, params Node[] input)
            {
                Node node = function.NewNode(op, type, block, input);
                node.Addr = 0x1000 + (ulong)block.Nodes.Count * 4; block.Nodes.Add(node); return node;
            }
            Node Const(long value) { Node n = Add(Op.Const, VT.I64); n.Imm = value; return n; }
            Node Load(Node source, long offset)
            { return Add(Op.Load, VT.I64, Add(Op.Add, VT.I64, source, Const(offset))); }

            // The only cached descriptor leaf is the exact incoming hidden ABI
            // parameter. Arbitrary cached constants are not original metadata.
            Node descriptor = function.NewNode(Op.Param, VT.I64, null);
            descriptor.Imm = RegisterModel.Arm64.IntArgs[0];
            function.Params[RegisterModel.Arm64.IntArgs[0]] = descriptor;
            Node ownClass = Load(descriptor, 0x20);
            Node context = mode == "method-context" ? Load(descriptor, 0x38) : Load(ownClass, analysis.Klass.RgctxData);
            Node fieldClass = Load(context, mode == "slot-oob" ? 8 : mode == "unaligned-slot" ? 4 : 0);
            if (mode is "volatile-load" or "cached-volatile-load") fieldClass.Aux = new object();
            Node actualClass = fieldClass;
            if (mode is "same-phi" or "different-phi" or "malformed-phi" or "cycle" or "cached-different-phi")
            {
                Node alternative = mode is "different-phi" or "cached-different-phi" ? Const(0x7100) : Load(context, 0);
                Node phi = function.NewNode(Op.Phi, VT.I64, block, [fieldClass, alternative]);
                block.Phis.Add(phi);
                block.Preds.Add(new Block { Id = 1 }); block.Preds.Add(new Block { Id = 2 });
                if (mode == "malformed-phi") block.Preds.RemoveAt(1);
                if (mode == "cycle") phi.In[1] = phi;
                actualClass = phi;
            }
            if (mode == "forged-slot-cache") { actualClass = Add(Op.SlotValue, VT.I64); actualClass.Imm = 0x7000; }
            Node table = Load(actualClass, mode == "wrong-fields-offset" ? 0x88 : 0x80);
            _fieldInfo = Add(Op.Add, VT.I64, table, Const(0x20));
            _builder = new HirBuilder(analysis, new LiftedMethod {
                Method = caller, Abi = analysis.Abi.For(caller, [], []),
                Function = function, Normalization = new NormalizeResult() });
            _sem = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Private)!.GetValue(_builder)!;
            MethodDef descriptorMethod = caller;
            if (mode == "foreign-method")
                descriptorMethod = new MethodDef { Index = 1, DeclaringType = FieldOwner, Name = "Other",
                    Token = 0x06000002, Flags = MethodDef.Static | 6, ReturnType = caller.ReturnType };
            MethodInst? instance = mode == "partial-context" ? new MethodInst {
                Method = caller, ClassArguments = [model.Sigs.GenericParam(Parameter), model.Sigs.GenericParam(Parameter)] } : null;
            _sem[descriptor] = mode == "unknown-descriptor" ? SJunk.Instance : new SMethod(descriptorMethod, instance);
            if (mode == "self-definition") _sem[ownClass] = new SKlass(current.Sig);
            if (mode == "cached-junk")
            { _sem[ownClass] = SJunk.Instance; _sem[context] = SJunk.Instance; _sem[fieldClass] = SJunk.Instance; }
            if (mode is "cached-foreign-origin" or "cached-volatile-load" or "cached-different-phi" or "forged-slot-cache")
                _sem[actualClass] = new SKlass(model.Sigs.GenericInst(FieldOwner, [model.Sigs.GenericParam(Parameter)]));
            _own = [Parameter];
            _before = new Dictionary<Node, Sem>(_sem);
        }

        internal SFieldInfo? Resolve()
        {
            HashSet<GenericParam>? previous = HirBuilder.OwnParameters;
            try
            {
                HirBuilder.OwnParameters = _own.ToHashSet();
                // First prove the class without Eval/Peek, then use production field indexing.
                Node table = _fieldInfo.In[0];
                Node klass = table.In[0].In[0];
                var ownerMethod = typeof(HirBuilder).GetMethod("MetadataFieldOwnerType", Private)!;
                if (ownerMethod.Invoke(_builder, [klass]) is not TypeSig owner) return null;
                var fieldMethod = typeof(HirBuilder).GetMethod("MetadataFieldInfo", Private)!;
                return (SFieldInfo?)fieldMethod.Invoke(_builder, [_fieldInfo]);
            }
            finally { HirBuilder.OwnParameters = previous; }
        }
        internal bool Unchanged() => _sem.Count == _before.Count &&
            _before.All(p => _sem.TryGetValue(p.Key, out Sem? s) && ReferenceEquals(s, p.Value));
    }
}
