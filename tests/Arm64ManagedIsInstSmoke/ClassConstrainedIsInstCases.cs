using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static partial class ClassConstrainedIsInstCases
{
    private static int _checks, _positive, _negative, _builders, _runtime;
    private static void Check(bool ok, string why)
    { _checks++; if (!ok) throw new InvalidOperationException(why); }
    internal static void Run()
    {
        foreach (bool method in new[] { true, false })
        {
            var f = new Fixture(method);
            Check(f.Create(f.Argument()) is { Op: HTypeOp.RuntimeIsInst }, "bound concrete class constraint"); _positive++;
            Check(f.Create(new HConst(null, null)) != null, "literal null to the original T"); _positive++;
            var first = new HLocal(new HVar { Type = f.Target }) { Type = f.Target };
            Check(f.Create(first) != null, "second test consumes the original lexical T"); _positive++;
        }
        var ctor = new Fixture(); ctor.Parameter.Flags = GenericParam.DefaultConstructorConstraint;
        ctor.Model.Metadata.GenericParameters[0].Flags = GenericParam.DefaultConstructorConstraint;
        Check(ctor.Create(ctor.Argument()) != null, "concrete class plus new constraint"); _positive++;
        void Refuse(string name, Action<Fixture> mutate)
        {
            var f = new Fixture(); Check(f.Create(f.Argument()) != null, name + ": initial proof");
            foreach (int i in new[] { 0, 1, 3, 7 }) _ = f.Model.TypeAt(i);
            mutate(f); Check(f.Create(f.Argument()) == null, name); _negative++;
        }
        Refuse("foreign method owner", f => f.Parameter.OwnerMethod = new MethodDef());
        Refuse("both owner kinds set", f => f.Parameter.OwnerType = f.Host);
        Refuse("wrong parameter position", f => f.Parameter.Position = 1);
        Refuse("wrong generic index", f => f.Parameter.Index = 1);
        Refuse("owner parameter array replaced", f => f.Caller.GenericParameters = []);
        Refuse("model parameter identity replaced", f => f.Model.GenericParams[0] = new GenericParam());
        Refuse("model caller identity replaced", f => f.Model.Methods[0] = new MethodDef());
        Refuse("model declaring type identity replaced", f => f.Model.Types[3] = new TypeDef());
        Refuse("raw owner is type not method", f => f.Model.Metadata.GenericContainers[0].IsMethod = 0);
        Refuse("raw owner points to other method", f => f.Model.Metadata.GenericContainers[0].OwnerIndex = 1);
        Refuse("raw container starts elsewhere", f => f.Model.Metadata.GenericContainers[0].GenericParameterStart = 1);
        Refuse("raw container arity changes", f => f.Model.Metadata.GenericContainers[0].TypeArgc = 2);
        Refuse("raw generic owner changes", f => f.Model.Metadata.GenericParameters[0].OwnerIndex = 1);
        Refuse("raw constraint count changes", f => f.Model.Metadata.GenericParameters[0].ConstraintsCount = 0);
        Refuse("raw constraint index missing", f => f.Model.Metadata.GenericParameters[0].ConstraintsStart = -1);
        Refuse("raw flags disagree with linked declaration", f => f.Model.Metadata.GenericParameters[0].Flags = 4);
        Refuse("value constraint is not reference storage", f => { f.Parameter.Flags = 8; f.Model.Metadata.GenericParameters[0].Flags = 8; });
        Refuse("empty constraint is unconstrained", f => f.Parameter.Constraints = []);
        Refuse("interface alone permits structs", f => f.ChangeConstraint(f.Interface));
        Refuse("Object constraint permits values", f => f.ChangeConstraint(f.Object));
        Refuse("ValueType constraint permits values", f => f.ChangeConstraint(f.ValueType));
        Refuse("Enum constraint permits values", f => f.ChangeConstraint(f.Enum));
        Refuse("generic class outside this local policy", f => f.Base.GenericParameters = [new GenericParam()]);
        Refuse("imported native class", f => { f.Base.Flags |= 0x1000; f.Model.Metadata.Types[1].Flags = f.Base.Flags; });
        Refuse("raw import bit behind linked declaration", f => f.Model.Metadata.Types[1].Bitfield |= 32);
        Refuse("raw class flags behind old linked object", f => f.Model.Metadata.Types[1].Flags ^= 0x100);
        Refuse("raw constraint rewritten behind cached TypeAt", f => f.Model.Metadata.GenericParameterConstraints[0] = 2);
        Refuse("raw class descriptor rewritten behind cache", f => f.Model.Binary.Types[1].DefinitionIndex = 2);
        Refuse("raw class descriptor becomes a value", f => f.Model.Binary.Types[1].Type = Il2CppTypeEnum.ValueType);
        Refuse("raw class descriptor is byref", f => f.Model.Binary.Types[1].ByRef = true);
        Refuse("raw class descriptor has modifiers", f => f.Model.Binary.Types[1].NumMods = 1);
        Refuse("raw parent no longer matches linked hierarchy", f => f.Model.Metadata.Types[1].ParentIndex = 2);
        Refuse("linked parent cycle", f => f.Base.BaseType = f.Base.Sig);
        Refuse("linked parent missing", f => f.Base.BaseType = null);
        Refuse("raw method declaring type changes", f => f.Model.Metadata.Methods[0].DeclaringType = 1);
        Refuse("raw method generic container missing", f => f.Model.Metadata.Methods[0].GenericContainerIndex = -1);
        Refuse("raw method token changes", f => f.Model.Metadata.Methods[0].Token++);
        Refuse("raw declaring method extent changes", f => f.Model.Metadata.Types[3].MethodCount = 0);
        Refuse("caller removed from declaring methods", f => f.Host.Methods = []);
        var source = new Fixture();
        foreach (HExpr invalid in new HExpr[] {
            new HLocal(new HVar { Type = source.Int }) { Type = source.Object.Sig },
            new HArg(9) { Type = source.Object.Sig },
            new HOpaque("unresolved") { Type = source.Object.Sig },
            new HConst(0L, source.Object.Sig),
            new HArg(0) { Type = source.Int } })
        { Check(source.Create(invalid) == null, "source declaration/annotation must independently prove a reference"); _negative++; }
        var foreign = new GenericParam { Index = 0, Position = 0, IsMethodParameter = true,
            OwnerMethod = source.Caller, Constraints = [source.Base.Sig] };
        Check(source.Create(new HLocal(new HVar { Type = new SigFactory().GenericParam(foreign) })
            { Type = new SigFactory().GenericParam(foreign) }) == null, "same-key foreign source parameter is not its declaration"); _negative++;
        foreach (bool effects in new[] { true, false })
        foreach (bool repeated in new[] { true, false })
        {
            var f = new Fixture(); HMethod body = f.Build(effects, repeated);
            string text = HirPrinter.Canonical(body);
            Check(text.Contains("ManagedClassIsInst", StringComparison.Ordinal) != effects,
                "normal builder requires the complete runtime helper contract");
            Check(f.Function.Blocks.SelectMany(b => b.Nodes).Count(n => n.Op == Op.Call) == (repeated ? 2 : 1),
                "original native calls remain in IR");
            if (effects) Check(body.Problems.Count == 0, "normal builder introduces no gap");
            _builders++;
        }
        EmitAndRun();
        Console.WriteLine($"CLASS_CONSTRAINED_ISINST_PASS positive={_positive} negative={_negative} full_builders={_builders} whole_clr={_runtime} checks={_checks}; original_hits_not_claimed");
    }

    private sealed class Fixture
    {
        internal readonly Il2CppModel Model;
        internal readonly TypeDef Object, Base, Derived, Host, Interface, ValueType, Enum;
        internal readonly MethodDef Caller;
        internal readonly GenericParam Parameter;
        internal readonly TypeSig Target, Int;
        internal Function Function = null!;
        internal Fixture(bool method = true)
        {
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(flags, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(flags, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, MetaVersion.V31_1]);
            Model = new(image, metadata, binary);
            var assembly = new AssemblyModel { Name = "ClassConstraintFixture" };
            TypeDef Define(int index, string name, uint attrs = 1) => new()
                { Index = index, Namespace = "Fixture", Name = name, Flags = attrs, Assembly = assembly };
            Object = Define(0, "Object"); Object.Namespace = "System"; Object.Assembly = new() { Name = "mscorlib" };
            Object.Sig = Model.Sigs.Primitive(Il2CppTypeEnum.Object, Object);
            Base = Define(1, "Base"); Derived = Define(2, "Derived"); Host = Define(3, "Host");
            Interface = Define(4, "IValue", TypeDef.Interface | TypeDef.Abstract | 1);
            ValueType = Define(5, "ValueType"); ValueType.Namespace = "System"; ValueType.Assembly = Object.Assembly;
            Enum = Define(6, "Enum"); Enum.Namespace = "System"; Enum.Assembly = Object.Assembly;
            Model.Types = [Object, Base, Derived, Host, Interface, ValueType, Enum];
            foreach (TypeDef t in Model.Types.Skip(1)) { t.Sig = Model.Sigs.TypeDef(t); t.BaseType = Object.Sig; }
            Derived.BaseType = Base.Sig; Interface.BaseType = null; Enum.BaseType = ValueType.Sig;
            Int = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            Caller = new MethodDef { Index = 0, Token = 0x06000001, Name = "Test", DeclaringType = Host,
                Address = 0x1000, Flags = MethodDef.Static | 6,
                Parameters = [new ParamDef { Index = 0, Position = 0, Name = "value", Type = Object.Sig }] };
            Parameter = new GenericParam { Index = 0, Position = 0, Name = "T", IsMethodParameter = method,
                OwnerMethod = method ? Caller : null, OwnerType = method ? null : Host, Constraints = [Base.Sig] };
            Target = Model.Sigs.GenericParam(Parameter); Caller.ReturnType = Target;
            Caller.GenericParameters = method ? [Parameter] : []; Host.GenericParameters = method ? [] : [Parameter];
            Host.Methods = [Caller]; Model.Methods = [Caller]; Model.GenericParams = [Parameter];
            Model.Assemblies = [Object.Assembly, assembly];
            metadata.Types = Model.Types.Select(t => new TypeDefRow { Flags = t.Flags, ByvalTypeIndex = t.Index,
                ParentIndex = ReferenceEquals(t, Object) || ReferenceEquals(t, Interface) ? -1 : t.BaseType!.Definition!.Index,
                GenericContainerIndex = ReferenceEquals(t, Host) && !method ? 0 : -1,
                MethodStart = 0, MethodCount = (ushort)(ReferenceEquals(t, Host) ? 1 : 0) }).ToArray();
            metadata.Methods = [new MethodDefRow { DeclaringType = Host.Index, Token = Caller.Token,
                Flags = Caller.Flags, GenericContainerIndex = method ? 0 : -1 }];
            metadata.GenericParameters = [new GenericParameterRow { OwnerIndex = 0, Num = 0, ConstraintsStart = 0, ConstraintsCount = 1 }];
            metadata.GenericContainers = [new GenericContainerRow { OwnerIndex = method ? 0 : 3,
                IsMethod = method ? 1 : 0, TypeArgc = 1, GenericParameterStart = 0 }];
            metadata.GenericParameterConstraints = [Base.Index];
            foreach (TypeDef t in Model.Types) binary.Types.Add(new RawType { Type = ReferenceEquals(t, Object)
                ? Il2CppTypeEnum.Object : Il2CppTypeEnum.Class, DefinitionIndex = t.Index });
            binary.Types.Add(new RawType { Type = method ? Il2CppTypeEnum.MVar : Il2CppTypeEnum.Var, DefinitionIndex = 0 });
            typeof(Il2CppModel).GetField("_sigByTypeIndex", flags)!.SetValue(Model, new TypeSig?[binary.Types.Count]);
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", flags)!.GetValue(Model)!;
            foreach (TypeDef t in Model.Types) names.Add(t.ReflectionName, t);
            var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", flags)!.GetValue(Model)!;
            usages[0x4000] = new MetadataUsage(UsageKind.TypeInfo, 7) { Type = Target };
        }
        internal HArg Argument() => new(0) { Type = Object.Sig };
        internal HTypeExpr? Create(HExpr operand) => ManagedClassIsInstProof.CreateRuntimeClassConstrainedParameter(
            Target, operand, Caller, Object, Model);
        internal void ChangeConstraint(TypeDef type)
        { Parameter.Constraints = [type.Sig]; Model.Metadata.GenericParameterConstraints[0] = type.Index; }
        internal HMethod Build(bool fullContract, bool repeated)
        {
            Function = new() { Address = 0x1000, End = 0x1040, Regs = RegisterModel.Arm64 };
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1040 }; Function.Blocks.Add(block);
            Node source = Function.NewNode(Op.Param, VT.I64, null); source.Imm = 0; Function.Params[0] = source;
            Node info = Function.NewNode(Op.Param, VT.I64, null); info.Imm = 1; Function.Params[1] = info;
            Node Add(Op op, VT type, ulong pc, params Node[] inputs)
            { Node n = Function.NewNode(op, type, block, inputs); n.Addr = pc; block.Nodes.Add(n); return n; }
            Node klass = Add(Op.SlotValue, VT.I64, 0x1000); klass.Imm = 0x4000;
            Node current = source;
            for (int i = 0; i < (repeated ? 2 : 1); i++)
            {
                Node call = Add(Op.Call, VT.None, (ulong)(0x1004 + i * 8), current, klass);
                call.Aux = new CallInfo { Target = 0x5000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
                current = Add(Op.Proj, VT.I64, call.Addr, call); current.Imm = CallResult.IntReturn;
            }
            Add(Op.Return, VT.None, 0x1020, current);
            var helpers = new Helpers();
            helpers.Add(0x5000, new HelperInfo(HelperKind.ManagedClassIsInst, 2, false, true, "full original runtime contract")
                { RuntimeIsInstEffects = fullContract });
            var analysis = new ProgramAnalysis(Model, helpers);
            return new HirBuilder(analysis, new LiftedMethod { Method = Caller, Function = Function,
                Abi = analysis.Abi.For(Caller, [], [Base.Sig]), Normalization = new NormalizeResult() }).Build();
        }
        private sealed class Image : NativeImage
        { public override ImageFormat Format => ImageFormat.Elf; internal Image() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; } }
    }
}
