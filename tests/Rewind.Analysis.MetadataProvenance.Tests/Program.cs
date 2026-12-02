using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private static int assertions;
    private static void Check(bool value, string why)
    { assertions++; if (!value) throw new InvalidOperationException(why); }
    private static void Set(object obj, string name, object? value) => obj.GetType().GetField(name, All)!.SetValue(obj, value);
    private static object? Call(object obj, string name, params object?[] args) => obj.GetType().GetMethod(name, All)!.Invoke(obj, args);
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x2000];
            Sections.Add(new ImageSection(".text", 0x1000, 0x100, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new ImageSection(".data", 0x2000, 0x100, SectionFlags.Read | SectionFlags.Write));
        }
    }
    private sealed class Scene
    {
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly Normalizer Normalizer;
        public readonly Function Fn = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0 }, Loop = new() { Id = 1 };
        public readonly MethodDef Method;
        public readonly TypeDef Owner, Face;
        public readonly GenericParam Parameter;
        public readonly MethodAbi Abi;
        public readonly Node Incoming;
        public Scene()
        {
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            var assembly = new AssemblyModel { Name = "Fixture", ImageName = "Fixture.dll" };
            Owner = new TypeDef { Index = 0, Name = "Owner", Assembly = assembly, Token = 0x02000001 };
            Face = new TypeDef { Index = 1, Name = "IFace", Assembly = assembly, Flags = 0xA1, Token = 0x02000002 };
            Owner.Sig = Model.Sigs.TypeDef(Owner); Face.Sig = Model.Sigs.TypeDef(Face);
            Parameter = new GenericParam { Index = 0, Name = "T", IsMethodParameter = true, Position = 0 };
            Method = new MethodDef { Index = 0, Name = "Generic", DeclaringType = Owner, Address = 0x1000,
                Token = 0x06000001, Flags = (ushort)(6 | MethodDef.Static), ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                GenericParameters = [Parameter], Slot = MethodDef.InvalidSlot };
            Parameter.OwnerMethod = Method; Owner.Methods = [Method]; assembly.Types.AddRange([Owner, Face]);
            Model.Types = [Owner, Face]; Model.Methods = [Method]; Model.Assemblies = [assembly]; Model.MethodsByAddress[0x1000] = [Method];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Abi = Analysis.Abi.For(Method, [], [Face.Sig]);
            Fn.Blocks = [Entry, Loop]; Entry.Succs = [Loop]; Loop.Preds = [Entry, Loop]; Loop.Succs = [Loop];
            Entry.Nodes = [Fn.NewNode(Op.Jump, VT.None, Entry)]; Loop.Nodes = [Fn.NewNode(Op.Jump, VT.None, Loop)];
            Incoming = Fn.NewNode(Op.Param, VT.I64, null); Fn.Params[0] = Incoming;
            Normalizer = new Normalizer(Analysis);
            Set(Normalizer, "_fn", Fn); Set(Normalizer, "_b", new IrBuilder(Fn)); Set(Normalizer, "_result", new NormalizeResult());
            Type context = typeof(Normalizer).GetNestedType("MethodContext", BindingFlags.NonPublic)!;
            Set(Normalizer, "_methodContext", Activator.CreateInstance(context, All, null,
                [Method, Array.Empty<TypeSig>(), new TypeSig[] { Face.Sig }, Abi, null], null));
            Rgctx(RgctxKind.Class);
        }
        public void Rgctx(RgctxKind kind) => Set(Model, "_rgctx", new Dictionary<(string, uint), RgctxItem[]>
        { [(Owner.Assembly.ImageName, Method.Token)] = [new(kind, Model.Sigs.GenericParam(Parameter), null)] });
        public Node Constant(long value) { Node n = Fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
        public Node Expr(Op op, params Node[] inputs)
        { Node n = Fn.NewNode(op, VT.I64, Loop, inputs); Loop.Nodes.Insert(Loop.Nodes.Count - 1, n); return n; }
        public Node Member(Node owner, int offset) => Expr(Op.Load, Expr(Op.Add, owner, Constant(offset)));
        public Node Slot(ulong slot, MetadataUsage usage)
        {
            ((ConcurrentDictionary<ulong, MetadataUsage?>)Model.GetType().GetField("_usageCache", All)!.GetValue(Model)!)[slot] = usage;
            Node n = Fn.NewNode(Op.SlotValue, VT.I64, null); n.Imm = (long)slot; return n;
        }
        public object? Metadata(Node n) => Call(Normalizer, "MethodMetadataOf", n, 0, new HashSet<Node>());
        public TypeSig? Klass(Node n) => (TypeSig?)Call(Normalizer, "MetadataClassType", n, 0, new HashSet<Node>());
    }
    private static void Main()
    {
        var own = new Scene();
        Check(own.Metadata(own.Incoming) is { } proof && proof.GetType().GetProperty("Method")!.GetValue(proof) == own.Method,
            "Own ABI identifies exact generic MethodInfo");
        Check(own.Klass(own.Member(own.Incoming, 32))?.Key == own.Owner.Sig.Key, "MethodInfo.klass preserves declaring type");
        Node table = own.Member(own.Incoming, 56), klass = own.Expr(Op.Load, table);
        Check(own.Klass(klass)?.Key == own.Face.Sig.Key, "Method RGCTX class substitutes actual method arguments");
        Check(Call(own.Normalizer, "KnownDispatchInterface", klass) is TypeSig face && face.Key == own.Face.Sig.Key,
            "Declared interface comes from exact generic metadata, not object static type");
        own.Analysis.Helpers.ByAddress[0x3000] = new Rewind.Analysis.Runtime.HelperInfo(
            Rewind.Analysis.Runtime.HelperKind.InterfaceInvokeDataSlow, 3, false, true, "interface_lookup");
        Node receiver = own.Fn.NewNode(Op.Param, VT.I64, null);
        Node lookup = own.Expr(Op.Call, receiver, klass, own.Constant(0));
        lookup.Aux = new CallInfo { Target = 0x3000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        Call(own.Normalizer, "RememberInterfaceDispatchTypes");
        Check(Call(own.Normalizer, "DispatchInterface", lookup, own.Constant(0)) is TypeSig declared && declared.Key == own.Face.Sig.Key,
            "Original slow lookup retains proven interface identity across later graph changes");
        Node unrelated = own.Expr(Op.Call, receiver, klass, own.Constant(0)); unrelated.Aux = lookup.Aux;
        Check(Call(own.Normalizer, "DispatchInterface", unrelated, own.Constant(0)) == null,
            "Another helper call cannot borrow original lookup identity");
        own.Rgctx(RgctxKind.Array);
        Check(own.Klass(klass) is SzArraySig array && array.ElementType.Key == own.Face.Sig.Key, "Array RGCTX constructs exact array type");
        foreach (RgctxKind kind in new[] { RgctxKind.Type, RgctxKind.Method, RgctxKind.Constrained })
        { own.Rgctx(kind); Check(own.Klass(klass) == null, "Non-class RGCTX kind is not a class pointer"); }
        own.Rgctx(RgctxKind.Class);
        Check(own.Klass(own.Member(table, 8)) == null, "Out-of-range RGCTX index is rejected");
        Check(own.Klass(own.Expr(Op.Load, own.Incoming)) == null, "Arbitrary pointer load is not class metadata");
        own.Incoming.Dead = true; Check(own.Metadata(own.Incoming) == null, "Dead own MethodInfo is rejected");
        own.Incoming.Dead = false; own.Abi.Known = false;
        Check(own.Metadata(own.Incoming) == null, "Unknown ABI without registered body cannot locate hidden pointer");

        var merged = new Scene();
        // Non-generic registered slot is independently valid without an own-method context.
        var method = new MethodDef { Index = 1, Name = "Other", DeclaringType = merged.Owner, Token = 0x06000002 };
        Node seed = merged.Slot(0x2000, new MetadataUsage(UsageKind.MethodDef, 1) { Method = method });
        Node a = merged.Fn.NewNode(Op.Phi, VT.I64, merged.Loop), b = merged.Fn.NewNode(Op.Phi, VT.I64, merged.Loop);
        a.In = [seed, b]; b.In = [seed, a]; merged.Loop.Phis = [a, b];
        Check(merged.Metadata(a) is { } carried && carried.GetType().GetProperty("Method")!.GetValue(carried) == method,
            "Grounded mutually recursive MethodInfo phis preserve exact registered method");
        b.In[0] = merged.Incoming;
        Check(merged.Metadata(a) == null, "Different method identity cannot enter the same phi family");
        b.In[0] = seed; merged.Entry.Succs.Clear();
        Check(merged.Metadata(a) == null, "Malformed incoming edge cannot bypass family proof through recursive path");

        var fresh = new Scene();
        Check((bool)Call(fresh.Normalizer, "LoadedMetadataType", fresh.Model.Sigs.GenericParam(fresh.Parameter), 0)!,
            "Own reified generic parameter is a loaded metadata type");
        var foreign = new GenericParam { Index = 10, Name = "Foreign", IsMethodParameter = true };
        Check(!(bool)Call(fresh.Normalizer, "LoadedMetadataType", fresh.Model.Sigs.GenericParam(foreign), 0)!, "Foreign generic parameter is not own context");
        var empty = new Function { Regs = RegisterModel.Arm64 }; var block = new Block(); empty.Blocks.Add(block);
        block.Nodes.Add(empty.NewNode(Op.Return, VT.None, block));
        fresh.Normalizer.Run(empty);
        Check(fresh.Metadata(fresh.Incoming) == null, "Public context-free Run clears the previous method context");
        Console.WriteLine($"METADATA_PROVENANCE_PASS assertions={assertions} own-ABI generic-substitution rgctx-kinds phi-identity context-isolation");
    }
}
