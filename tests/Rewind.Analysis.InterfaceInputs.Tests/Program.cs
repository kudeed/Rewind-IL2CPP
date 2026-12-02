using System.Collections;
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
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static void Check(bool value, string why)
    { assertions++; if (!value) throw new InvalidOperationException(why); }
    private static void Set(object obj, string name, object value) => obj.GetType().GetField(name, All)!.SetValue(obj, value);
    private static object? Invoke(object obj, string name, params object?[] args) => obj.GetType().GetMethod(name, All)!.Invoke(obj, args);
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x2000];
            Sections.Add(new ImageSection(".text", 0x1000, 0x100, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new ImageSection(".data", 0x2000, 0x100, SectionFlags.Read | SectionFlags.Write));
        }
        public void Word(ulong pc, uint word) => BitConverter.GetBytes(word).CopyTo(Memory, (int)(pc - MemoryBase));
    }
    private sealed class Scene
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly Normalizer Normalizer;
        public readonly Function Fn = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        public readonly TypeDef Face;
        public readonly MethodDef Method;
        public readonly Node Receiver, Metadata, Value;
        public Block Current;
        public Node Slow = null!, Entry = null!, Code = null!, Descriptor = null!, Dispatch = null!;
        public Node? CountTest, PairTest, OffsetRead;
        private ulong nextPc = 0x1000;
        public Scene(bool fast = false, bool walk = false)
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "Fixture", ImageName = "Fixture.dll" };
            Face = new TypeDef { Index = 0, Name = "IFace", Assembly = assembly, Token = 0x02000001, Flags = 0xA1 };
            Face.Sig = Model.Sigs.TypeDef(Face);
            Method = new MethodDef { Index = 0, Name = "Invoke", DeclaringType = Face, Token = 0x06000001,
                Flags = 0x446, Slot = 0, ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Position = 0, Name = "value", Type = Model.Sigs.ByRef(Model.Sigs.Primitive(Il2CppTypeEnum.I8)) }] };
            Face.Methods = [Method]; assembly.Types.Add(Face); Model.Types = [Face]; Model.Methods = [Method]; Model.Assemblies = [assembly];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Analysis.Defaults.Slots[0x2000] = Face;
            Analysis.Helpers.Add(0x3000, new Rewind.Analysis.Runtime.HelperInfo(
                Rewind.Analysis.Runtime.HelperKind.InterfaceInvokeDataSlow, 3, false, true, "interface_lookup"));
            Receiver = Fn.NewNode(Op.Param, VT.I64, null); Value = Fn.NewNode(Op.Param, VT.I64, null);
            Fn.Params[0] = Receiver; Fn.Params[1] = Value;
            Metadata = Fn.NewNode(Op.SlotValue, VT.I64, null); Metadata.Imm = 0x2000;
            Current = new Block { Id = 0 }; Fn.Blocks.Add(Current);
            if (fast) BuildFast(walk); else Entry = Lookup();
            Code = Load(Entry); Descriptor = Load(Add(Entry, 8));
            Dispatch = Node(Op.Call, VT.None, Code, Receiver, Value, Descriptor, Constant(123));
            Dispatch.Aux = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0),
                new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] };
            Node(Op.Return, VT.None);
            Normalizer = new Normalizer(Analysis); Set(Normalizer, "_fn", Fn); Set(Normalizer, "_b", new IrBuilder(Fn));
            Set(Normalizer, "_result", new NormalizeResult()); Invoke(Normalizer, "RememberInterfaceDispatchTypes");
        }
        public Node Constant(long value, VT type = VT.I64)
        { Node node = Fn.NewNode(Op.Const, type, null); node.Imm = value; return node; }
        public Node Node(Op op, VT type, params Node[] inputs)
        { Node node = Fn.NewNode(op, type, Current, inputs); Current.Nodes.Add(node); return node; }
        public Node Add(Node owner, long offset) => Node(Op.Add, VT.I64, owner, Constant(offset));
        public Node Load(Node address, VT type = VT.I64)
        {
            Node load = Node(Op.Load, type, address); load.Addr = nextPc; nextPc += 4;
            Image.Word(load.Addr, type == VT.I16 ? 0x79400000u : type == VT.I32 ? 0xB9400000u : 0xF9400000u); return load;
        }
        private Node Lookup()
        {
            Slow = Node(Op.Call, VT.None, Receiver, Metadata, Constant(0));
            Slow.Aux = new CallInfo { Target = 0x3000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            Node result = Node(Op.Proj, VT.I64, Slow); result.Imm = CallResult.IntReturn; return result;
        }
        private static void Edge(Block from, params Block[] to)
        { from.Succs.AddRange(to); foreach (Block next in to) next.Preds.Add(from); }
        private void BuildFast(bool walk)
        {
            Block entry = Current, compare = new() { Id = 1 }, fast = new() { Id = 2 }, slow = new() { Id = 3 }, join = new() { Id = 4 };
            Fn.Blocks.AddRange([compare, fast, slow, join]);
            Node klass = Load(Receiver), count = Load(Add(klass, Analysis.Klass.InterfaceOffsetsCount), VT.I16);
            Node count32 = Node(Op.ZExt, VT.I32, count);
            CountTest = Node(Op.CmpNe, VT.I1, count, Constant(0, VT.I16)); Node(Op.Branch, VT.None, CountTest);
            Block? back = null; Node? index = null, remaining = null;
            if (walk)
            {
                var preheader = new Block { Id = 5 }; back = new Block { Id = 6 };
                Fn.Blocks.AddRange([preheader, back]); Edge(entry, preheader, slow);
                Current = preheader; Node(Op.Jump, VT.None); Edge(preheader, compare);
                index = Fn.NewNode(Op.Phi, VT.I64, compare); remaining = Fn.NewNode(Op.Phi, VT.I32, compare);
                compare.Phis = [index, remaining];
                Current = back;
                Node next = Node(Op.Add, VT.I64, index, Constant(1));
                Node fewer = Node(Op.Sub, VT.I32, remaining, Constant(1, VT.I32));
                Node test = Node(Op.CmpNe, VT.I1, remaining, Constant(1, VT.I32)); Node(Op.Branch, VT.None, test);
                Edge(back, compare, slow); index.In = [Constant(0), next]; remaining.In = [count32, fewer];
            }
            else Edge(entry, compare, slow);
            Current = compare;
            Node pairs = Load(Add(klass, Analysis.Klass.InterfaceOffsets));
            if (index != null) pairs = Node(Op.Add, VT.I64, pairs, Node(Op.Mul, VT.I64, index, Constant(16)));
            Node compared = Load(pairs);
            PairTest = Node(Op.CmpEq, VT.I1, compared, Metadata); Node(Op.Branch, VT.None, PairTest); Edge(compare, fast, back ?? slow);
            Current = fast;
            OffsetRead = Load(Add(pairs, 8), VT.I32);
            Node offset = Node(Op.SExt, VT.I64, OffsetRead), scaled = Node(Op.Mul, VT.I64, offset, Constant(16));
            Node found = Node(Op.Add, VT.I64, Add(klass, Analysis.Klass.VTable), scaled);
            Node(Op.Jump, VT.None); Edge(fast, join);
            Current = slow; Node lookup = Lookup(); Node(Op.Jump, VT.None); Edge(slow, join);
            Current = join; Entry = Fn.NewNode(Op.Phi, VT.I64, join, found, lookup); join.Phis.Add(Entry);
        }
        public IDictionary Contracts(bool raw = false) => raw
            ? (IDictionary)typeof(Normalizer).GetMethod("InspectRawInterfaceInputs", All)!.Invoke(null, [Analysis, Fn])!
            : (IDictionary)Invoke(Normalizer, "InterfaceCallContracts")!;
        public bool Trim() => (bool)Invoke(Normalizer, "TrimInterfaceCallInputs")!;
    }
    private static void Main()
    {
        foreach (int shape in new[] { 0, 1, 2 })
        {
            var good = new Scene(shape != 0, shape == 2);
            Check(good.Contracts().Contains(good.Dispatch), "Complete interface code/MethodInfo pair: shape=" + shape);
            Check(good.Contracts(raw: true).Contains(good.Dispatch) && good.Dispatch.In.Length == 5 && !good.Slow.Dead,
                "Raw inspection proves inputs without rewriting dispatch or helper");
            Check(good.Trim() && good.Dispatch.In.Length == 4, "Only ABI-absent captured argument is trimmed");
            Check(good.Dispatch.In[0] == good.Code && good.Dispatch.In[1] == good.Receiver &&
                good.Dispatch.In[2] == good.Value && good.Dispatch.In[3] == good.Descriptor && !good.Slow.Dead,
                "Target, receiver, value, descriptor and original lookup effects survive");
        }
        Action<Scene>[] rejected = [
            s => s.Dispatch.In[3] = s.Constant(0),
            s => s.Dispatch.In[1] = s.Value,
            s => s.Image.Word(s.Code.Addr, 0xC8DFFC00),
            s => s.Image.Word(s.Descriptor.Addr, 0xB9400000),
            s => ((CallInfo)s.Dispatch.Aux!).Slots[3] = new(ArgSlotKind.IntReg, 1),
            s => s.Slow.In[2] = s.Constant(65536),
            s => s.Dispatch.Dead = true,
            s => s.Descriptor.Dead = true,
            s => s.Analysis.Abi.For(s.Method, [], []).UsesFullySharedRuntime = true,
            s => s.Analysis.Abi.For(s.Method, [], []).UsesFullySharedReturnBuffer = true
        ];
        foreach (Action<Scene> mutate in rejected)
        {
            var s = new Scene(); mutate(s);
            Check(!s.Contracts().Contains(s.Dispatch), "Incomplete, mismatched or unsupported physical inputs reject trimming");
        }
        foreach (string defect in new[] { "empty", "wrong-face", "wrong-offset", "acquire", "bad-edge", "wrong-stride" })
        {
            var s = new Scene(true);
            if (defect == "empty") s.CountTest!.Op = Op.CmpEq;
            if (defect == "wrong-face") s.PairTest!.In[1] = s.Constant(0);
            if (defect == "wrong-offset") s.OffsetRead!.In[0].In[1] = s.Constant(12);
            if (defect == "acquire") s.Image.Word(s.OffsetRead!.Addr, 0x88DFFC00);
            if (defect == "bad-edge") s.Entry.Block!.Preds[0].Succs.Clear();
            if (defect == "wrong-stride") s.Entry.In[0].In[1].In[1] = s.Constant(8);
            Check(!s.Contracts().Contains(s.Dispatch), "Fast path rejects " + defect);
        }
        foreach (string defect in new[] { "step", "count", "edge" })
        {
            var s = new Scene(true, true); Block loop = s.Fn.Blocks.Single(b => b.Id == 1);
            if (defect == "step") loop.Phis[0].In[1].In[1] = s.Constant(2);
            if (defect == "count") loop.Phis[1].In[1].In[1] = s.Constant(2, VT.I32);
            if (defect == "edge") loop.Preds[1].Succs.Clear();
            Check(!s.Contracts().Contains(s.Dispatch), "Bounded interface walk rejects " + defect);
        }
        Console.WriteLine($"INTERFACE_INPUTS_PASS assertions={assertions} raw-inspection slow-fast-pairing ABI-inputs bounds");
    }
}
