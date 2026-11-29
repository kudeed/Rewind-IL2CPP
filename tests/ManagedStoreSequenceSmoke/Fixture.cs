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
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal sealed class ProofFixture
{
    internal readonly SigFactory Sigs = new();
    internal readonly Block Block = new();
    internal readonly HBlock Hir = new();
    internal readonly List<Node> Stores = [];
    internal readonly List<HAssign> Assignments = [];
    internal readonly Node Base = new() { Op = Op.Param, Type = VT.I64 };
    internal readonly HashSet<Node> Used = [];
    internal readonly TypeSig Object;
    internal readonly TypeDef Owner;
    internal readonly Node Call;
    internal ManagedStoreBarrierProof.Witness? Witness;
    internal bool ManagedVoid = true;

    internal ProofFixture(int count, int target = 0, bool tail = false)
    {
        Object = Sigs.Primitive(Il2CppTypeEnum.Object);
        Owner = new TypeDef { Name = "Owner", Assembly = new AssemblyModel { Name = "StoreSequenceProof" } };
        Owner.Sig = Sigs.TypeDef(Owner);
        for (int i = 0; i < count; i++)
        {
            var offset = new Node { Op = Op.Const, Type = VT.I64, Imm = 16 + i * 8 };
            var address = new Node { Op = Op.Add, Type = VT.I64, In = [Base, offset] };
            var value = new Node { Op = Op.Param, Type = VT.I64, Imm = i + 1 };
            var store = new Node { Op = Op.Store, Block = Block, In = [address, value] };
            var field = new FieldDef { Name = "F" + i, DeclaringType = Owner, Type = Object, Offset = 16 + i * 8 };
            var assignment = new HAssign(new HField { Field = field, Type = Object,
                Object = new HArg(0) { Type = Owner.Sig } }, new HArg(1) { Type = Object });
            Stores.Add(store); Assignments.Add(assignment);
            Block.Nodes.Add(store); Hir.Statements.Add(assignment);
        }
        Node selected = target < count ? Stores[target].In[0]
            : new Node { Op = Op.Add, Type = VT.I64, In = [Base, new Node { Op = Op.Const, Type = VT.I64, Imm = 16 + target * 8 }] };
        Call = new Node { Op = tail ? Op.TailCall : Op.Call, Block = Block, In = [selected],
            Aux = new CallInfo { Target = 0x1F2D6F8, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.Add(Call); Rebuild();
    }

    internal void Rebuild()
    {
        Witness = null;
        for (int i = 0; i < Stores.Count; i++)
            Witness = ManagedStoreBarrierProof.RecordSequence(Stores[i], Assignments[i], Witness);
    }
    internal void Insert(Node node)
    {
        node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Stores[^1]), node);
    }
    internal void Projection(int lane)
    {
        var node = new Node { Op = Op.Proj, Type = VT.I64, Imm = lane, In = [Call], Block = Block };
        Block.Nodes.Add(node); Used.Add(node);
    }
    internal void Scalar(int index, long native, int managed)
    {
        TypeSig integer = Sigs.Primitive(Il2CppTypeEnum.I4);
        var field = (HField)Assignments[index].Target;
        field.Field.Type = integer; field.Type = integer;
        Assignments[index].Value = new HConst(managed, integer);
        Stores[index].In[1] = new Node { Op = Op.Const, Type = VT.I32, Imm = native };
    }
    internal bool Match() => ManagedStoreBarrierProof.CanElide(Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
}

internal sealed class HirFixture
{
    internal const ulong Barrier = 0x1F2D6F8;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Owner;
    internal readonly FieldDef[] Fields;
    internal readonly MethodDef Caller;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
    internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x2000 };
    internal readonly List<Node> Stores = [];
    internal readonly int[] Order;
    internal readonly int Count;
    internal readonly bool Clear;
    internal readonly FieldDef Scalar;
    internal readonly bool HasScalar;
    internal readonly int ScalarValue;
    internal readonly Type RuntimeReferenceType;

    internal HirFixture(int count, int target = 0, bool tail = false, string interruption = "", bool clear = false,
        bool gameOrder = false, string nativeCase = "", int scalarValue = 7)
    {
        bool onDisable = nativeCase == "12EF", rewardLimit = nativeCase == "186C";
        if (nativeCase.Length != 0 && !onDisable && !rewardLimit || nativeCase.Length != 0 && count != 1)
            throw new ArgumentException(nameof(nativeCase));
        Count = count; Clear = clear || onDisable;
        HasScalar = interruption == "scalar" || nativeCase.Length != 0;
        ScalarValue = onDisable ? -1 : rewardLimit ? 0 : scalarValue;
        RuntimeReferenceType = onDisable ? typeof(Action<int, bool, UnityEngine.RectTransform>)
            : rewardLimit ? typeof(Func<int>) : typeof(object);
        Model = EmptyModel();
        TypeSig obj = nativeCase.Length == 0 ? Model.Sigs.Primitive(Il2CppTypeEnum.Object) : DelegateType(onDisable);
        TypeSig integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        Owner = new TypeDef { Index = 1, Name = "Owner", Namespace = "SequenceFixture", Flags = 1,
            Assembly = new AssemblyModel { Name = "ManagedStoreSequenceFixture" } };
        Owner.Sig = Model.Sigs.TypeDef(Owner);
        Fields = Enumerable.Range(0, count).Select(i => new FieldDef { Index = i,
            Name = onDisable ? "m_Click" : rewardLimit ? "m_RewardCountLimit" : "F" + i,
            DeclaringType = Owner, Type = obj, Attrs = 6,
            Offset = onDisable ? 144 : rewardLimit ? 24 : 56 + i * 8 }).ToArray();
        Scalar = new FieldDef { Index = count, Name = onDisable ? "m_Index" : rewardLimit ? "m_RewardCount" : "Scalar",
            DeclaringType = Owner, Type = integer, Attrs = 6,
            Offset = onDisable ? 112 : rewardLimit ? 16 : 56 + count * 8 };
        Owner.Fields = [.. Fields, Scalar];
        Caller = new MethodDef { Index = 1, Name = "Run", DeclaringType = Owner, Flags = MethodDef.Static | 6,
            ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Name = "owner", Type = Owner.Sig },
                new ParamDef { Position = 1, Name = "first", Type = obj },
                new ParamDef { Position = 2, Name = "second", Type = obj }] };
        var helpers = new Helpers();
        helpers.Add(Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "B3 proved mark-only contract")
            { ManagedStoreBarrierOnly = interruption != "unproved-helper", Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Model, helpers);
        Function.Blocks.Add(Block);
        Node owner = Parameter(0), first = Parameter(1), second = Parameter(2), zero = Constant(0);
        Order = gameOrder ? [1, 0, 2] : Enumerable.Range(0, count).ToArray();
        Node[] addresses = Fields.Select(f => Add(Op.Add, VT.I64, owner, Constant(f.Offset))).ToArray();
        for (int n = 0; n < Order.Length; n++)
        {
            int i = Order[n];
            Node value = Clear || i % 3 == 1 ? zero : i % 3 == 0 ? first : second;
            Stores.Add(Add(Op.Store, VT.None, addresses[i], value));
            if (n == 0 && HasScalar)
                Add(Op.Store, VT.None, Add(Op.Add, VT.I64, owner, Constant(Scalar.Offset)), Constant(ScalarValue, VT.I32));
            if (n == 0 && interruption.Length != 0 && interruption is not ("unproved-helper" or "scalar"))
            {
                switch (interruption)
                {
                    case "read": Add(Op.Load, VT.I64, addresses[0]); break;
                    case "scalar-expression":
                        Add(Op.Store, VT.None, Add(Op.Add, VT.I64, owner, Constant(Scalar.Offset)),
                            Add(Op.Add, VT.I32, Constant(7, VT.I32), Constant(1, VT.I32))); break;
                    case "scalar-width":
                        Add(Op.Store, VT.None, Add(Op.Add, VT.I64, owner, Constant(Scalar.Offset)), Constant(7)); break;
                    case "raw-store": Add(Op.Store, VT.None, Constant(0x9000), first); break;
                    case "call": Add(Op.Call, VT.None).Aux = new CallInfo { Target = 0x9000 }; break;
                    case "atomic": Add(Op.Call, VT.None).Aux = new CallInfo { Intrinsic = "fixture_atomic" }; break;
                    default: throw new ArgumentException(interruption);
                }
            }
        }
        Node address = target < count ? addresses[target] : Add(Op.Add, VT.I64, owner, Constant(56 + target * 8));
        Node call = Add(tail ? Op.TailCall : Op.Call, VT.None, address);
        call.Aux = new CallInfo { Target = Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        if (!tail) Add(Op.Return, VT.None);
    }

    // Fixture metadata models the two actual field signatures and offsets. RectTransform below is
    // a local metadata/runtime stand-in: these fixtures do not execute either recovered game method.
    private TypeSig DelegateType(bool onDisable)
    {
        var definition = new TypeDef { Index = 2, Namespace = "System", Name = onDisable ? "Action`3" : "Func`1",
            Assembly = new AssemblyModel { Name = "mscorlib" }, IsDelegate = true };
        definition.GenericParameters = Enumerable.Range(0, onDisable ? 3 : 1)
            .Select(i => new GenericParam { Index = i, Position = i, Name = "T" + i, OwnerType = definition }).ToArray();
        definition.Sig = Model.Sigs.TypeDef(definition);
        TypeSig integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        if (!onDisable) return Model.Sigs.GenericInst(definition, [integer]);
        var rect = new TypeDef { Index = 3, Namespace = "UnityEngine", Name = "RectTransform",
            Assembly = new AssemblyModel { Name = "UnityEngine.CoreModule" } };
        rect.Sig = Model.Sigs.TypeDef(rect);
        return Model.Sigs.GenericInst(definition, [integer, Model.Sigs.Primitive(Il2CppTypeEnum.Boolean), rect.Sig]);
    }

    private Node Parameter(int register)
    {
        Node node = Function.NewNode(Op.Param, VT.I64, null); node.Imm = register; Function.Params[register] = node; return node;
    }
    private Node Constant(long value, VT type = VT.I64) { Node n = Add(Op.Const, type); n.Imm = value; return n; }
    private Node Add(Op op, VT type, params Node[] inputs)
    {
        Node n = Function.NewNode(op, type, Block, inputs); n.Addr = 0x1000 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(n); return n;
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
    private static Il2CppModel EmptyModel()
    {
        var image = new EmptyImage();
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        var metadata = typeof(MetadataFile).GetConstructor(flags, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(flags, null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
    }
    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}

// Local fixture stand-in, never a replacement for the game's UnityEngine assembly.
namespace UnityEngine { public sealed class RectTransform { } }
