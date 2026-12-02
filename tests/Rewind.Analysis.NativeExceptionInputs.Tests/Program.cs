using System.Reflection;
using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Binary;

internal static class Program
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int assertions;
    private static void Check(bool value, string message)
    {
        assertions++;
        if (!value) throw new InvalidOperationException(message);
    }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x100];
            Sections.Add(new ImageSection(".text", 0x1000, 0x100, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Word(uint word) => BitConverter.GetBytes(word).CopyTo(Memory, 0);
    }
    private sealed class Scene
    {
        public readonly Function Fn = new() { Address = 0x1000, End = 0x1010, Regs = RegisterModel.Arm64 };
        public readonly Block Body = new() { Start = 0x1000 };
        public readonly Image Image = new();
        public readonly A64Lifter Lifter;
        public readonly Dictionary<Block, A64Block> Raw;
        public readonly ItaniumExceptionTable Table = new() { CallSites = [new(0x1000, 0x1004, 0x100c, 1, 1)] };
        public readonly Node Call;
        public Scene()
        {
            Fn.Blocks.Add(Body); Fn.TryRegions.Add(new TryRegionInfo { Index = 0, Funclet = 0x100c });
            Image.Word(0x94000400); // bl 0x2000
            Raw = new() { [Body] = new A64Block { Start = 0x1000 } };
            Raw[Body].Instructions.Add(A64Decoder.Decode(0x94000400, 0x1000));
            Call = Fn.NewNode(Op.Call, VT.None, Body); Call.Addr = 0x1000;
            Call.Aux = new CallInfo { Target = 0x2000 }; Body.Nodes.Add(Call);
            Lifter = (A64Lifter)RuntimeHelpers.GetUninitializedObject(typeof(A64Lifter));
            typeof(A64Lifter).GetField("_fn", Hidden)!.SetValue(Lifter, Fn);
            typeof(A64Lifter).GetField("_image", Hidden)!.SetValue(Lifter, Image);
        }
        public object? Proof() => typeof(A64Lifter).GetMethod("ExceptionInputs", Hidden)!
            .Invoke(Lifter, [Table, Raw, (Func<ulong, int>)(_ => 0)]);
        public object Bound()
        {
            object proof = Proof() ?? throw new InvalidOperationException("Native proof missing");
            proof.GetType().GetMethod("Bind", Hidden)!.Invoke(proof, [Fn]); return proof;
        }
        public bool Handler(object proof, Node node, int expected)
        {
            object[] args = [Fn, node, -1];
            return (bool)proof.GetType().GetMethod("TryHandler", Hidden)!.Invoke(proof, args)! && (int)args[2] == expected;
        }
        public bool Reaches(object proof, Node node, int region) =>
            (bool)proof.GetType().GetMethod("MayReachHandler", Hidden)!.Invoke(proof, [Fn, node, region])!;
    }
    private static void Identity()
    {
        var s = new Scene(); object proof = s.Bound();
        Check(s.Handler(proof, s.Call, 0), "Exact original direct call binds");
        Node clone = s.Fn.NewNode(Op.Call, VT.None, s.Body); clone.Addr = s.Call.Addr; clone.Aux = s.Call.Aux;
        s.Body.Nodes.Add(clone);
        Check(!s.Handler(proof, clone, 0) && s.Reaches(proof, clone, 0), "Same-PC clone cannot borrow proof");
        s.Call.Dead = true;
        Check(!s.Handler(proof, s.Call, 0), "Deleted call has no surviving identity"); s.Call.Dead = false;
        s.Body.Nodes.Remove(s.Call);
        Check(!s.Handler(proof, s.Call, 0), "Detached call cannot borrow proof"); s.Body.Nodes.Add(s.Call);
        ((CallInfo)s.Call.Aux!).Target = 0x3000;
        Check(!s.Handler(proof, s.Call, 0), "Changed direct target invalidates proof");
        ((CallInfo)s.Call.Aux!).Target = 0x2000;
        s.Fn.TryRegions[0].Outer = 0;
        Check(!s.Handler(proof, s.Call, 0), "Changed region ancestry invalidates snapshot");
        s.Fn.TryRegions[0].Outer = -1; s.Fn.Problems.Add("incomplete lifting");
        Check(!s.Handler(proof, s.Call, 0), "Incomplete body is not exception evidence");
    }
    private static void NativeBoundaries()
    {
        Action<Scene>[] rejected = [
            s => s.Image.Word(0xd503201f),
            s => s.Fn.End = 0x1002,
            s => s.Table.CallSites.Add(new(0x1000, 0x1004, 0x100c, 1, 1)),
            s => s.Table.CallSites[0] = new(0x1001, 0x1004, 0x100c, 1, 1),
            s => s.Table.CallSites[0] = new(0x1000, 0x1003, 0x100c, 1, 1),
            s => s.Table.CallSites[0] = new(0x1000, 0x1004, 0x100c, 0),
            s => s.Fn.Problems.Add("unsupported native instruction")
        ];
        foreach (var mutate in rejected)
        {
            var s = new Scene(); mutate(s);
            Check(s.Proof() == null, "Mismatched native bytes, extent, or LSDA must not prove an edge");
        }
        var absent = new Scene(); absent.Table.CallSites.Clear();
        object none = absent.Bound();
        Check(absent.Handler(none, absent.Call, -1) && !absent.Reaches(none, absent.Call, 0), "Complete LSDA gap means no local landing pad");
        var indirect = new Scene(); indirect.Image.Word(0xd63f0200);
        indirect.Raw[indirect.Body].Instructions[0] = A64Decoder.Decode(0xd63f0200, 0x1000);
        indirect.Call.Aux = new CallInfo { Indirect = true };
        Check(indirect.Handler(indirect.Bound(), indirect.Call, 0), "Original BLR call binds");
        var nested = new Scene(); nested.Fn.TryRegions.Add(new TryRegionInfo { Index = 1 });
        nested.Fn.TryRegions[0].Outer = 2;
        object nestedProof = nested.Bound();
        Check(nested.Handler(nestedProof, nested.Call, 0) && nested.Reaches(nestedProof, nested.Call, 1),
            "Nearest catch identity preserves propagation to outer protected region");
    }
    private static void Parking()
    {
        var s = new Scene(); var gate = new Block(); var handler = new Block { Scope = 1 };
        s.Fn.Blocks.Insert(0, gate); s.Fn.Blocks.Add(handler); s.Body.Scope = 0;
        gate.Succs = [handler, s.Body]; handler.Preds = [gate]; s.Body.Preds = [gate];
        Node condition = s.Fn.NewNode(Op.Idiom, VT.I1, gate); condition.Imm = (long)IdiomKind.TryEntry; condition.Aux = 0;
        gate.Nodes = [condition, s.Fn.NewNode(Op.Branch, VT.None, gate, condition)];
        Node sp = s.Fn.NewNode(Op.Param, VT.I64, null), reference = s.Fn.NewNode(Op.Param, VT.I64, null);
        s.Fn.Params[s.Fn.Regs.StackPointer] = sp; s.Fn.Params[0] = reference;
        Node offset = s.Fn.NewNode(Op.Const, VT.I64, null); offset.Imm = -32;
        Node slot = s.Fn.NewNode(Op.Add, VT.I64, s.Body, sp, offset);
        Node park = s.Fn.NewNode(Op.Store, VT.None, s.Body, slot, reference);
        s.Body.Nodes = [slot, park, s.Call, s.Fn.NewNode(Op.Return, VT.None, s.Body)];
        Node handlerSlot = s.Fn.NewNode(Op.Add, VT.I64, handler, sp, offset);
        Node load = s.Fn.NewNode(Op.Load, VT.I64, handler, handlerSlot);
        Node use = s.Fn.NewNode(Op.Return, VT.None, handler, load); handler.Nodes = [handlerSlot, load, use];
        object proof = s.Bound();
        typeof(Function).GetProperty("ExceptionInputs", Hidden)!.SetValue(s.Fn, proof);
        var sigs = new SigFactory();
        var abi = new MethodAbi { Params = [new AbiParam(ParamRole.Argument, 0,
            sigs.ByRef(sigs.Primitive(Il2CppTypeEnum.I4)), PassKind.Integer, 0, false, 8)] };
        // This path consumes the bound native proof; no model lookup is needed for a
        // call with no stack inputs. Exercise the exact helper invoked by Lift.
        var pipeline = (MethodPipeline)RuntimeHelpers.GetUninitializedObject(typeof(MethodPipeline));
        Check((bool)typeof(MethodPipeline).GetMethod("ResolveEarlyReferenceParks", Hidden)!
            .Invoke(pipeline, [s.Fn, abi])!, "Original native call edge feeds production pipeline parking analysis");
        Check(load.Dead && park.Dead && use.In[0] == reference, "Handler reload preserves exact incoming reference");
    }
    private static void Main()
    {
        Identity(); NativeBoundaries(); Parking();
        Console.WriteLine($"NATIVE_EXCEPTION_INPUTS_PASS assertions={assertions} native-bytes identity LSDA ancestry parking");
    }
}
