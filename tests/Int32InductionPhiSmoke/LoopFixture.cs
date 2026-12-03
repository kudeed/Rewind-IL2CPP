using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class LoopFixture
{
    internal readonly CounterImage Image = new();
    internal readonly Fixture F;
    internal readonly Block Preheader, Latch, Exit;
    internal readonly Node Zero, One, Phi, Step, Physical;
    internal readonly ulong SeedPc;
    internal bool Settled, FirstCounterRefinement;
    internal HMethod FirstBody = null!;
    internal int BuildRounds;
    internal HirBuilder LastBuilder = null!;
    private static readonly Type ProofType = typeof(HirBuilder).Assembly.GetType(
        "Rewind.Analysis.Recover.Int32InductionPhiProof", throwOnError: true)!;
    private static readonly MethodInfo CreateMethod = ProofType.GetMethod("Create", BindingFlags.Static | BindingFlags.NonPublic)!;
    private static readonly MethodInfo CurrentMethod = ProofType.GetMethod("IsCurrent", BindingFlags.Instance | BindingFlags.NonPublic)!;

    internal LoopFixture(bool reverse = false, bool movz = false, int counter = 25)
    {
        F = new Fixture(Result.Void, image: Image);
        F.Caller.Parameters[0].Type = F.Interface.Sig;
        F.Invoke.Parameters[0].Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        Preheader = new Block { Start = 0xFF80, End = 0x10000 };
        Latch = new Block { Start = 0x10300, End = 0x10308 };
        Exit = new Block { Start = 0x10308, End = 0x10310 };
        F.Function.Blocks.Insert(0, Preheader); F.Function.Blocks.AddRange([Latch, Exit]);
        for (int i = 0; i < F.Function.Blocks.Count; i++) F.Function.Blocks[i].Id = i;
        F.Function.Address = F.Caller.Address = Preheader.Start; F.Function.End = Exit.End;
        F.Model.MethodsByAddress[F.Caller.Address] = [F.Caller];
        Zero = F.Function.NewNode(Op.Const, VT.I32, null); Zero.Imm = 0;
        One = F.Function.NewNode(Op.Const, VT.I32, null); One.Imm = 1;
        Phi = F.Function.NewNode(Op.Phi, VT.I32, F.Start); F.Start.Phis.Add(Phi);
        Step = F.Add(Latch, Op.Add, VT.I32, Phi, One);
        F.Add(Latch, Op.Jump, VT.None);
        F.Add(Preheader, Op.Jump, VT.None).Addr = Preheader.End - 4;
        Link(Preheader, F.Start); Link(Latch, F.Start);
        Phi.In = [Zero, Step];
        if (reverse) { F.Start.Preds.Reverse(); Phi.In = [Step, Zero]; }
        Node returned = F.Join.Terminator!;
        Node answer = returned.In[0];
        Node two = F.Function.NewNode(Op.Const, VT.I32, null); two.Imm = 2;
        Node condition = F.Insert(returned, Op.CmpLtS, VT.I1, Phi, two);
        returned.Op = Op.Branch; returned.In = [condition]; Link(F.Join, Latch); Link(F.Join, Exit);
        F.Add(Exit, Op.Return, VT.None, answer);
        F.Dispatch.Addr = F.Join.Start + 0x50;
        F.First.Addr = F.Second.Addr = F.Dispatch.Addr;
        Physical = F.Insert(F.Dispatch, Op.ZExt, VT.I64, Phi); Physical.Addr = F.Dispatch.Addr - 4;
        F.Dispatch.In[2] = Physical;
        SeedPc = Preheader.End - 12;
        Image.Put(SeedPc, (movz ? 0x52800000u : 0x2A1F03E0u) | (uint)counter);
        Image.Put(Physical.Addr, 0x2A0003E1u | (uint)(counter << 16));
        Image.Put(Step.Addr, 0x11000400u | (uint)(counter << 5) | (uint)counter);
        Image.Put(Step.Addr + 4, CounterImage.Branch(Step.Addr + 4, F.Start.Start));
        Image.Put(F.Dispatch.Addr, 0xD63F0100u);
    }

    internal object? Proof() => CreateMethod.Invoke(null, [F.Function, F.Caller, Image, F.Dispatch, Physical, Phi]);
    internal static bool Current(object proof) => (bool)CurrentMethod.Invoke(proof, null)!;
    internal string Snapshot() => F.IrSnapshot() + ";addr=" + string.Join(',', F.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
        .Select(n => n.Id + "@" + n.Addr)) + ";native=" + Convert.ToHexString(SHA256.HashData(Image.Bytes));
    internal HMethod Build()
    {
        var lifted = new LiftedMethod { Method = F.Caller, Function = F.Function,
            Abi = F.Analysis.Abi.For(F.Caller, [], []), Normalization = new NormalizeResult() };
        var builder = new HirBuilder(F.Analysis, lifted);
        HMethod body = builder.Build(); FirstBody = body; BuildRounds = 1;
        FirstCounterRefinement = builder.PhiTypesRefined && builder.PhiTypes.TryGetValue(Phi, out TypeSig? requested) &&
            ReferenceEquals(requested, F.Model.Sigs.Primitive(Il2CppTypeEnum.I4));
        while (BuildRounds < 4 && (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined))
        {
            builder = new HirBuilder(F.Analysis, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
            body = builder.Build(); BuildRounds++;
        }
        LastBuilder = builder;
        Settled = !builder.PhiTypesRefined && !builder.FrameTypesRefined && !builder.DispatchRefined;
        return body;
    }
    internal HVar Variable => ((Dictionary<Node, HVar>)typeof(HirBuilder).GetField("_phiVar", Fixture.Private)!
        .GetValue(LastBuilder)!)[Phi];
    internal HExpr Meaning
    {
        get
        {
            var values = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(LastBuilder)!;
            object meaning = values[Phi]!;
            return (HExpr)meaning.GetType().GetField("Expr")!.GetValue(meaning)!;
        }
    }
    internal bool ArgumentAccepted(TypeSig? expected = null)
    {
        // Invoke the normal building-only seam on the already recovered graph to test
        // that a later mutable HIR annotation cannot stand in for this proof.
        var building = typeof(HirBuilder).GetField("_building", Fixture.Private)!;
        var node = typeof(HirBuilder).GetField("_node", Fixture.Private)!;
        object? oldBuilding = building.GetValue(LastBuilder), oldNode = node.GetValue(LastBuilder);
        try
        {
            building.SetValue(LastBuilder, true); node.SetValue(LastBuilder, F.Dispatch);
            return (bool)typeof(HirBuilder).GetMethod("Int32InductionDispatchArgument", Fixture.Private)!
                .Invoke(LastBuilder, [Physical, Phi, expected ?? F.Model.Sigs.Primitive(Il2CppTypeEnum.I4)])!;
        }
        finally { building.SetValue(LastBuilder, oldBuilding); node.SetValue(LastBuilder, oldNode); }
    }
    internal static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
}

internal sealed class CounterImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal byte[] Bytes => Memory;
    internal CounterImage()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = 0xF000; Memory = new byte[0x3000];
        for (int at = 0; at < Memory.Length; at += 4) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(at), 0xD503201Fu);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
    internal void Put(ulong pc, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(pc - MemoryBase))), word);
    internal void WrongArchitecture() => Arch = CpuArch.X64;
    internal static uint Branch(ulong pc, ulong target) => 0x14000000u | ((uint)(((long)target - (long)pc) / 4) & 0x03FFFFFFu);
}
