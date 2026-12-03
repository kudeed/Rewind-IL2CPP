using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class ChoiceFixture
{
    internal readonly ChoiceImage Image = new();
    internal readonly Fixture F;
    internal readonly Block Entry, ZeroArm, OneArm;
    internal readonly Node Zero, One, Phi, Physical, Condition;
    internal readonly MethodDef After;
    internal bool Settled, FirstRefinement;
    internal HMethod FirstBody = null!;
    internal HirBuilder LastBuilder = null!;
    internal int BuildRounds;
    private static readonly MethodInfo Origin = typeof(HirBuilder).Assembly.GetType(
        "Rewind.Analysis.Recover.BooleanChoiceDispatchArgumentProof", true)!
        .GetMethod("Origin", BindingFlags.Static | BindingFlags.NonPublic)!;

    internal ChoiceFixture(bool reverse = false, bool movz = false, int counter = 19)
    {
        F = new Fixture(Result.Void, image: Image);
        F.Caller.Parameters[0].Type = F.Interface.Sig;
        F.Invoke.Parameters[0].Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        // Put the miss block after the loop latch, so both native conditional
        // fallthroughs correspond to the real fixture CFG rather than NOP padding.
        foreach ((Block block, long delta) in new[] { (F.Fast, 0x80L), (F.Slow, -0x80L) })
        {
            block.Start = (ulong)((long)block.Start + delta); block.End = (ulong)((long)block.End + delta);
            foreach (Node node in block.Nodes) if (node.Addr != 0) node.Addr = (ulong)((long)node.Addr + delta);
        }
        Entry = new Block { Start = 0xFFE0, End = 0xFFF0 };
        ZeroArm = new Block { Start = 0xFFF0, End = 0xFFF8 };
        OneArm = new Block { Start = 0xFFFC, End = 0x10000 };
        F.Function.Blocks.InsertRange(0, [Entry, ZeroArm, OneArm]);
        for (int i = 0; i < F.Function.Blocks.Count; i++) F.Function.Blocks[i].Id = i;
        F.Function.Address = F.Caller.Address = Entry.Start;
        F.Model.MethodsByAddress[F.Caller.Address] = [F.Caller];
        Zero = F.Function.NewNode(Op.Const, VT.I32, null); Zero.Imm = 0;
        One = F.Function.NewNode(Op.Const, VT.I32, null); One.Imm = 1;
        Node zero64 = F.Function.NewNode(Op.Const, VT.I64, null);
        Condition = F.Add(Entry, Op.CmpLtS, VT.I1, F.Function.Params[1], zero64);
        F.Add(Entry, Op.Branch, VT.None, Condition);
        Link(Entry, OneArm); Link(Entry, ZeroArm);
        F.Add(ZeroArm, Op.Jump, VT.None).Addr = ZeroArm.Start + 4;
        F.Add(OneArm, Op.Jump, VT.None).Addr = OneArm.Start;
        Link(ZeroArm, F.Start); Link(OneArm, F.Start);
        Phi = F.Function.NewNode(Op.Phi, VT.I32, F.Start, Zero, One); F.Start.Phis.Add(Phi);
        if (reverse) { F.Start.Preds.Reverse(); Phi.In = [One, Zero]; }
        F.Dispatch.Addr = F.Join.Start + 0x50;
        F.First.Addr = F.Second.Addr = F.Dispatch.Addr;
        Physical = F.Insert(F.Dispatch, Op.ZExt, VT.I64, Phi); Physical.Addr = F.Dispatch.Addr - 4;
        F.Dispatch.In[2] = Physical;
        Image.Put(Entry.Start, 0xF100003Fu); // CMP X1,#0: same signed choice as the MIR branch
        Image.Put(Entry.End - 4, (ChoiceImage.Conditional(Entry.End - 4, OneArm.Start) & ~15u) | 11u); // B.LT
        Image.Put(ZeroArm.End, 0xD65F03C0u); // unreachable alignment word cannot fall through into the one seed
        Image.Put(ZeroArm.Start, (movz ? 0x52800000u : 0x2A1F03E0u) | (uint)counter);
        Image.Put(ZeroArm.Start + 4, ChoiceImage.Branch(ZeroArm.Start + 4, F.Start.Start));
        Image.Put(OneArm.Start, 0x52800020u | (uint)counter);
        Image.Put(Physical.Addr, 0x2A0003E1u | (uint)(counter << 16));
        Image.Put(F.Dispatch.Addr, 0xD63F0100u);
        Image.Put(F.Start.End - 4, ChoiceImage.Conditional(F.Start.End - 4, F.Slow.Start));
        Image.Put(F.Header.End - 4, ChoiceImage.Conditional(F.Header.End - 4, F.Fast.Start));
        Image.Put(F.Latch.End - 4, ChoiceImage.Conditional(F.Latch.End - 4, F.Header.Start));
        foreach (Block block in new[] { F.Fast, F.Slow })
            Image.Put(block.End - 4, ChoiceImage.Branch(block.End - 4, block.Succs.Single().Start));
        After = new MethodDef { Index = F.Model.Methods.Length, Name = "After", DeclaringType = F.Host,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, Address = 0x7100,
            ReturnType = F.Long, Parameters = [new() { Position = 0, Name = "value", Type = F.Long }] };
        F.Model.Methods = [.. F.Model.Methods, After]; F.Model.MethodsByAddress[After.Address] = [After];
        Node returned = F.Join.Terminator!;
        Node after = F.Insert(returned, Op.Call, VT.None, returned.In[0]);
        after.Addr = F.Dispatch.Addr + 4;
        after.Aux = new CallInfo { Target = After.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node result = F.Insert(returned, Op.Proj, VT.I64, after); result.Imm = CallResult.IntReturn;
        result.Addr = after.Addr; returned.In = [result];
    }

    internal bool Proven() => ReferenceEquals(Origin.Invoke(null, [F.Function, F.Caller, Image, F.Analysis.Helpers, F.Dispatch, Physical]), Phi);
    internal string Snapshot() => F.IrSnapshot() + ";native=" + Convert.ToHexString(SHA256.HashData(Image.Bytes));
    internal HMethod Build()
    {
        var lifted = new LiftedMethod { Method = F.Caller, Function = F.Function,
            Abi = F.Analysis.Abi.For(F.Caller, [], []), Normalization = new NormalizeResult() };
        var builder = new HirBuilder(F.Analysis, lifted);
        HMethod body = builder.Build(); FirstBody = body; BuildRounds = 1;
        FirstRefinement = builder.PhiTypesRefined && builder.PhiTypes.TryGetValue(Phi, out TypeSig? requested) &&
            ReferenceEquals(requested, F.Model.Sigs.Primitive(Il2CppTypeEnum.I4));
        while (BuildRounds < 4 && (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined))
        {
            builder = new HirBuilder(F.Analysis, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
            body = builder.Build(); BuildRounds++;
        }
        LastBuilder = builder; Settled = !builder.PhiTypesRefined && !builder.FrameTypesRefined && !builder.DispatchRefined;
        return body;
    }
    internal HMethod Complete()
    {
        HMethod before = Build();
        // This independent test assembly uses the original private API through
        // reflection; production visibility and friend assemblies remain unchanged.
        object captures = typeof(HirBuilder).GetProperty("TypedInterfaceSearchCollapses", Fixture.Private)!.GetValue(LastBuilder)!;
        Program.Check(Settled && ((System.Collections.IEnumerable)captures).Cast<object>().Count() == 1,
            "canonical choice gives a complete successful invocation witness: " + string.Join("; ", before.Problems));
        MethodInfo fold = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.TypedInterfaceSearchCollapse", true)!
            .GetMethod("Fold", BindingFlags.Static | BindingFlags.NonPublic)!;
        Delegate kind = Delegate.CreateDelegate(fold.GetParameters()[3].ParameterType, F.Analysis.Helpers,
            F.Analysis.Helpers.GetType().GetMethod("KindAt", BindingFlags.Instance | BindingFlags.Public)!);
        int folded = (int)fold.Invoke(null, [F.Function, captures, F.Analysis.Klass, kind, null])!;
        Program.Check(folded == 1, "production folds the proved original lookup");
        DeadCode.Run(F.Function);
        HMethod body = F.Build();
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(), "complete rebuilt body has no placeholder: " + string.Join("; ", body.Problems));
        return body;
    }
    internal HVar Variable => ((Dictionary<Node, HVar>)typeof(HirBuilder).GetField("_phiVar", Fixture.Private)!.GetValue(LastBuilder)!)[Phi];
    internal HExpr Meaning
    {
        get
        {
            var values = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(LastBuilder)!;
            object value = values[Phi]!;
            return (HExpr)value.GetType().GetField("Expr")!.GetValue(value)!;
        }
    }
    internal bool Accepted(TypeSig? expected = null)
    {
        var building = typeof(HirBuilder).GetField("_building", Fixture.Private)!;
        var node = typeof(HirBuilder).GetField("_node", Fixture.Private)!;
        object? oldBuilding = building.GetValue(LastBuilder), oldNode = node.GetValue(LastBuilder);
        try
        {
            building.SetValue(LastBuilder, true); node.SetValue(LastBuilder, F.Dispatch);
            return (bool)typeof(HirBuilder).GetMethod("BooleanChoiceDispatchArgument", Fixture.Private)!
                .Invoke(LastBuilder, [Physical, expected ?? F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)])!;
        }
        finally { building.SetValue(LastBuilder, oldBuilding); node.SetValue(LastBuilder, oldNode); }
    }
    internal void PhysicalMeaning(HExpr expression)
    {
        var values = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(LastBuilder)!;
        Type meaningType = values[Phi]!.GetType();
        values[Physical] = Activator.CreateInstance(meaningType, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic,
            binder: null, args: [expression], culture: null)!;
    }
    internal void MaterializePhysical() => ((HashSet<Node>)typeof(HirBuilder).GetField("_materialize", Fixture.Private)!
        .GetValue(LastBuilder)!).Add(Physical);
    internal static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
}

internal sealed class ChoiceImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal byte[] Bytes => Memory;
    internal ChoiceImage()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = 0xF000; Memory = new byte[0x3000];
        for (int at = 0; at < Memory.Length; at += 4) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(at), 0xD503201Fu);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
    internal void Put(ulong pc, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(pc - MemoryBase))), word);
    internal void WrongArchitecture() => Arch = CpuArch.X64;
    internal static uint Conditional(ulong pc, ulong target) => 0x54000001u | ((uint)(((long)target - (long)pc) / 4) & 0x7FFFFu) << 5;
    internal static uint Branch(ulong pc, ulong target) => 0x14000000u | ((uint)(((long)target - (long)pc) / 4) & 0x03FFFFFFu);
}
