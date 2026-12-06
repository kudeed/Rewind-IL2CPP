using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

internal static partial class FrameReceiverInterfaceCases
{
    private const ulong ClassFlagSlot = 0x6400, ClassSlowHelper = 0x7800;
    private sealed record ClassFlagCase(CopiedCase Copy, ClassFlagImage Image, Node Branch, Node Flag,
        Node SlotAddress, Node SlotLoad, Node Klass, Node Slow, MethodDef MetadataMethod, TypeDef MetadataOwner);

    internal static void RunClassInitializationProvenance()
    {
        int before = Program.Checks, positive = 0, negative = 0;
        foreach (var variant in new[]
        {
            (Reverse: false, Bias: 0, Register: 8, Swap: false, Tbz: false, Kind: "method"),
            (Reverse: true, Bias: -64, Register: 20, Swap: true, Tbz: false, Kind: "method"),
            (Reverse: false, Bias: -128, Register: 11, Swap: false, Tbz: true, Kind: "method"),
            (Reverse: true, Bias: 0, Register: 19, Swap: true, Tbz: true, Kind: "generic-method"),
            (Reverse: false, Bias: -64, Register: 10, Swap: true, Tbz: false, Kind: "type"),
            (Reverse: true, Bias: -128, Register: 17, Swap: false, Tbz: true, Kind: "generic-type"),
        })
        {
            ClassFlagCase c = ClassFlag(variant.Reverse, variant.Bias, variant.Register, variant.Swap, variant.Tbz, variant.Kind);
            var (normalization, builder, body) = BuildClassFlag(c);
            Program.Check(ClassProofCount(normalization) == 2,
                variant + ": full Normalizer capture remains current after DCE and an independent CFG addition");
            HBranch branch = ClassBranch(c, body);
            HOpaque unknown = ClassLeaf(branch);
            Program.Check(ClassProofCount(normalization) == 2 && c.Slow.Dead &&
                c.Branch.Op == Op.Branch && c.Flag.Op == Op.Load && !c.Flag.Dead,
                variant + ": capture precedes old helper removal; the original read and branch remain");
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 &&
                Program.Expressions(body).OfType<HCall>().Any(x => ReferenceEquals(x.Method, c.Copy.Original.F.Invoke)),
                variant + ": Normalizer -> HirBuilder -> copied Current retains an actual typed invocation");
            // This ordinary pure insertion must not invalidate the value certificate.
            HBlock owner = body.Blocks.Single(b => b.Statements.Contains(branch));
            owner.Statements.Insert(owner.Statements.IndexOf(branch), new HEval(new HConst(7L, c.Copy.Original.F.Long)));
            Program.Check(Fold(c.Copy.Original, builder) == 1 && !c.Copy.Copy.Dead && !c.Copy.Reload.Dead &&
                c.Branch.Op == Op.Branch && ReferenceEquals(ClassLeaf(branch), unknown) && unknown.Text == "undefined",
                variant + ": only the interface search folds; the exact unresolved flag value and both paths are retained");
            Program.Check(HirPrinter.Print(body).Contains("__undefined", StringComparison.Ordinal),
                variant + ": this partial proof must not claim a diagnostic-free recovered method");
            positive++;
        }

        foreach (var (name, mutate) in new (string, Action<ClassFlagCase>)[]
        {
            ("wrong-flag-byte", c => c.Flag.In[0].In[1].Imm++),
            ("wrong-flag-width", c => c.Flag.Type = VT.I16),
            ("wrong-mask", c => c.Branch.In[0].In[0].In[1].Imm = 2),
            ("wrong-native-bit", c => c.Image.Word(c.Branch.Addr, c.Image.U32(c.Branch.Addr) | (1u << 19))),
            ("wrong-native-flag-register", c => c.Image.Word(c.Flag.Addr, c.Image.U32(c.Flag.Addr) ^ 1u)),
            ("flag-clobbers-helper-x0", c =>
            {
                c.Image.Word(c.Flag.Addr, c.Image.U32(c.Flag.Addr) & ~31u);
                c.Image.Word(c.Branch.Addr, c.Image.U32(c.Branch.Addr) & ~31u);
            }),
            ("wrong-native-class-register", c => c.Image.Word(c.Klass.Addr, c.Image.U32(c.Klass.Addr) | 1u)),
            ("wrong-helper-register", c => ((CallInfo)c.Slow.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1)),
            ("different-helper-class", c => c.Slow.In[0] = c.Copy.Original.F.ReceiverNode),
            ("other-helper-role", c => c.Copy.Original.F.Analysis.Helpers.Add(ClassSlowHelper,
                new HelperInfo(HelperKind.ClassInit, 1, false, false, "not InitFromCodegenSlow"))),
            ("helper-is-a-jump", c => c.Image.Word(c.Slow.Addr, c.Image.U32(c.Slow.Addr) & ~0x80000000u)),
            ("unbound-usage-token", c => c.Image.Pointer(ClassFlagSlot, c.Image.U64(ClassFlagSlot) + 2)),
            ("foreign-usage-cache", c => Usage(c.Copy.Original.F)[ClassFlagSlot] =
                new MetadataUsage(UsageKind.MethodDef, c.MetadataMethod.Index) { Method = c.Copy.Original.F.Invoke }),
            ("cold-user-call", c =>
            {
                Fixture f = c.Copy.Original.F;
                Node user = f.Insert(c.Copy.Reload, Op.Call, VT.None, f.Function.Params[1]);
                user.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("cold-store", c => c.Copy.Original.F.Insert(c.Copy.Reload, Op.Store, VT.None,
                c.Copy.DestinationAddress, c.Copy.Original.F.ReceiverNode)),
        })
        {
            ClassFlagCase c = ClassFlag(); mutate(c);
            var (normalization, builder, _) = BuildClassFlag(c, expectWitness: false);
            Program.Check(ClassProofCount(normalization) == 0 && builder.TypedInterfaceSearchCollapses.Count == 0,
                name + ": no provenance permission and no copied receiver witness");
            negative++;
        }

        foreach (string mutation in new[] { "same-text-new-opaque", "cloned-branch", "moved-branch",
            "removed-branch", "branch-after-reload", "redirected-branch-edge", "early-return-before-copy", "opaque-operand-call",
            "nearby-user-call", "nearby-throwing-call", "unrelated-undefined", "native-flag-word", "native-helper-body",
            "metadata-token", "metadata-owner", "metadata-assembly", "metadata-outer", "metadata-generic-argument",
            "slot-address-value", "slot-address-add-child", "helper-reclassified", "native-cfg", "native-scope",
            "hir-scope", "hir-edge-scope", "hir-edge-effect", "edge-target-local", "edge-value-local", "edge-value-type",
            "node-address", "predicate-mask", "load-moved-before-call" })
        {
            ClassFlagCase c = ClassFlag(kind: mutation is "metadata-outer" or "metadata-generic-argument" ? "generic-method" : "method",
                addressAdd: mutation == "slot-address-add-child");
            var (_, builder, body) = BuildClassFlag(c);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, mutation + ": starts with the complete live copied witness");
            HBranch branch = ClassBranch(c, body); HOpaque leaf = ClassLeaf(branch);
            HBlock block = body.Blocks.Single(b => b.Statements.Contains(branch));
            Fixture f = c.Copy.Original.F;
            HCall UserCall() => new() { Method = f.Stage, Arguments = [new HConst(0L, f.Long)], Type = f.Long };
            HStmt? added = null;
            switch (mutation)
            {
                case "same-text-new-opaque": ReplaceClassLeaf(branch, leaf, new HOpaque(leaf.Text) { Type = leaf.Type }); break;
                case "cloned-branch": block.Statements[block.Statements.IndexOf(branch)] =
                    new HBranch(branch.Condition, branch.WhenTrue, branch.WhenFalse) { Address = branch.Address }; break;
                case "moved-branch": block.Statements.Remove(branch); block.Statements.Insert(0, branch); break;
                case "removed-branch": block.Statements.Remove(branch); break;
                case "branch-after-reload":
                {
                    var blocks = (Dictionary<Block, HBlock>)typeof(HirBuilder).GetField("_hblock", Fixture.Private)!.GetValue(builder)!;
                    HBlock reload = blocks[c.Copy.ReloadBlock];
                    HAssign read = reload.Statements.OfType<HAssign>().Single(a => a.Address == c.Copy.Reload.Addr);
                    block.Statements.Remove(branch); reload.Statements.Insert(reload.Statements.IndexOf(read) + 1, branch);
                    break;
                }
                case "redirected-branch-edge": branch.WhenTrue = branch.WhenFalse; break;
                case "early-return-before-copy": block.Statements.Insert(0, new HReturn(new HConst(0L, f.Long))); break;
                case "opaque-operand-call": leaf.Operands = [UserCall()]; break;
                case "nearby-user-call": added = new HEval(UserCall()); break;
                case "nearby-throwing-call": added = new HThrow(UserCall()); break;
                case "unrelated-undefined": added = new HEval(new HOpaque("undefined") { Type = leaf.Type }); break;
                case "native-flag-word": c.Image.Word(c.Flag.Addr, c.Image.U32(c.Flag.Addr) ^ 1u); break;
                case "native-helper-body": c.Image.Word(ClassSlowHelper + 4, 0xD503205F); break;
                case "metadata-token": c.Image.Pointer(ClassFlagSlot, c.Image.U64(ClassFlagSlot) + 2); break;
                case "metadata-owner": c.MetadataMethod.DeclaringType = f.Payload; break;
                case "metadata-assembly": c.MetadataOwner.Assembly.Version = new Version(9, 8, 7, 6); break;
                case "metadata-outer": c.MetadataOwner.DeclaringType!.Name += "Changed"; break;
                case "metadata-generic-argument": f.Model.MethodInsts[0].ClassArguments[0] = f.Payload.Sig; break;
                case "slot-address-value": c.SlotAddress.Imm += 8; break;
                case "slot-address-add-child": c.SlotAddress.In[1].Imm += 8; break;
                case "helper-reclassified": f.Analysis.Helpers.Add(ClassSlowHelper,
                    new HelperInfo(HelperKind.ClassInitSlow, 2, false, true, "changed ABI")); break;
                case "native-cfg": c.Branch.Block!.Succs.Reverse(); break;
                case "native-scope": c.Branch.Block!.Scope = -2; break;
                case "hir-scope": block.Scope = -2; break;
                case "hir-edge-scope": branch.WhenTrue.Scope = -2; break;
                case "hir-edge-effect": branch.WhenTrue.Statements.Insert(0, new HEval(UserCall())); break;
                case "edge-target-local":
                case "edge-value-local":
                case "edge-value-type":
                {
                    HAssign copy = branch.WhenTrue.Statements.OfType<HAssign>().First();
                    HLocal local = (HLocal)(mutation == "edge-target-local" ? copy.Target : copy.Value);
                    if (mutation == "edge-value-type") local.Type = f.Long;
                    else local.Variable = body.NewLocal(local.Variable.Type, "foreignEdgeLocal");
                    break;
                }
                case "load-moved-before-call":
                {
                    Block native = c.Flag.Block!;
                    Node earlier = native.Nodes.First(n => n.Op == Op.Call);
                    native.Nodes.Remove(c.Flag); native.Nodes.Insert(native.Nodes.IndexOf(earlier), c.Flag);
                    break;
                }
                case "node-address": c.Flag.Addr += 4; break;
                case "predicate-mask": c.Branch.In[0].In[0].In[1].Imm = 2; break;
            }
            if (added != null) block.Statements.Insert(block.Statements.IndexOf(branch), added);
            if (mutation == "early-return-before-copy")
                Program.Check(ClassFlagCurrent(builder, c.Branch.Block!, branch, leaf),
                    "an intact metadata-value permission does not establish that the copy is still reached in HIR");
            else if (mutation is not ("nearby-user-call" or "nearby-throwing-call" or "unrelated-undefined"))
                Program.Check(!ClassFlagCurrent(builder, c.Branch.Block!,
                    mutation == "cloned-branch" ? block.Statements.OfType<HBranch>().Single(b => b.Address == branch.Address) : branch,
                    mutation == "same-text-new-opaque" ? ClassLeaf(branch) : leaf),
                    mutation + ": the class flag permission itself is stale, including in-place private edge changes");
            string snapshot = f.IrSnapshot();
            Program.Check(Fold(c.Copy.Original, builder) == 0 && f.IrSnapshot() == snapshot &&
                (added == null || block.Statements.Contains(added)),
                mutation + ": changed evidence/effect cannot authorize graph mutation");
            negative++;
        }

        // Both reads in one native block still feed distinct predecessor inputs.
        // Prove the valid variant first, then reorder the same retained HAssign
        // objects without changing any native node, owner, type or textual value.
        foreach (string mutation in new[] { "none", "source-after-copy", "copy-after-reload" })
        {
            CopiedCase c = CreateCopiedPhi(); Fixture f = c.Original.F;
            c.ReloadBlock.Nodes.Remove(c.Reload); c.Reload.Block = c.Prefix;
            c.Prefix.Nodes.Insert(c.Prefix.Nodes.IndexOf(c.Copy) + 1, c.Reload);
            for (int i = 0; i < c.Prefix.Nodes.Count; i++) c.Prefix.Nodes[i].Addr = c.Prefix.Start + (ulong)(4 * i);
            var (builder, body) = Build(c.Original);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                mutation + ": same-block native source/copy/reload begins with a live invocation witness");
            var blocks = (Dictionary<Block, HBlock>)typeof(HirBuilder).GetField("_hblock", Fixture.Private)!.GetValue(builder)!;
            HBlock block = blocks[c.Prefix];
            HAssign source = block.Statements.OfType<HAssign>().Single(a => a.Address == c.Original.Receiver.Addr);
            HAssign copy = block.Statements.OfType<HAssign>().Single(a => a.Address == c.Copy.Addr);
            HAssign reload = block.Statements.OfType<HAssign>().Single(a => a.Address == c.Reload.Addr);
            if (mutation == "source-after-copy")
            { block.Statements.Remove(source); block.Statements.Insert(block.Statements.IndexOf(copy) + 1, source); }
            else if (mutation == "copy-after-reload")
            { block.Statements.Remove(copy); block.Statements.Insert(block.Statements.IndexOf(reload) + 1, copy); }
            else block.Statements.Insert(block.Statements.IndexOf(copy), new HEval(new HConst(7L, f.Long)));
            string unchanged = f.IrSnapshot();
            int folded = Fold(c.Original, builder);
            Program.Check(mutation == "none" ? folded == 1 : folded == 0 && f.IrSnapshot() == unchanged,
                mutation + ": same-block semantic dependency order, not absolute statement positions, controls permission");
            if (mutation == "none") positive++; else negative++;
        }

        // Identical post-normalization text without the pre-removal capture must
        // stay rejected. The old diagnostic fixture remains a negative oracle.
        CopiedCase uncertified = CreateCopiedPhi(); AddPreservedClassFlag(uncertified);
        var unproven = Build(uncertified.Original);
        Program.Check(unproven.Builder.TypedInterfaceSearchCollapses.Count == 0,
            "an already missing class-init helper and matching undefined text are not a certificate"); negative++;
        Console.WriteLine($"CLASS_INIT_FLAG_PROVENANCE_PASS positive={positive} negative={negative} " +
            $"checks={Program.Checks - before} undefined_retained=true model_runs=0 original_recoveries=0; actual_game_hits_not_claimed");
    }

    private static ClassFlagCase ClassFlag(bool reverse = false, int stackBias = 0, int register = 8,
        bool swap = false, bool tbz = false, string kind = "method", bool addressAdd = false)
    {
        var image = new ClassFlagImage();
        CopiedCase c = CreateCopiedPhi(reverse, stackBias, image); Fixture f = c.Original.F;
        f.Host.Methods = [f.Caller, f.Stage];
        MethodDef metadataMethod = f.Stage; TypeDef metadataOwner = f.Host;
        bool generic = kind.StartsWith("generic-", StringComparison.Ordinal), type = kind.EndsWith("type", StringComparison.Ordinal);
        if (generic)
        {
            metadataOwner = f.Pair; metadataOwner.DeclaringType = f.Host;
            metadataMethod = new MethodDef { Index = f.Model.Methods.Length, Name = "MetadataOwner", DeclaringType = metadataOwner,
                Flags = 6 | MethodDef.Static, ReturnType = f.Long, Slot = MethodDef.InvalidSlot };
            f.Model.Methods = [.. f.Model.Methods, metadataMethod]; metadataOwner.Methods = [metadataMethod];
        }
        MetadataUsage usage;
        if (type)
            usage = new MetadataUsage(UsageKind.TypeInfo, 91) { Type = generic ?
                f.Model.Sigs.GenericInst(metadataOwner, [f.Long]) : metadataOwner.Sig };
        else if (generic)
        {
            var instance = new MethodInst { SpecIndex = 0, Method = metadataMethod, ClassArguments = [f.Long] };
            f.Model.MethodInsts = [instance];
            usage = new MetadataUsage(UsageKind.MethodRef, 0) { Method = metadataMethod, MethodInst = instance };
        }
        else usage = new MetadataUsage(UsageKind.MethodDef, metadataMethod.Index) { Method = metadataMethod };
        Usage(f)[ClassFlagSlot] = usage;
        image.Pointer(ClassFlagSlot, ((ulong)usage.Kind << 29) | ((ulong)usage.Index << 1) | 1);
        f.Analysis.Helpers.Add(ClassSlowHelper, new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "fixture exact registered slow role"));

        Block direct = c.Prefix.Succs[0]; f.Function.Blocks.Remove(direct);
        int oldPred = f.Start.Preds.IndexOf(direct); f.Start.Preds[oldPred] = c.Prefix;
        Node branch = c.Prefix.Terminator!;
        ulong slotPc = 0xF080, classPc = slotPc + 4, flagPc = type ? slotPc + 4 : slotPc + 8, branchPc = flagPc + 4;
        ulong coldPc = tbz ? 0xF180UL : branchPc + 4, warmPc = tbz ? branchPc + 4 : coldPc + 8;
        c.Prefix.End = branchPc + 4; c.ReloadBlock.Start = coldPc; c.ReloadBlock.End = coldPc + (tbz ? 12UL : 8UL);
        ulong oldStart = f.Start.Start; f.Start.Start = warmPc;
        foreach (Node node in f.Start.Nodes) node.Addr = warmPc + (node.Addr - oldStart);
        c.Prefix.Succs = tbz ? [c.ReloadBlock, f.Start] : [f.Start, c.ReloadBlock];

        Node slotAddress = f.Insert(branch, Op.Const, VT.I64); slotAddress.Imm = (long)ClassFlagSlot;
        if (addressAdd)
        {
            slotAddress.Imm -= 16;
            Node sixteen = f.Insert(branch, Op.Const, VT.I64); sixteen.Imm = 16;
            slotAddress = f.Insert(branch, Op.Add, VT.I64, slotAddress, sixteen);
        }
        Node slotLoad = f.Insert(branch, Op.Load, VT.I64, slotAddress); slotLoad.Addr = slotPc;
        Node klass = slotLoad;
        if (!type)
        {
            Node at = f.Insert(branch, Op.Const, VT.I64); at.Imm = 32;
            Node address = f.Insert(branch, Op.Add, VT.I64, swap ? [at, slotLoad] : [slotLoad, at]);
            klass = f.Insert(branch, Op.Load, VT.I64, address); klass.Addr = classPc;
        }
        Node flagOffset = f.Insert(branch, Op.Const, VT.I64); flagOffset.Imm = f.Analysis.Klass.Bitflags;
        Node flagAddress = f.Insert(branch, Op.Add, VT.I64, swap ? [flagOffset, klass] : [klass, flagOffset]);
        Node flag = f.Insert(branch, Op.Load, VT.I8, flagAddress); flag.Addr = flagPc;
        Node extended = f.Insert(branch, Op.ZExt, VT.I32, flag); extended.Addr = flagPc;
        Node one = f.Insert(branch, Op.Const, VT.I32); one.Imm = 1;
        Node bit = f.Insert(branch, Op.And, VT.I32, swap ? [one, extended] : [extended, one]);
        Node zero = f.Insert(branch, Op.Const, VT.I32);
        Node test = f.Insert(branch, tbz ? Op.CmpEq : Op.CmpNe, VT.I1, swap ? [zero, bit] : [bit, zero]);
        branch.In = [test]; branch.Addr = branchPc;
        Node slow = f.Insert(c.Reload, Op.Call, VT.None, klass); slow.Addr = coldPc;
        slow.Aux = new CallInfo { Target = ClassSlowHelper, Slots = [new(ArgSlotKind.IntReg, 0)] };
        c.Reload.Addr = coldPc + 4; c.ReloadBlock.Terminator!.Addr = tbz ? coldPc + 8 : coldPc + 4;
        int slotRegister = register == 19 ? 9 : 19;
        image.Word(slotPc, 0xF9400000u | ((uint)(type ? 9 : slotRegister) << 5) | (uint)(type ? 0 : slotRegister));
        if (!type) image.Word(classPc, 0xF9400000u | (4u << 10) | ((uint)slotRegister << 5));
        image.Word(flagPc, 0x39400000u | ((uint)f.Analysis.Klass.Bitflags << 10) | (uint)register);
        image.Word(branchPc, (tbz ? 0x36000000u : 0x37000000u) |
            ((uint)(((long)(tbz ? coldPc : warmPc) - (long)branchPc) / 4) & 0x3FFFu) << 5 | (uint)register);
        image.Word(coldPc, BranchWord(coldPc, ClassSlowHelper, link: true));
        image.Word(coldPc + 4, 0xF94003F3u);
        if (tbz) image.Word(coldPc + 8, BranchWord(coldPc + 8, warmPc, link: false));
        image.Word(f.Dispatch.Addr, 0xD63F0100u);
        for (int i = 0; i < f.Function.Blocks.Count; i++) f.Function.Blocks[i].Id = i;
        return new(c, image, branch, flag, slotAddress, slotLoad, klass, slow, metadataMethod, metadataOwner);
    }

    private static (NormalizeResult Normalization, HirBuilder Builder, HMethod Body) BuildClassFlag(ClassFlagCase c, bool expectWitness = true)
    {
        Fixture f = c.Copy.Original.F;
        var normalizer = new Normalizer(f.Analysis);
        NormalizeResult normalization = normalizer.Run(f.Function);
        // Real post-normalization dead-code cleanup changes absolute positions.
        // A separate unreachable region also must not expire this local proof.
        DeadCode.Run(f.Function);
        normalizer.Cleanup(f.Function);
        var independent = new Block { Id = f.Function.Blocks.Count, Start = 0x102F0, End = 0x10300 };
        f.Add(independent, Op.Return, VT.None, f.Constant(independent, 0)); f.Function.Blocks.Add(independent);
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = normalization });
        // HirCleanup.Run inside Build removes this unreferenced first local and
        // renumbers every surviving local, including the private Phi edge copies.
        HMethod initial = (HMethod)typeof(HirBuilder).GetField("_h", Fixture.Private)!.GetValue(builder)!;
        HVar unusedPrelude = initial.NewLocal(f.Long, "unusedClassFlagPrelude");
        HMethod body = builder.Build();
        if (expectWitness)
            Program.Check(!body.Locals.Contains(unusedPrelude) && body.Locals.Count != 0 && body.Locals[0].Index == 0,
                "real HirCleanup removes the earlier unused local and renumbers retained variables without replacing them");
        if (expectWitness && (builder.TypedInterfaceSearchCollapses.Count == 0 || ClassProofCount(normalization) != 2))
            Console.WriteLine("CLASS_INIT_PROVENANCE_RETAINED_IR " + f.IrSnapshot() + "\n" + HirPrinter.Print(body));
        return (normalization, builder, body);
    }
    private static bool ClassFlagCurrent(HirBuilder builder, Block native, HStmt statement, HOpaque value) =>
        (bool)typeof(HirBuilder).GetMethod("IsClassInitializationValue", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(builder, [native, statement, value])!;
    private static int ClassProofCount(NormalizeResult result) =>
        ((IDictionary)typeof(NormalizeResult).GetField("ClassInitializationFlags", BindingFlags.Instance | BindingFlags.NonPublic)!
            .GetValue(result)!).Count;
    private static HBranch ClassBranch(ClassFlagCase c, HMethod body) => body.Blocks.SelectMany(b => b.Statements)
        .OfType<HBranch>().Single(b => b.Address == c.Branch.Addr);
    private static HOpaque ClassLeaf(HBranch branch)
    {
        var leaves = new List<HOpaque>(); FinallyFolding.Visit(branch, e => { if (e is HOpaque o) leaves.Add(o); });
        return leaves.Single();
    }
    private static void ReplaceClassLeaf(HBranch branch, HOpaque original, HOpaque replacement)
    {
        HExpr Change(HExpr e)
        {
            if (ReferenceEquals(e, original)) return replacement;
            switch (e)
            {
                case HBinary b: b.Left = Change(b.Left); b.Right = Change(b.Right); break;
                case HCompare c: c.Left = Change(c.Left); c.Right = Change(c.Right); break;
                case HConv c: c.Operand = Change(c.Operand); break;
            }
            return e;
        }
        branch.Condition = Change(branch.Condition);
    }
    private static uint BranchWord(ulong pc, ulong target, bool link) => (link ? 0x94000000u : 0x14000000u) |
        ((uint)(((long)target - (long)pc) / 4) & 0x03FFFFFFu);
    private sealed class ClassFlagImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal ClassFlagImage()
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            Memory = new byte[0x12000];
            Sections.Add(new(".data", 0x6000, 0x1000, SectionFlags.Read | SectionFlags.Write));
            Sections.Add(new(".text", 0x7000, 0xA000, SectionFlags.Read | SectionFlags.Execute));
            FunctionTable.Add(new(ClassSlowHelper, ClassSlowHelper + 44, 0));
            // This fixture supplies the same registered helper role as the real
            // runtime recognizer. It tests provenance/freshness, not recognition
            // of this synthetic body or any claim that ClassInitSlow cannot raise.
            for (ulong at = ClassSlowHelper; at < ClassSlowHelper + 44; at += 4) Word(at, 0xD503201F);
        }
        internal void Word(ulong pc, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)pc, 4), value);
        internal void Pointer(ulong pc, ulong value) => BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan((int)pc, 8), value);
    }
}
