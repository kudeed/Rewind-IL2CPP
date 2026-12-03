using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class SelectStringSourceCases
{
    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); checks++; }
        foreach (bool inverse in new[] { false, true })
        {
            var f = new SelectStringProofFixture(inverse);
            Node[] nodes = f.Old.Block.Nodes.ToArray(); HStmt[] statements = f.Old.Hir.Statements.ToArray();
            Check(f.Witness?.SelectStringSource != null && f.Match(), "retained field test chooses two original string literals");
            Check(nodes.SequenceEqual(f.Old.Block.Nodes) && statements.SequenceEqual(f.Old.Hir.Statements) &&
                ReferenceEquals(f.Old.Assignment.Value, f.Value) && ReferenceEquals(f.Old.Store.In[1], f.Native),
                "the condition, reads, select and assignment are unchanged"); positive++;
        }
        void Reject(string label, Action<SelectStringProofFixture> mutation, bool captureAgain = false)
        {
            var f = new SelectStringProofFixture(); Check(f.Match(), "negative fixture starts proved");
            mutation(f); if (captureAgain) f.Record();
            Check(!f.Match(), label); negative++;
        }
        Reject("missing model cannot authorize a new source shape", f => f.HaveModel = false, true);
        Reject("missing semantic binding", f => f.HaveSemantic = false, true);
        Reject("unmapped literal", f => f.Semantics.Remove(f.Yes));
        Reject("literal now has another metadata string", f => f.Semantics[f.Yes] = new HConst("different", f.String));
        Reject("literal native slot changed", f => f.Yes.Imm += 16);
        Reject("literal integer is not a metadata string", f => f.Yes.Op = Op.Const, true);
        Reject("null arm stays outside this string-only extension", f => f.Left.Value = null, true);
        Reject("source-producing call arm is not newly allowed", f =>
            f.Value.WhenTrue = new HCall { Type = f.String }, true);
        Reject("literal value was edited after capture", f => f.Left.Value = "other");
        Reject("literal annotation changed", f => f.Left.Type = f.Old.Object);
        Reject("select annotation changed", f => f.Value.Type = f.Old.Object);
        Reject("select arm identity replaced", f => f.Value.WhenFalse = new HConst("PlayBest", f.String));
        Reject("native arms exchanged", f => (f.Native.In[1], f.Native.In[2]) = (f.Native.In[2], f.Native.In[1]));
        Reject("native condition changed", f => f.Test.Op = Op.CmpNe);
        Reject("truth test against nonzero is not the original Boolean test", f => f.Test.In[1].Imm = 1, true);
        Reject("native condition width changed", f => f.Test.Type = VT.I32);
        Reject("wrong native byte extension", f => f.Widened.Op = Op.SExt, true);
        Reject("wrong native flag width", f => f.FlagLoad.Type = VT.I32, true);
        Reject("volatile source read remains unsupported", f => f.FlagLoad.Aux = "volatile", true);
        Reject("source native offset changed", f => f.FlagLoad.In[0].In[1].Imm++);
        Reject("reference owner native offset changed", f => f.OwnerLoad.In[0].In[1].Imm += 8);
        Reject("source root native input changed", f => f.OwnerLoad.In[0].In[0] = f.Old.NativeRoot);
        Reject("source root semantic identity changed", f =>
            f.Semantics[f.Original] = new HLocal(new HVar { Type = f.Panel.Sig }) { Type = f.Panel.Sig });
        Reject("source root type changed", f => f.Root.Variable.Type = f.Item.Sig);
        Reject("source root gained address exposure", f => f.Root.Variable.AddressTaken = true);
        Reject("unary operation changed", f => ((HUnary)f.Value.Condition).Op = HUnaryOp.Not);
        Reject("condition detached from its original field", f =>
            ((HUnary)f.Value.Condition).Operand = new HConst(false, f.Boolean));
        Reject("flag field raw offset changed behind cached layout", f => f.Flag.Offset++);
        Reject("flag field raw type changed behind cached layout", f => f.Flag.Type = f.Old.Long);
        Reject("flag field static status changed", f => f.Flag.Attrs |= FieldDef.Static);
        Reject("flag field owner changed", f => f.Flag.DeclaringType = f.Panel);
        Reject("reference owner raw field changed", f => f.Member.Type = f.Old.Object);
        Reject("unselected field raw overlap changed behind cache", f => f.Padding.Offset = f.Flag.Offset);
        Reject("sibling added behind cached layout", f => f.Item.Fields = [.. f.Item.Fields, f.Member]);
        Reject("canonical model field entry replaced", f =>
            f.Old.Data.Model.Fields[f.Flag.Index] = new FieldDef { Index = f.Flag.Index, Type = f.Boolean });
        Reject("canonical model type entry replaced", f =>
            f.Old.Data.Model.Types[f.Item.Index] = new TypeDef { Index = f.Item.Index });
        Reject("field index changed", f => f.Flag.Index++);
        Reject("field token changed", f => f.Flag.Token++);
        Reject("source class changed to interface", f => f.Item.Flags |= 0x20);
        Reject("source owner layout became explicit", f => f.Panel.Flags =
            (f.Panel.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout);
        Reject("source read has no original address", f => f.OwnerLoad.Addr = 0, true);
        Reject("source read removed from its block", f => f.Old.Block.Nodes.Remove(f.OwnerLoad));
        Reject("source select changed block", f => f.Native.Block = f.Old.OtherBlock);
        Reject("source select no longer pointer width", f => f.Native.Type = VT.I32);
        foreach (Op operation in new[] { Op.Call, Op.Load, Op.Store })
            Reject("an intervening native effect cannot be ignored: " + operation, f =>
            {
                var node = new Node { Op = operation, Type = VT.None, Block = f.Old.Block, Addr = 0x100A };
                f.Old.Block.Nodes.Insert(f.Old.Block.Nodes.IndexOf(f.Native), node);
            }, true);
        Reject("effect between retained store and mark", f => f.Old.Insert(new Node { Op = Op.Call }));
        Reject("managed effect follows the assignment", f => f.Old.Hir.Statements.Add(new HEval(new HOpaque("effect"))));
        Reject("managed store removed", f => f.Old.Hir.Statements.Clear());
        Reject("managed source replaced", f => f.Old.Assignment.Value = f.Left);
        Reject("native store replaced", f => f.Old.Store.In[1] = f.Yes);
        Reject("marker targets a different field", f => f.Old.Call.In[0] = f.Old.At(f.Old.NativeRoot, f.Old.Offset + 8));
        Reject("nonvoid tail", f => { f.Old.Call.Op = Op.TailCall; f.Old.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("live physical return " + lane, f => f.Old.Projection(lane, true));
        foreach (bool beforeCapture in new[] { false, true })
        {
            var f = new SelectStringProofFixture();
            GenericInstSig sibling = f.AddGenericSibling();
            f.Record(); Check(f.Match(), "ordinary closed generic sibling is initially valid");
            _ = new LayoutCalculator(f.Old.Data.Model).Of(sibling);
            sibling.Arguments[0] = f.Old.Object;
            if (beforeCapture) f.Record();
            Check(!f.Match(), beforeCapture ? "shared intern corruption before capture" :
                "in-place generic argument mutation after capture"); negative++;
        }
        var full = SelectStringGraphCases.Run(Check);
        Console.WriteLine($"SELECT_STRING_STORE_PASS positive={positive} negative={negative} builders={full.Graphs} whole_runtime={full.Runtime} checks={checks}");
    }
}

internal sealed class SelectStringProofFixture
{
    internal readonly ClosedFieldStoreProofFixture Old = new();
    internal readonly TypeSig String, Boolean;
    internal readonly TypeDef Panel, Item;
    internal readonly FieldDef Member, Padding, Flag;
    internal readonly HLocal Root;
    internal readonly HField Owner, Tested;
    internal readonly HConst Left, Right;
    internal readonly HSelect Value;
    internal readonly Node Original, OwnerLoad, FlagLoad, Widened, Test, Native, Yes, No;
    internal readonly Dictionary<Node, HExpr> Semantics = [];
    internal bool HaveModel = true, HaveSemantic = true;
    internal ManagedRetainedReferenceStoreBarrierProof.Witness? Witness;
    internal SelectStringProofFixture(bool inverse = true)
    {
        var model = Old.Data.Model; var sigs = model.Sigs;
        String = sigs.Primitive(Il2CppTypeEnum.String); Boolean = sigs.Primitive(Il2CppTypeEnum.Boolean);
        TypeDef objectDef = model.Types.Single(t => t.ReflectionName == "System.Object");
        Panel = new TypeDef { Index = model.Types.Length, Name = "Panel", Assembly = Old.Data.State.Assembly,
            Flags = 1, BaseType = objectDef.Sig, Sizes = new RawTypeSizes(24, -1, 0, 0) };
        Panel.Sig = sigs.TypeDef(Panel);
        Item = new TypeDef { Index = model.Types.Length + 1, Name = "Reward", Assembly = Panel.Assembly,
            Flags = 1, BaseType = objectDef.Sig, Sizes = new RawTypeSizes(24, -1, 0, 0) };
        Item.Sig = sigs.TypeDef(Item);
        Member = new FieldDef { Index = model.Fields.Length, Token = 0x04000101, Name = "Item", Type = Item.Sig,
            DeclaringType = Panel, Offset = 16, Attrs = 6 };
        Padding = new FieldDef { Index = model.Fields.Length + 1, Token = 0x04000102, Name = "Padding",
            Type = sigs.Primitive(Il2CppTypeEnum.I4), DeclaringType = Item, Offset = 16, Attrs = 6 };
        Flag = new FieldDef { Index = model.Fields.Length + 2, Token = 0x04000103, Name = "Special",
            Type = Boolean, DeclaringType = Item, Offset = 20, Attrs = 6 };
        Panel.Fields = [Member]; Item.Fields = [Padding, Flag];
        model.Types = [.. model.Types, Panel, Item]; model.Fields = [.. model.Fields, Member, Padding, Flag];
        Old.Target.Type = Old.Target.Field.Type = String;
        Root = new HLocal(new HVar { Type = Panel.Sig, Name = "originalPanel", Index = 99 }) { Type = Panel.Sig };
        Owner = new HField { Object = Root, Field = Member, DeclaringType = Panel.Sig, Type = Item.Sig };
        Tested = new HField { Object = Owner, Field = Flag, DeclaringType = Item.Sig, Type = Boolean };
        Left = new HConst("Play", String); Right = new HConst("PlayBest", String);
        Value = new HSelect(inverse ? new HUnary(HUnaryOp.LogicalNot, Tested) { Type = Boolean } : Tested, Left, Right) { Type = String };
        Original = new Node { Op = Op.Param, Type = VT.I64, Imm = 1 };
        Node Add(Op op, VT type, ulong pc, params Node[] inputs)
        { var n = new Node { Op = op, Type = type, Addr = pc, Block = Old.Block, In = inputs }; Old.Block.Nodes.Insert(Old.Block.Nodes.IndexOf(Old.Store), n); return n; }
        OwnerLoad = Add(Op.Load, VT.I64, 0x1004, Add(Op.Add, VT.I64, 0x1004, Original, Old.Constant(16)));
        FlagLoad = Add(Op.Load, VT.I8, 0x1008, Add(Op.Add, VT.I64, 0x1008, OwnerLoad, Old.Constant(20)));
        Widened = Add(Op.ZExt, VT.I32, 0x1008, FlagLoad);
        Test = Add(inverse ? Op.CmpEq : Op.CmpNe, VT.I1, 0x100C, Widened,
            new Node { Op = Op.Const, Type = VT.I32 });
        Yes = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = 0x9000 };
        No = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = 0x9008 };
        Native = Add(Op.Select, VT.I64, 0x100C, Test, Yes, No);
        Old.Store.In[1] = Native; Old.Store.Addr = Old.Assignment.Address = 0x1010; Old.Call.Addr = 0x1014;
        Old.Assignment.Value = Value;
        Semantics[Original] = Root; Semantics[OwnerLoad] = Owner; Semantics[FlagLoad] = Tested;
        Semantics[Yes] = Left; Semantics[No] = Right; Record();
    }
    internal GenericInstSig AddGenericSibling()
    {
        var model = Old.Data.Model;
        var generic = (GenericInstSig)Old.Data.TaskType;
        var sibling = new FieldDef { Index = model.Fields.Length, Name = "GenericSibling", DeclaringType = Panel,
            Type = generic, Offset = 24, Attrs = 6 };
        Panel.Fields = [.. Panel.Fields, sibling]; Panel.Sizes = new RawTypeSizes(128, -1, 0, 0);
        model.Fields = [.. model.Fields, sibling]; return generic;
    }
    internal void Record() => Witness = ManagedRetainedReferenceStoreBarrierProof.Record(
        Old.Store, Old.Assignment, Value, Old.Root, Old.Root, Old.NativeRoot, Old.RootOffset,
        new LayoutCalculator(Old.Data.Model), Old.Data.Model.Sigs, [Old.Block, Old.OtherBlock], null,
        HaveSemantic ? n => Semantics.GetValueOrDefault(n) : null, HaveModel ? Old.Data.Model : null);
    internal bool Match() => Witness != null && ManagedRetainedReferenceStoreBarrierProof.CanElide(
        Witness, Old.Call, Old.Call.In[0], Old.Hir, Old.ManagedVoid, Old.Used.Contains);
}
