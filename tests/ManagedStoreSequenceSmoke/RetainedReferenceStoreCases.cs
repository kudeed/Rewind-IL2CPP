using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class RetainedReferenceStoreCases
{
    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); checks++; }
        void Accept(string kind, bool frame = false)
        {
            var f = new RetainedReferenceStoreFixture(kind, frame);
            Node[] nodes = f.Old.Block.Nodes.ToArray(); HStmt[] statements = f.Old.Hir.Statements.ToArray();
            Check(f.Match(), kind + " accepted"); positive++;
            Check(nodes.SequenceEqual(f.Old.Block.Nodes) && statements.SequenceEqual(f.Old.Hir.Statements),
                kind + " observes the one retained source and store without mutation");
        }
        Accept("call"); Accept("call", true); Accept("field"); Accept("literal"); Accept("null"); Accept("nested");
        void Reject(string label, Action<RetainedReferenceStoreFixture> change, bool recapture = false, string kind = "call")
        {
            var f = new RetainedReferenceStoreFixture(kind); change(f); if (recapture) f.Record();
            Check(!f.Match(), label); negative++;
        }
        Reject("different return ABI does not prove a reference", f => f.Abi!.Return = ReturnKind.StructInRegister, true);
        Reject("unidentified physical x1 is not the managed return", f => f.Old.Store.In[1].Imm = CallResult.IntReturn2, true);
        Reject("source call target mutation does not preserve a snapshot", f => ((HCall)f.Old.Assignment.Value).Method =
            new MethodDef { DeclaringType = f.Old.Data.State, ReturnType = f.Old.Object }, false);
        Reject("source call argument mutation does not preserve a snapshot", f =>
            ((HCall)f.Old.Assignment.Value).Arguments[0] = new HArg(8) { Type = f.Old.Object });
        Reject("source call receiver mutation does not preserve a snapshot", f =>
            ((HCall)f.Old.Assignment.Value).This = new HArg(8) { Type = f.Old.Data.State.Sig });
        Reject("source call declaring owner mutation does not preserve a snapshot", f =>
            ((HCall)f.Old.Assignment.Value).DeclaringType = f.Old.Object);
        Reject("source call independent target mutation does not preserve a snapshot", f =>
            ((HCall)f.Old.Assignment.Value).ReceiverIndependentTarget =
                new MethodDef { DeclaringType = f.Old.Data.State, ReturnType = f.Old.Object });
        Reject("source call argument arity stays exact", f =>
            ((HCall)f.Old.Assignment.Value).Arguments = [], true);
        Reject("source is still exactly the original semantic binding", f => f.Binding = new HCall
            { Method = ((HCall)f.Old.Assignment.Value).Method, Type = f.Old.Object }, true);
        Reject("typed opaque is not a complete source", f =>
            f.Old.Assignment.Value = f.Binding = new HOpaque("unresolved") { Type = f.Old.Object }, true);
        Reject("numeric annotation cannot become a reference", f => ((HCall)f.Old.Assignment.Value).Type = f.Old.Long, true);
        Reject("source method metadata must return the exact type", f =>
            ((HCall)f.Old.Assignment.Value).Method.ReturnType = f.Old.Long, true);
        Reject("generic return arguments must be complete", f =>
            ((HCall)f.Old.Assignment.Value).Method.GenericParameters = [new GenericParam { Name = "T" }], true);
        Reject("another native store remains a boundary", f => f.Old.Insert(new Node
            { Op = Op.Store, Type = VT.None, In = f.Old.Store.In }));
        Reject("native load remains a boundary", f => f.Old.Insert(new Node
            { Op = Op.Load, Type = VT.I64, In = [f.Old.Store.In[0]] }));
        Reject("other managed effect remains a boundary", f => f.Old.Hir.Statements.Add(new HEval(new HOpaque("later"))));
        Reject("a different native destination is not the stored slot", f => f.Old.Call.In[0] =
            f.Old.At(f.Old.NativeRoot, f.Old.Offset + 8));
        Reject("changed field annotation fails metadata substitution", f => ((HField)f.Old.Assignment.Target).Type = f.Old.Long);
        Reject("overlapping owner layout stays open", f =>
            f.Old.Data.Task.Flags = (f.Old.Data.Task.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout, true);
        Reject("a disappeared original assignment cannot witness", f => f.Old.Hir.Statements.Clear());
        Reject("moved original store cannot witness", f => f.Old.Store.Block = f.Old.OtherBlock);
        Reject("source read must be an actual native load", f => f.Old.Store.In[1].Op = Op.Undef, true, "field");
        Reject("literal must retain the original metadata literal binding", f =>
            f.Old.Store.In[1].Op = Op.Undef, true, "literal");
        Reject("null binding must retain its exact reference type", f =>
            f.Binding = new HConst(null, f.Old.Data.Model.Sigs.Primitive(Il2CppTypeEnum.String)), true, "null");
        Reject("nested reference receiver must retain its original binding", f =>
            f.RootBinding = new HArg(9) { Type = f.Root.Type }, true, "nested");
        Reject("loaded receiver must be the retained reference field", f =>
        {
            f.Root = f.RootBinding = new HArg(9) { Type = f.Root.Type };
            ((HField)f.Old.Assignment.Target).Object = f.Root;
        }, true, "nested");
        Reject("loaded receiver remains registered in its original block", f =>
            f.Old.Block.Nodes.Remove(f.Old.NativeRoot), true, "nested");
        Reject("loaded receiver block remains exact", f =>
            f.Old.NativeRoot.Block = f.Old.OtherBlock, false, "nested");
        Reject("loaded receiver remains before the original store", f =>
        {
            f.Old.Block.Nodes.Remove(f.Old.NativeRoot);
            f.Old.Block.Nodes.Insert(f.Old.Block.Nodes.IndexOf(f.Old.Call), f.Old.NativeRoot);
        }, false, "nested");
        Reject("loaded receiver native PC remains exact", f => f.Old.NativeRoot.Addr += 4, false, "nested");
        Reject("loaded receiver requires an original native PC", f => f.Old.NativeRoot.Addr = 0, true, "nested");
        Reject("loaded receiver source address remains exact", f =>
            f.Old.NativeRoot.In[0] = f.Old.Constant(0x8000), false, "nested");
        Reject("loaded receiver input array remains exact", f =>
            f.Old.NativeRoot.In = f.Old.NativeRoot.In.ToArray(), false, "nested");
        Reject("loaded receiver source address keeps native width", f =>
            f.Old.NativeRoot.In[0].Type = VT.I32, true, "nested");
        Reject("loaded receiver keeps native width", f => f.Old.NativeRoot.Type = VT.I32, true, "nested");
        Reject("loaded receiver remains live", f => f.Old.NativeRoot.Dead = true, false, "nested");
        Reject("loaded receiver cannot acquire an opaque memory contract", f =>
            f.Old.NativeRoot.Aux = "unknown", true, "nested");
        Reject("loaded receiver cannot become an unbound phi", f => f.Old.NativeRoot.Op = Op.Phi, true, "nested");
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("physical return remains live outside the barrier block " + lane, f => f.Old.Projection(lane, true));
        Reject("unknown helper contract cannot be used", f => ((CallInfo)f.Old.Call.Aux!).Intrinsic = "atomic");
        Reject("nonvoid tail is not erased", f => { f.Old.Call.Op = Op.TailCall; f.Old.ManagedVoid = false; });
        Console.WriteLine($"MANAGED_RETAINED_REFERENCE_STORE_SMOKE_PASS checks={checks} proof_positive={positive} proof_negative={negative}");
    }
}

internal sealed class RetainedReferenceStoreFixture
{
    internal readonly ClosedFieldStoreProofFixture Old;
    internal HExpr Binding, Root, RootBinding;
    internal MethodAbi? Abi;
    internal ManagedRetainedReferenceStoreBarrierProof.Witness? Witness;
    internal RetainedReferenceStoreFixture(string kind, bool frame = false)
    {
        Old = new(frame: frame); Root = RootBinding = Old.Root;
        Old.Store.Addr = Old.Assignment.Address = 0x1010;
        Old.Call.Addr = 0x1014;
        if (kind == "call")
        {
            var method = new MethodDef { Index = 90, Name = "Source", DeclaringType = Old.Data.State,
                Flags = MethodDef.Static | 6, ReturnType = Old.Object,
                Parameters = [new ParamDef { Type = Old.Object, Name = "value" }] };
            var source = new HCall { Method = method, Type = Old.Object,
                Arguments = [new HArg(0) { Type = Old.Object }] };
            Old.Assignment.Value = Binding = source;
            var producer = new Node { Op = Op.Call, Type = VT.None, Addr = 0x1004, Block = Old.Block,
                Aux = new CallInfo { Target = 0x3000 } };
            var projection = new Node { Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn,
                Addr = 0x1004, Block = Old.Block, In = [producer] };
            Old.Store.In[1] = projection; Old.Block.Nodes.InsertRange(0, [producer, projection]);
            Abi = new MethodAbi { Return = ReturnKind.Integer, ReturnSize = 8, ReturnType = Old.Object };
        }
        else if (kind == "field")
        {
            var field = new FieldDef { Index = 90, Name = "Source", DeclaringType = Old.Data.State,
                Type = Old.Object, Offset = 0, Attrs = FieldDef.Static | 6 };
            Old.Data.State.Fields = [.. Old.Data.State.Fields, field];
            Old.Assignment.Value = Binding = new HField { Field = field, DeclaringType = Old.Data.State.Sig, Type = Old.Object };
            var load = new Node { Op = Op.Load, Type = VT.I64, Addr = 0x1004, Block = Old.Block,
                In = [new Node { Op = Op.Param, Type = VT.I64 }] };
            Old.Store.In[1] = load; Old.Block.Nodes.Insert(0, load);
        }
        else if (kind == "literal")
        {
            TypeSig text = Old.Data.Model.Sigs.Primitive(Il2CppTypeEnum.String);
            Old.Target.Field.Type = text; Old.Target.Type = text;
            Old.Assignment.Value = Binding = new HConst("original literal", text);
            Old.Store.In[1] = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = 0x3000 };
        }
        else if (kind == "null")
        {
            Old.Assignment.Value = Binding = new HConst(null, Old.Object);
            Old.Store.In[1] = new Node { Op = Op.Const, Type = VT.I64, Imm = 0 };
        }
        else if (kind == "nested")
        {
            var owner = new TypeDef { Index = 90, Name = "Receiver", Flags = 1, Assembly = Old.Data.State.Assembly };
            owner.Sig = Old.Data.Model.Sigs.TypeDef(owner);
            var field = new FieldDef { Index = 90, Name = "Value", DeclaringType = owner, Type = Old.Object, Offset = 16, Attrs = 6 };
            owner.Fields = [field];
            var rootField = new FieldDef { Index = 91, Name = "Receiver", DeclaringType = Old.Data.State,
                Type = owner.Sig, Offset = 80, Attrs = 6 };
            Old.Data.State.Fields = [.. Old.Data.State.Fields, rootField];
            Root = RootBinding = new HField { Object = Old.Root, Field = rootField, DeclaringType = Old.Data.State.Sig, Type = owner.Sig };
            Old.Assignment.Target = new HField { Object = Root, Field = field, DeclaringType = owner.Sig, Type = Old.Object };
            Old.NativeRoot.Op = Op.Load; Old.NativeRoot.Block = Old.Block; Old.NativeRoot.Addr = 0x1008;
            Old.NativeRoot.In = [Old.At(new Node { Op = Op.Param, Type = VT.I64 }, rootField.Offset - 16)];
            Old.Block.Nodes.Insert(0, Old.NativeRoot);
            Old.Store.In[0] = Old.At(Old.NativeRoot, 16); Old.Call.In[0] = Old.At(Old.NativeRoot, 16);
            Binding = Old.Assignment.Value;
        }
        else throw new ArgumentException(nameof(kind));
        Record();
    }
    internal void Record() => Witness = ManagedRetainedReferenceStoreBarrierProof.Record(
        Old.Store, Old.Assignment, Binding, Root, RootBinding, Old.NativeRoot, Old.RootOffset,
        new LayoutCalculator(Old.Data.Model), Old.Data.Model.Sigs, [Old.Block, Old.OtherBlock], Abi);
    internal bool Match() => Witness != null && ManagedRetainedReferenceStoreBarrierProof.CanElide(
        Witness, Old.Call, Old.Call.In[0], Old.Hir, Old.ManagedVoid, Old.Used.Contains);
}
