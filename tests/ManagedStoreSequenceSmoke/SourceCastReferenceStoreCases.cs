using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// 0600161F: the retained source is ((ItemPropConfigArrange)t111).yLiftCurve.
// The original native load, cast and store remain; only their exact following mark can disappear.
internal static class SourceCastReferenceStoreCases
{
    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); checks++; }
        void Accept(string label, SourceCastReferenceStoreFixture f)
        {
            Node[] nodes = f.Old.Block.Nodes.ToArray(); HStmt[] statements = f.Old.Hir.Statements.ToArray();
            Check(f.Witness?.CastSource != null && f.Match(), label); positive++;
            Check(nodes.SequenceEqual(f.Old.Block.Nodes) && statements.SequenceEqual(f.Old.Hir.Statements) &&
                ReferenceEquals(f.Source.Object, f.Cast) && ReferenceEquals(f.Old.Assignment.Value, f.Source) &&
                ReferenceEquals(f.Old.Store.In[1], f.Load), "source/cast/load/store are observed without rewriting");
        }
        Accept("closed class downcast retained on original value-type this store", new());
        Accept("same source on exact typed frame owner", new(frame: true));
        Accept("original materialized call result and its field read stay in place", new(callBase: true));
        var tail = new SourceCastReferenceStoreFixture(); tail.Old.Call.Op = Op.TailCall;
        Accept("void tail mark after retained cast source", tail);
        var sameLocal = new SourceCastReferenceStoreFixture();
        sameLocal.NativeBinding = new HLocal(sameLocal.Operand.Variable) { Type = sameLocal.Base.Sig };
        Accept("semantic views of the identical local keep one identity", sameLocal);
        var primitiveAncestor = new SourceCastReferenceStoreFixture();
        primitiveAncestor.Base.BaseType = new SigFactory().Primitive(Il2CppTypeEnum.Object, primitiveAncestor.ObjectDefinition);
        primitiveAncestor.Record();
        Accept("definition-bound primitive Object remains only a terminal ancestor", primitiveAncestor);
        void Reject(string label, Action<SourceCastReferenceStoreFixture> change, bool recapture = false, bool callBase = false)
        {
            var f = new SourceCastReferenceStoreFixture(callBase: callBase);
            change(f); if (recapture) f.Record();
            Check(!f.Match(), label); negative++;
        }
        Reject("no read-only semantic binding", f => f.SemanticAvailable = false, true);
        Reject("native base has lost its source binding", f => f.NativeBinding = null);
        Reject("native base now means another same-typed local", f =>
            f.NativeBinding = new HLocal(new HVar { Type = f.Base.Sig }) { Type = f.Base.Sig });
        Reject("local declaration changed", f => f.Operand.Variable.Type = f.Old.Long);
        Reject("local annotation changed", f => f.Operand.Type = f.Derived.Sig);
        Reject("source local became address-taken", f => f.Operand.Variable.AddressTaken = true);
        Reject("cast operand identity replaced", f => f.Cast.Operand =
            new HLocal(f.Operand.Variable) { Type = f.Base.Sig });
        Reject("cast argument operand is outside this rule", f =>
            f.Cast.Operand = new HArg(0) { Type = f.Base.Sig }, true);
        Reject("cast invocation operand is outside this rule", f =>
            f.Cast.Operand = new HCall { Type = f.Base.Sig }, true);
        foreach (HTypeOp operation in new[] { HTypeOp.IsInst, HTypeOp.RuntimeIsInst, HTypeOp.UnboxAny })
            Reject("different retained type operation " + operation, f => f.Cast.Op = operation);
        Reject("cast target changed", f => f.Cast.Target = f.Base.Sig);
        Reject("cast result annotation changed", f => f.Cast.Type = f.Base.Sig);
        Reject("source field annotation changed", f => f.Source.Type = f.Old.Long);
        Reject("source field declaring annotation changed", f => f.Source.DeclaringType = f.Base.Sig);
        Reject("source field receiver replaced", f => f.Source.Object =
            new HTypeExpr(HTypeOp.CastClass, f.Derived.Sig, f.Operand) { Type = f.Derived.Sig });
        Reject("top-level cast is not a retained field source", f =>
            f.Binding = f.Old.Assignment.Value = f.Cast, true);
        Reject("target cast does not acquire source-only permission", f =>
            f.Old.Target.Object = new HTypeExpr(HTypeOp.CastClass, f.Derived.Sig, f.Operand) { Type = f.Derived.Sig }, true);
        Reject("raw source field offset changed", f => f.Value.Offset += 8);
        Reject("raw source field type changed", f => f.Value.Type = f.Old.Long);
        Reject("raw source field static status changed", f => f.Value.Attrs |= FieldDef.Static);
        Reject("source field membership changed", f => f.Derived.Fields = [f.Occupant]);
        Reject("source field owner changed", f => f.Value.DeclaringType = f.Base);
        Reject("source owner layout changed", f => f.Derived.Flags =
            (f.Derived.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout);
        Reject("source class became value type", f => f.Derived.IsValueType = true);
        Reject("source class became interface", f => f.Derived.Flags |= 0x20u);
        Reject("source class became open generic", f => f.Derived.GenericParameters =
            [new GenericParam { OwnerType = f.Derived, Position = 0, Name = "T" }]);
        Reject("class inheritance changed", f => f.Derived.BaseType = f.ObjectDefinition.Sig);
        Reject("unbound primitive Object is not a metadata ancestor", f => f.Base.BaseType = f.Old.Object, true);
        Reject("cyclic class ancestry stays unsupported", f => f.Base.BaseType = f.Derived.Sig, true);
        Reject("base class layout changed", f => f.Base.Fields =
            [new FieldDef { DeclaringType = f.Base, Type = f.Old.Long, Offset = 16, Attrs = 6 }]);
        Reject("nested scalar sibling metadata changed", f => f.Old.Data.Task.Fields[2].Offset = 123);
        Reject("nested raw generic parameter owner changed", f =>
            f.Old.Data.Task.GenericParameters[0].OwnerType = f.Base);
        Reject("nested closed sibling generic argument changed", f =>
            ((GenericInstSig)f.Occupant.Type).Arguments[0] = f.Old.Object);
        Reject("overlapping source class field before capture", f =>
        {
            f.Derived.Fields = [.. f.Derived.Fields, new FieldDef
                { DeclaringType = f.Derived, Type = f.Old.Long, Offset = 16, Attrs = 6 }];
        }, true);
        Reject("source load no longer has the pointer width", f => f.Load.Type = VT.I32);
        Reject("source load is not at an original instruction", f => f.Load.Addr = 0, true);
        Reject("source load was removed", f => f.Load.Dead = true);
        Reject("source load contract changed", f => f.Load.Aux = "volatile");
        Reject("source load no longer reads memory", f => f.Load.Op = Op.Undef);
        Reject("source native field offset changed", f => f.Load.In[0].In[1].Imm += 8);
        Reject("source native base changed", f => f.Load.In[0].In[0] =
            new Node { Op = Op.Param, Type = VT.I64, Imm = 2 });
        Reject("source native base no longer a pointer", f => f.NativeBase.Type = VT.I32);
        Reject("unbound phi source base is not proved", f => f.NativeBase.Op = Op.Phi, true);
        Reject("malformed parameter source base is not proved", f => f.NativeBase.In = [f.Old.NativeRoot], true);
        Reject("source load changed block", f => f.Load.Block = f.Old.OtherBlock);
        Reject("source load absent from original block", f => f.Old.Block.Nodes.Remove(f.Load));
        Reject("source load moved after store", f =>
        { f.Old.Block.Nodes.Remove(f.Load); f.Old.Block.Nodes.Insert(f.Old.Block.Nodes.IndexOf(f.Old.Call), f.Load); });
        foreach (Op operation in new[] { Op.Call, Op.Store, Op.Load })
            Reject("native effect between read and store " + operation, f => f.BeforeStore(new Node
                { Op = operation, Type = operation == Op.Load ? VT.I64 : VT.None }));
        Reject("native effect between store and mark", f => f.Old.Insert(new Node { Op = Op.Store }));
        Reject("managed effect after retained store", f => f.Old.Hir.Statements.Add(new HEval(new HOpaque("later"))));
        Reject("managed source changed", f => f.Old.Assignment.Value = new HArg(0) { Type = f.Old.Object });
        Reject("retained source no longer agrees with semantic value", f => f.Binding =
            new HArg(0) { Type = f.Old.Object }, true);
        Reject("mark selects a neighboring slot", f => f.Old.Call.In[0] =
            f.Old.At(f.Old.NativeRoot, f.Old.Offset + 8));
        Reject("nonvoid tail mark keeps its effect", f =>
        { f.Old.Call.Op = Op.TailCall; f.Old.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("live physical marker return " + lane, f => f.Old.Projection(lane, true));
        Reject("projected source is not integer reference return", f => f.NativeBase.Imm = CallResult.IntReturn2, true, true);
        Reject("projected source producer has no direct target", f => ((CallInfo)f.Producer!.Aux!).Target = 0, true, true);
        Reject("projected source producer changed target", f => ((CallInfo)f.Producer!.Aux!).Target++, false, true);
        Reject("projected source producer became indirect", f => ((CallInfo)f.Producer!.Aux!).Indirect = true, false, true);
        Reject("projected source producer input mapping changed", f =>
            ((CallInfo)f.Producer!.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 1)), false, true);
        Reject("projected source producer moved after load", f =>
        { f.Old.Block.Nodes.Remove(f.Producer!); f.Old.Block.Nodes.Insert(f.Old.Block.Nodes.IndexOf(f.Old.Store), f.Producer!); }, false, true);
        Console.WriteLine($"MANAGED_SOURCE_CAST_REFERENCE_STORE_SMOKE_PASS checks={checks} proof_positive={positive} proof_negative={negative}");
    }
}

internal sealed class SourceCastReferenceStoreFixture
{
    internal readonly ClosedFieldStoreProofFixture Old;
    internal readonly TypeDef Base, Derived, ObjectDefinition;
    internal readonly FieldDef Value, Occupant;
    internal readonly HLocal Operand;
    internal readonly HTypeExpr Cast;
    internal readonly HField Source;
    internal readonly Node NativeBase, Load;
    internal readonly Node? Producer;
    internal HExpr Binding;
    internal HExpr? NativeBinding;
    internal bool SemanticAvailable = true;
    internal ManagedRetainedReferenceStoreBarrierProof.Witness? Witness;

    internal SourceCastReferenceStoreFixture(bool frame = false, bool callBase = false)
    {
        Old = new(frame: frame);
        Old.Store.Addr = Old.Assignment.Address = 0x1010; Old.Call.Addr = 0x1014;
        ObjectDefinition = Old.Data.Model.Types.Single(t => t.Namespace == "System" && t.Name == "Object");
        Base = new TypeDef { Index = 90, Name = "Config", Assembly = Old.Data.State.Assembly,
            Flags = 1, BaseType = ObjectDefinition.Sig };
        Base.Sig = Old.Data.Model.Sigs.TypeDef(Base);
        Derived = new TypeDef { Index = 91, Name = "Arrange", Assembly = Base.Assembly,
            Flags = 1, BaseType = Base.Sig };
        Derived.Sig = Old.Data.Model.Sigs.TypeDef(Derived);
        Value = new FieldDef { Index = 90, Name = "Curve", DeclaringType = Derived,
            Type = Old.Object, Offset = 16, Attrs = 6 };
        Occupant = new FieldDef { Index = 91, Name = "Sibling", DeclaringType = Derived,
            Type = Old.Data.TaskType, Offset = 24, Attrs = 6 };
        Derived.Fields = [Value, Occupant];
        Old.Data.Model.Types = [.. Old.Data.Model.Types, Base, Derived];
        Old.Data.Model.Fields = [.. Old.Data.Model.Fields, Value, Occupant];
        Operand = new HLocal(new HVar { Index = 99, Name = "original", Type = Base.Sig }) { Type = Base.Sig };
        NativeBinding = Operand;
        Cast = new HTypeExpr(HTypeOp.CastClass, Derived.Sig, Operand) { Type = Derived.Sig };
        Source = new HField { Object = Cast, Field = Value, DeclaringType = Derived.Sig, Type = Old.Object };
        Old.Assignment.Value = Binding = Source;
        if (callBase)
        {
            Producer = new Node { Op = Op.Call, Type = VT.None, Addr = 0x1000, Block = Old.Block,
                Aux = new CallInfo { Target = 0x3000 } };
            NativeBase = new Node { Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn,
                Addr = 0x1000, Block = Old.Block, In = [Producer] };
            Old.Block.Nodes.InsertRange(0, [Producer, NativeBase]);
            var method = new MethodDef { Index = 90, Name = "GetConfig", DeclaringType = Base,
                Flags = MethodDef.Static | 6, Address = 0x3000, ReturnType = Base.Sig };
            Old.Hir.Statements.Insert(0, new HAssign(new HLocal(Operand.Variable) { Type = Base.Sig },
                new HCall { Method = method, Type = Base.Sig }) { Address = 0x1000 });
        }
        else NativeBase = new Node { Op = Op.Param, Type = VT.I64, Imm = 1 };
        Load = new Node { Op = Op.Load, Type = VT.I64, Addr = 0x1008, Block = Old.Block,
            In = [Old.At(NativeBase, 16)] };
        Old.Store.In[1] = Load; BeforeStore(Load); Record();
    }
    internal void BeforeStore(Node node)
    { node.Block = Old.Block; Old.Block.Nodes.Insert(Old.Block.Nodes.IndexOf(Old.Store), node); }
    internal void Record() => Witness = ManagedRetainedReferenceStoreBarrierProof.Record(
        Old.Store, Old.Assignment, Binding, Old.Root, Old.Root, Old.NativeRoot, Old.RootOffset,
        new LayoutCalculator(Old.Data.Model), Old.Data.Model.Sigs, [Old.Block, Old.OtherBlock], null,
        SemanticAvailable ? node => ReferenceEquals(node, NativeBase) ? NativeBinding : null : null);
    internal bool Match() => Witness != null && ManagedRetainedReferenceStoreBarrierProof.CanElide(
        Witness, Old.Call, Old.Call.In[0], Old.Hir, Old.ManagedVoid, Old.Used.Contains);
}
