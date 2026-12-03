using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

internal static class JoinReferenceStoreCases
{
    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool condition, string name)
        {
            checks++; if (!condition) throw new InvalidOperationException("join reference barrier: " + name);
        }
        void Accept(Fixture f, string name)
        {
            f.Capture(); Check(f.Stores.Count == 2 && f.Match(), name); positive++;
        }
        void Before(string name, Action<Fixture> change)
        {
            var f = new Fixture(); change(f); f.Capture(); Check(!f.Match(), name); negative++;
        }
        void After(string name, Action<Fixture> change)
        {
            var f = new Fixture(); f.Capture(); Check(f.Match(), name + " initial witness");
            change(f); Check(!f.Match(), name); negative++;
        }
        Accept(new Fixture(), "retained reference/local plus null");
        Accept(new Fixture("argument"), "retained exact argument plus null");
        Accept(new Fixture("cast"), "original CastClass remains once at store");
        Accept(new Fixture("isinst"), "original IsInst remains once at store");
        Accept(new Fixture("null"), "both incoming stores clear the same GC field");
        Accept(new Fixture("unannotated"), "reference local declaration with no contradictory annotation");
        var protectedScope = new Fixture();
        protectedScope.G.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1 });
        foreach (Block block in protectedScope.G.Function.Blocks) block.Scope = 0;
        foreach (HBlock hir in protectedScope.Hir.Values) hir.Scope = 0;
        Accept(protectedScope, "same complete protected scope");
        var reordered = new Fixture(); reordered.G.Join.Preds.Reverse();
        Accept(reordered, "predecessor list order is immaterial");

        Before("value-this is outside this rule", f => f.G.Owner.IsValueType = true);
        Before("generic owner is outside this rule", f => f.G.Owner.GenericParameters =
            [new GenericParam { Index = 0, Position = 0, OwnerType = f.G.Owner }]);
        Before("static caller", f => f.G.Caller.Flags |= MethodDef.Static);
        Before("interface owner", f => f.G.Owner.Flags |= TypeDef.Interface);
        Before("explicit overlapping layout", f => f.G.Owner.Flags = (f.G.Owner.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout);
        Before("reference native width is I32", f => f.G.ReferenceStore.In[1].Type = VT.I32);
        Before("store has nonempty auxiliary", f => f.G.ReferenceStore.Aux = "unknown memory policy");
        Before("store is a load", f => f.G.ReferenceStore.Op = Op.Load);
        Before("store has value result", f => f.G.ReferenceStore.Type = VT.I64);
        Before("store is dead", f => f.G.ReferenceStore.Dead = true);
        Before("store has no native PC", f => f.G.ReferenceStore.Addr = 0);
        Before("wrong target offset", f => f.G.ReferenceStore.In[0].In[1].Imm += 8);
        Before("partial unaligned target", f => f.G.ReferenceStore.In[0].In[1].Imm++);
        Before("address integer width", f => f.G.ReferenceStore.In[0].Type = VT.I32);
        Before("receiver is not this", f => f.G.ReferenceStore.In[0].In[0] = f.G.Input);
        Before("receiver has unknown native auxiliary", f => f.G.Receiver.Aux = "unknown");
        Before("receiver has wrong ABI register", f => f.G.Receiver.Imm = 1);
        Before("wrong this parameter identity", f => f.G.Function.Params[0] = new Node { Op = Op.Param, Type = VT.I64 });
        Before("static field", f => f.G.Target.Attrs |= FieldDef.Static);
        Before("wrong raw selected field offset", f => f.G.Target.Offset = 24);
        Before("reference field metadata replaced", f => f.G.Target.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Before("field removed from declaring owner", f => f.G.Owner.Fields = []);
        Before("field declaration differs from exact owner", f => f.G.Target.DeclaringType = f.G.Model.Types[0]);
        Before("source address taken", f => f.Variable.AddressTaken = true);
        Before("source declaration non-reference", f => f.Variable.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Before("source annotation conflicts", f => f.ReferenceValue.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String));
        Before("this HArg index differs", f => ((HArg)f.ReferenceTarget.Object!).Index = 0);
        Before("this annotation differs", f => f.ReferenceTarget.Object!.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.Object));
        Before("null store has nonzero native value", f => f.G.NullStore.In[1].Imm = 1);
        Before("source binding points to another local", f => f.Binding = new HLocal(new HVar { Type = f.Object }) { Type = f.Object });
        Before("source HCall is outside the local/argument rule", f => f.ReferenceAssignment.Value = new HCall
            { Method = f.G.Produce, Type = f.Object });
        Before("unsupported source conversion", f => f.ReferenceAssignment.Value =
            new HConv(HConvKind.U8, f.ReferenceValue) { Type = f.Object });
        Before("changed caller ABI position before capture", f => f.Abi.Params[0] = f.Abi.Params[0] with { Position = 1 });
        Before("changed cached return ABI before capture", f => f.Abi.ReturnSize = 4);
        Before("cached class extent predates raw metadata", f =>
        {
            _ = f.Layouts.Of(f.G.Owner.Sig); f.G.Owner.Sizes = new RawTypeSizes(32, -1, 0, 0);
        });
        Before("cached raw field offset changed", f =>
        {
            _ = f.Layouts.Of(f.G.Owner.Sig); f.G.Target.Offset = 24;
        });

        After("wrong marker target address", f => f.G.Mark.In[0].In[1].Imm += 8);
        After("wrong marker receiver", f => f.G.Mark.In[0].In[0] = f.G.Input);
        After("marker output directly has value", f => f.G.Mark.Type = VT.I64);
        After("marker returns a used register", f => f.UsedReturn(false));
        After("marker projection in another block Phi collection", f => f.UsedReturn(true));
        After("indirect helper", f => ((CallInfo)f.G.Mark.Aux!).Indirect = true);
        After("intrinsic helper", f => ((CallInfo)f.G.Mark.Aux!).Intrinsic = "unknown");
        After("non-returning helper", f => ((CallInfo)f.G.Mark.Aux!).NoReturn = true);
        After("extra helper input", f => f.G.Mark.In = [.. f.G.Mark.In, f.G.Input]);
        After("wrong ABI marker slot", f => ((CallInfo)f.G.Mark.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        After("additional marker slot", f => ((CallInfo)f.G.Mark.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 1)));
        After("nonvoid tail marker", f => f.G.Mark.Op = Op.TailCall);
        After("marker is dead", f => f.G.Mark.Dead = true);
        After("marker missing PC", f => f.G.Mark.Addr = 0);
        After("marker is not a call", f => f.G.Mark.Op = Op.Store);
        After("marker removed from native block", f => f.G.Join.Nodes.Remove(f.G.Mark));
        After("marker block identity changed", f => f.G.Mark.Block = f.G.Reference);
        After("join has a live phi", f => f.G.Join.Phis.Add(new Node { Op = Op.Phi, Type = VT.I64, Block = f.G.Join }));
        After("join native effect before mark", f => f.G.Join.Nodes.Insert(0,
            new Node { Op = Op.Load, Type = VT.I64, Block = f.G.Join, In = [f.G.Mark.In[0]] }));
        After("join retained HIR before mark", f => f.Hir[f.G.Join].Statements.Add(new HEval(new HConst(null, f.Object))));
        After("join HIR identity changed", f => f.Hir[f.G.Join] = new HBlock());
        After("missing incoming store witness", f => f.Stores.Remove(f.G.NullStore));
        After("missing predecessor", f => f.G.Join.Preds.Remove(f.G.Null));
        After("duplicate predecessor", f => f.G.Join.Preds[0] = f.G.Join.Preds[1]);
        After("unlisted actual incoming edge", f =>
        {
            var block = new Block { Id = 10 }; block.Succs.Add(f.G.Join); f.G.Function.Blocks.Add(block);
        });
        After("cached predecessor with no real edge", f => f.G.Null.Succs.Clear());
        After("predecessor has another successor", f => f.G.Null.Succs.Add(f.G.Entry));
        After("predecessor successor duplicate", f => f.G.Null.Succs.Add(f.G.Join));
        After("predecessor is removed from graph", f => f.G.Function.Blocks.Remove(f.G.Null));
        After("join becomes the entry block", f => { f.G.Function.Blocks.Remove(f.G.Join); f.G.Function.Blocks.Insert(0, f.G.Join); });
        After("duplicate graph block", f => f.G.Function.Blocks.Add(f.G.Reference));
        After("predecessor scope differs", f => f.G.Reference.Scope = 0);
        After("HIR predecessor scope differs", f => f.Hir[f.G.Reference].Scope = 0);
        After("unknown join scope", f => f.G.Join.Scope = f.Hir[f.G.Join].Scope = 14);
        After("predecessor HIR not completed", f => f.Hir[f.G.Reference].Statements.RemoveAt(1));
        After("HIR jump goes elsewhere", f => ((HJump)f.Hir[f.G.Reference].Statements[^1]).Target = f.Hir[f.G.Null]);
        After("HIR jump PC changed", f => f.Hir[f.G.Reference].Statements[^1].Address++);
        After("trailing HIR copy on edge", f => f.Hir[f.G.Reference].Statements.Insert(1,
            new HAssign(new HLocal(f.Variable) { Type = f.Object }, new HConst(null, f.Object))));
        After("trailing native call", f => f.BeforeJump(f.G.Reference, Op.Call));
        After("trailing native read", f => f.BeforeJump(f.G.Reference, Op.Load));
        After("trailing native unknown store", f => f.BeforeJump(f.G.Reference, Op.Store));
        After("native terminator replaced", f => f.G.Reference.Nodes[^1].Op = Op.Branch);
        After("native terminator has auxiliary", f => f.G.Reference.Nodes[^1].Aux = "unknown");
        After("native jump carries input", f => f.G.Reference.Nodes[^1].In = [f.G.Input]);
        After("predecessor has a live phi", f => f.G.Reference.Phis.Add(new Node { Op = Op.Phi, Type = VT.I64 }));
        After("saved store has been removed", f => f.G.Reference.Nodes.Remove(f.G.ReferenceStore));
        After("source native value replaced", f => f.G.ReferenceStore.In[1] = f.G.Input);
        After("source producer removed from its native block", f => f.G.Entry.Nodes.Remove(f.G.Source.In[0]));
        After("original source producer target changed", f => ((CallInfo)f.G.Source.In[0].Aux!).Target++);
        After("original source producer slots changed", f => ((CallInfo)f.G.Source.In[0].Aux!).Slots.Clear());
        After("original source producer PC changed", f => f.G.Source.In[0].Addr++);
        After("original source native argument changed", f => f.G.Source.In[0].In[0] = f.G.Receiver);
        After("stored source native type changed", f => f.G.Source.Type = VT.I32);
        After("original source becomes dead", f => f.G.Source.Dead = true);
        After("original source semantic binding changes", f => f.Bound = false);
        After("source local identity replaced", f => ((HLocal)f.ReferenceValue).Variable = new HVar { Type = f.Object });
        After("source local declaration changes", f => f.Variable.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String));
        After("source local address is taken", f => f.Variable.AddressTaken = true);
        After("target expression identity replaced", f => f.ReferenceAssignment.Target = new HField
            { Object = f.ReferenceTarget.Object, Field = f.G.Target, Type = f.Object });
        After("source expression identity replaced", f => f.ReferenceAssignment.Value = new HLocal(f.Variable) { Type = f.Object });
        After("retained original assignment removed", f => f.Hir[f.G.Reference].Statements.RemoveAt(0));
        After("assignment original PC changes", f => f.ReferenceAssignment.Address++);
        After("field annotation changes", f => f.ReferenceTarget.DeclaringType = f.G.Model.Types[0].Sig);
        After("raw field offset changes", f => f.G.Target.Offset += 8);
        After("raw field type changes", f => f.G.Target.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String));
        After("raw field becomes static", f => f.G.Target.Attrs |= FieldDef.Static);
        After("raw owner extent changes", f => f.G.Owner.Sizes = new RawTypeSizes(32, -1, 0, 0));
        After("raw owner field array changes", f => f.G.Owner.Fields = []);
        After("raw owner packing changes", f => f.G.Owner.PackingSize = 1);
        After("raw owner base changes", f => f.G.Owner.BaseType = null);
        After("caller ABI changes after capture", f => f.Abi.ReturnSize = 4);
        After("caller parameter array changes", f => f.G.Caller.Parameters = []);
        After("caller parameter position changes", f => f.G.Caller.Parameters[0].Position = 7);
        After("caller parameter index changes", f => f.G.Caller.Parameters[0].Index = 7);
        After("caller raw signature type changes", f => f.G.Caller.Parameters[0].Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String));

        foreach (string kind in new[] { "cast", "isinst" })
        {
            var f = new Fixture(kind); f.Capture(); Check(f.Match(), kind + " initial cast");
            ((HTypeExpr)f.ReferenceValue).Op = HTypeOp.RuntimeIsInst;
            Check(!f.Match(), kind + " changed effectful cast rejected"); negative++;
            f = new Fixture(kind); f.Capture(); Check(f.Match(), kind + " initial operand");
            ((HTypeExpr)f.ReferenceValue).Operand = new HLocal(new HVar { Type = f.Object }) { Type = f.Object };
            Check(!f.Match(), kind + " changed operand identity rejected"); negative++;
        }
        var genericSibling = new Fixture();
        GenericInstSig siblingType = genericSibling.AddGenericReferenceSibling();
        genericSibling.Capture(); Check(genericSibling.Match(), "closed generic reference sibling baseline"); positive++;
        siblingType.Arguments[0] = genericSibling.Object;
        Check(!genericSibling.Match(), "raw generic sibling arguments changed after capture"); negative++;
        genericSibling = new Fixture(); siblingType = genericSibling.AddGenericReferenceSibling();
        genericSibling.Capture(); Check(genericSibling.Match(), "closed generic sibling before initial stale intern");
        siblingType.Arguments[0] = genericSibling.Object;
        genericSibling.Capture(); Check(!genericSibling.Match(), "shared stale intern rejected before capture"); negative++;
        var prefix = new Fixture();
        TypeDef prefixType = prefix.AddTrailingValueParameter();
        prefix.Capture(); Check(prefix.Match(), "one-word trailing parameter baseline"); positive++;
        prefixType.Sizes = new RawTypeSizes(32, -1, 0, 0);
        prefixType.Fields = [.. prefixType.Fields, new FieldDef { Index = 901, Name = "Second", Type = prefix.Long,
            DeclaringType = prefixType, Offset = 24, Attrs = 6 }];
        prefix.Capture(); Check(!prefix.Match(), "pre-capture cached ABI differs after aggregate parameter expands"); negative++;

        var graphs = JoinReferenceStoreGraphCases.Run(Check);
        Console.WriteLine($"JOIN_REFERENCE_STORE_SMOKE_PASS positive={positive} negative={negative} hir_graphs={graphs.Graphs} generated_il_runtime_cases={graphs.Runtime} checks={checks}");
    }

    private sealed class Fixture
    {
        internal readonly JoinReferenceStoreGraphCases.Fixture G = new();
        internal readonly LayoutCalculator Layouts;
        internal MethodAbi Abi;
        internal readonly TypeSig Object;
        internal TypeSig Long => G.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        internal readonly HVar Variable;
        internal readonly HExpr ReferenceValue;
        internal HExpr Binding;
        internal readonly HField ReferenceTarget;
        internal readonly HAssign ReferenceAssignment, NullAssignment;
        internal readonly Dictionary<Block, HBlock> Hir = [];
        internal readonly Dictionary<Node, Proof.StoreWitness> Stores = [];
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true;
        internal Fixture(string source = "local")
        {
            Object = G.Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            Variable = new HVar { Type = Object, Name = "original", Index = 0 };
            HExpr local = new HLocal(Variable) { Type = source == "unannotated" ? null : Object };
            Binding = local;
            ReferenceValue = source switch
            {
                "argument" => new HArg(0) { Type = Object },
                "null" => new HConst(null, Object),
                "cast" => new HTypeExpr(HTypeOp.CastClass, G.Model.Sigs.Primitive(Il2CppTypeEnum.String), local)
                    { Type = G.Model.Sigs.Primitive(Il2CppTypeEnum.String) },
                "isinst" => new HTypeExpr(HTypeOp.IsInst, G.Model.Sigs.Primitive(Il2CppTypeEnum.String), local)
                    { Type = G.Model.Sigs.Primitive(Il2CppTypeEnum.String) },
                _ => local,
            };
            if (source is "argument" or "null")
            {
                Binding = ReferenceValue;
                G.ReferenceStore.In[1] = source == "argument" ? G.Input : G.Constant(0);
            }
            if (source is "cast" or "isinst") G.Target.Type = G.Model.Sigs.Primitive(Il2CppTypeEnum.String);
            foreach (Block block in G.Function.Blocks) Hir[block] = new HBlock { Id = block.Id, Scope = block.Scope };
            HField Target() => new() { Object = new HArg(-1) { Type = G.Owner.Sig },
                Field = G.Target, Type = G.Target.Type, DeclaringType = G.Owner.Sig };
            ReferenceTarget = Target();
            ReferenceAssignment = new HAssign(ReferenceTarget, ReferenceValue) { Address = G.ReferenceStore.Addr };
            NullAssignment = new HAssign(Target(), new HConst(null, G.Target.Type)) { Address = G.NullStore.Addr };
            Layouts = new(G.Model); Abi = new Aapcs64Abi(G.Model, Layouts).For(G.Caller, [], []);
        }
        internal GenericInstSig AddGenericReferenceSibling()
        {
            var box = new TypeDef { Index = G.Model.Types.Length, Name = "ReferenceBox", Namespace = "JoinBarrierFixture",
                Assembly = G.Owner.Assembly, Flags = 1, BaseType = G.Owner.BaseType };
            var parameter = new GenericParam { Index = 900, Position = 0, Name = "T", OwnerType = box };
            box.GenericParameters = [parameter]; box.Sig = G.Model.Sigs.TypeDef(box);
            var type = G.Model.Sigs.GenericInst(box, [G.Model.Sigs.Primitive(Il2CppTypeEnum.String)]);
            var sibling = new FieldDef { Index = G.Model.Fields.Length, Name = "Sibling", DeclaringType = G.Owner,
                Type = type, Offset = 24, Attrs = 6 };
            G.Model.Types = [.. G.Model.Types, box]; G.Model.Fields = [.. G.Model.Fields, sibling];
            G.Owner.Fields = [G.Target, sibling]; G.Owner.Sizes = new RawTypeSizes(32, -1, 0, 0);
            return type;
        }
        internal TypeDef AddTrailingValueParameter()
        {
            var type = new TypeDef { Index = G.Model.Types.Length, Name = "Prefix", Namespace = "JoinBarrierFixture",
                Assembly = G.Owner.Assembly, Flags = 9, IsValueType = true,
                BaseType = G.Model.Types.Single(t => t.Namespace == "System" && t.Name == "ValueType").Sig,
                Sizes = new RawTypeSizes(24, -1, 0, 0) };
            type.Sig = G.Model.Sigs.TypeDef(type);
            type.Fields = [new FieldDef { Index = 900, Name = "First", Type = Long, DeclaringType = type, Offset = 16, Attrs = 6 }];
            G.Model.Types = [.. G.Model.Types, type];
            G.Caller.Parameters = [.. G.Caller.Parameters,
                new ParamDef { Index = 3, Position = 3, Name = "prefix", Type = type.Sig }];
            G.Parameter(5);
            Abi = new Aapcs64Abi(G.Model, Layouts).For(G.Caller, [], []);
            return type;
        }
        internal void Capture()
        {
            Stores.Clear();
            foreach (var (store, assignment, binding) in new[]
            {
                (G.NullStore, NullAssignment, NullAssignment.Value),
                (G.ReferenceStore, ReferenceAssignment, Binding),
            })
            {
                HBlock hir = Hir[store == G.NullStore ? G.Null : G.Reference];
                hir.Statements.Clear(); hir.Statements.Add(assignment);
                HExpr savedBinding = binding;
                var proof = Proof.Record(store, assignment, binding, G.Receiver, G.Caller, Abi,
                    G.Function, hir, G.Model, Layouts, () => Bound &&
                        (ReferenceEquals(store, G.NullStore) || ReferenceEquals(Binding, savedBinding)));
                if (proof != null) Stores[store] = proof;
                Block native = store == G.NullStore ? G.Null : G.Reference;
                hir.Statements.Add(new HJump(Hir[G.Join]) { Address = native.Nodes[^1].Addr });
            }
        }
        internal bool Match() => Proof.CanElide(G.Mark, G.Mark.In.Length == 0 ? null : G.Mark.In[0],
            Hir[G.Join], G.Function, Hir, Stores, false, Used.Contains);
        internal void BeforeJump(Block block, Op op)
        {
            var node = new Node { Op = op, Type = op == Op.Load ? VT.I64 : VT.None,
                Addr = block.Nodes[^1].Addr - 1, Block = block,
                In = op == Op.Store ? [G.ReferenceStore.In[0], G.Input] : op == Op.Load ? [G.ReferenceStore.In[0]] : [] };
            if (op == Op.Call) node.Aux = new CallInfo { Target = 0x7777 };
            block.Nodes.Insert(block.Nodes.Count - 1, node);
        }
        internal void UsedReturn(bool phiCollection)
        {
            var projection = new Node { Op = Op.Proj, Type = VT.I64, In = [G.Mark], Block = G.Join };
            if (phiCollection) { projection.Block = G.Entry; G.Entry.Phis.Add(projection); }
            else G.Join.Nodes.Insert(G.Join.Nodes.IndexOf(G.Mark) + 1, projection);
            Used.Add(projection);
        }
    }
}
