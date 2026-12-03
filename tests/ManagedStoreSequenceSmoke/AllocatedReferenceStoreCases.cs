using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

// Source-only fixtures for the central run. They adapt the existing normalized
// metadata-store fixture; they are not a claim of an original-method recovery.
internal static class AllocatedReferenceStoreCases
{
    internal static void Run()
    {
        int checks = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); checks++; }
        foreach (bool instance in new[] { false, true })
        foreach (bool claimed in new[] { false, true })
        {
            var f = new AllocatedReferenceStoreFixture(instance, claimed);
            Node[] nodes = f.F.Block.Nodes.ToArray(); HStmt[] statements = f.F.Hir.Statements.ToArray();
            Check(f.HasAllocatedSource && f.Match(), "retained allocation source: instance=" + instance + ", claim=" + claimed);
            Check(nodes.SequenceEqual(f.F.Block.Nodes) && statements.SequenceEqual(f.F.Hir.Statements) &&
                ReferenceEquals(f.Symbol.Allocation, f.Allocation) &&
                f.F.Hir.Statements.Contains(f.Constructor) && f.F.Hir.Statements.Contains(f.F.Assignment),
                "source proof retains the allocation, constructor and typed reference store");
            Check(f.Symbol.Claims.Count == (claimed ? 1 : 0), "the existing allocation settlement state is not rewritten");
        }

        void Reject(string label, Action<AllocatedReferenceStoreFixture> change, bool rebuild = false)
        {
            foreach (bool instance in new[] { false, true })
            {
                var f = new AllocatedReferenceStoreFixture(instance); change(f); if (rebuild) f.Record();
                Check(!f.Match(), label + ": instance=" + instance);
            }
        }
        Reject("unfinished allocation is outside this source rule", f => f.Symbol.Constructed = false);
        Reject("a constructor shared across branches is outside this source rule", f => f.Symbol.Shared = true);
        Reject("an allocation copied before construction is outside this source rule", f => f.Symbol.CopiedEarly = true);
        Reject("a local whose address escaped is not the retained immutable reference", f => f.Variable.AddressTaken = true);
        Reject("settlement must not have already removed the raw allocation", f => f.Symbol.Allocation = null);
        Reject("the retained allocation statement cannot disappear", f => f.F.Hir.Statements.Remove(f.Allocation));
        Reject("the allocation must precede the exact store", f =>
        {
            f.F.Hir.Statements.Remove(f.Allocation); f.F.Hir.Statements.Add(f.Allocation);
        });
        Reject("the allocation HIR address must still name its native call", f => f.Allocation.Address += 4);
        Reject("an arbitrary type operation is not the retained allocation", f => f.Expression.Op = HTypeOp.Default);
        Reject("the allocation target cannot change variables", f =>
            f.Allocation.Target = new HLocal(new HVar { Type = f.F.Owner }) { Type = f.F.Owner });
        Reject("the local's concrete reference type is frozen", f => f.Variable.Type = f.F.Data.Text);
        Reject("the allocated type cannot become a bare generic parameter", f => f.Expression.Target = f.F.Data.Parameter);
        Reject("an interface annotation is not an allocated concrete class", f => f.F.Data.Owner.Flags |= 0x20);
        Reject("the retained store cannot read a different local", f =>
            f.F.Assignment.Value = new HLocal(new HVar { Type = f.F.Owner }) { Type = f.F.Owner });
        Reject("a source binding cannot silently change semantic kind", f =>
            f.F.Semantics[f.F.Projection] = new SVal(new HLocal(f.Variable) { Type = f.F.Owner }));
        Reject("a new allocation symbol is not the captured source", f =>
            f.F.Semantics[f.F.Projection] = new SNewObject(f.F.Owner, f.Variable)
                { Constructed = true, Allocation = f.Allocation });
        Reject("allocator target changes cannot hide behind the old source symbol", f =>
            ((CallInfo)f.Allocator.Aux!).Target += 4);
        Reject("allocator argument position is exact", f => ((CallInfo)f.Allocator.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("allocator input identity is frozen", f =>
            f.Allocator.In = [new Node { Op = Op.Const, Type = VT.I64, Imm = 0x7000 }]);
        Reject("allocator dependency contents are frozen", f => f.Allocator.In[0].Imm += 8);
        Reject("indirect calls are not the known ObjectNew helper", f => ((CallInfo)f.Allocator.Aux!).Indirect = true);
        Reject("the source return lane stays pointer width", f => f.F.Projection.Type = VT.I32);
        Reject("the source projection stays in the proved block", f => f.F.Projection.Block = f.F.Other);
        Reject("the original allocator stays in the proved block", f => f.Allocator.Block = f.F.Other);
        Reject("a live call after the store is not crossed", f => f.F.Insert(new Node
            { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x1F4CF68 } }));
        Reject("an ordinary read after the store is not crossed", f => f.F.Insert(new Node
            { Op = Op.Load, Type = VT.I64, In = [f.F.Store.In[0]] }));
        Reject("another managed effect after the store is not crossed", f =>
            f.F.Hir.Statements.Add(new HEval(new HOpaque("later_effect"))));
        Reject("missing ObjectNew classification is not inferred from the HLocal", f =>
            f.F.Analysis.Helpers.Add(AllocatedReferenceStoreFixture.ObjectNew,
                new HelperInfo(HelperKind.None, 1, false, true, "unknown")), true);
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("live marker return lane " + lane + " is preserved", f => f.F.LiveProjection(lane));

        var siblings = new AllocatedReferenceStoreFixture(instance: true); siblings.ScalarSiblings();
        Check(siblings.HasAllocatedSource && siblings.Match(), "scalar siblings retain the earlier allocation source witness");
        siblings.Variable.AddressTaken = true;
        Check(!siblings.Match(), "the earlier allocation witness is rechecked after scalar sibling stores");
        siblings = new AllocatedReferenceStoreFixture(instance: true); siblings.ScalarSiblings();
        ((CallInfo)siblings.Allocator.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1);
        Check(!siblings.Match(), "scalar sibling propagation cannot drop allocator ABI provenance");
        Console.WriteLine($"ALLOCATED_REFERENCE_STORE_SMOKE_PASS checks={checks}");
    }
}

internal sealed class AllocatedReferenceStoreFixture
{
    internal const ulong ObjectNew = 0x1F2D9E0;
    internal readonly MetadataStaticStoreFixture F = new(record: false);
    internal readonly bool Instance;
    internal readonly HVar Variable;
    internal readonly HTypeExpr Expression;
    internal readonly HAssign Allocation;
    internal readonly SNewObject Symbol;
    internal readonly HStmt Constructor;
    internal readonly Node Allocator;
    private readonly HArg? _root;
    private readonly Node? _nativeRoot;

    internal AllocatedReferenceStoreFixture(bool instance = false, bool claimed = false)
    {
        Instance = instance;
        F.Data.Generic.Flags = 0; F.Data.Generic.Constraints = [];
        TypeSig empty = F.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        F.Caller.Name = ".cctor"; F.Caller.ReturnType = empty;
        F.CallerAbi.Known = true; F.CallerAbi.Return = ReturnKind.Void;
        F.CallerAbi.ReturnType = empty; F.CallerAbi.ReturnSize = 0; F.CallerAbi.ReturnCount = 0;
        F.Target.Field.Type = F.Target.Type = F.Owner;
        Variable = new HVar { Index = 10, Name = "allocated", Type = F.Owner };
        F.Assignment.Value = new HLocal(Variable) { Type = F.Owner };
        Allocator = F.Projection.In[0];
        Allocator.Aux = new CallInfo { Target = ObjectNew, Slots = [new(ArgSlotKind.IntReg, 0)] };
        F.Analysis.Helpers.Add(ObjectNew, new HelperInfo(HelperKind.ObjectNew, 1, false, true, "known ObjectNew"));
        F.Builder.ChosenCalls.Remove(Allocator);
        Expression = new HTypeExpr(HTypeOp.Allocate, F.Owner, null) { Type = F.Owner };
        Allocation = new HAssign(new HLocal(Variable) { Type = F.Owner }, Expression) { Address = Allocator.Addr };
        Symbol = new SNewObject(F.Owner, Variable) { Constructed = true, Allocation = Allocation };
        F.Semantics[F.Projection] = Symbol;
        var constructor = new MethodDef { Index = 2, Name = ".ctor", DeclaringType = F.Data.Owner, Flags = 6, ReturnType = empty };
        F.Data.Owner.Methods = [F.Caller, constructor];
        var nativeConstructor = new Node { Op = Op.Call, Type = VT.None, Addr = F.Store.Addr - 4, Block = F.Block,
            In = [F.Projection, new Node { Op = Op.Const, Type = VT.I64 }],
            Aux = new CallInfo { Target = 0x8000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] } };
        F.Block.Nodes.Insert(F.Block.Nodes.IndexOf(F.Store), nativeConstructor);
        var onRaw = new HCall { Method = constructor, DeclaringType = F.Owner,
            This = new HLocal(Variable) { Type = F.Owner }, Type = empty };
        if (claimed)
        {
            var made = new HAssign(new HLocal(Variable) { Type = F.Owner }, new HNewObject
                { Constructor = constructor, DeclaringType = F.Owner, Type = F.Owner }) { Address = nativeConstructor.Addr };
            Symbol.Claims.Add((F.Hir, made, onRaw)); Symbol.ClaimSites.Add((F.Block, 1)); Constructor = made;
        }
        else Constructor = new HEval(onRaw) { Address = nativeConstructor.Addr };
        F.Hir.Statements.InsertRange(0, [Allocation, Constructor]);
        if (instance)
        {
            TypeSig i4 = F.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I4), i8 = F.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            F.Caller.Name = "PutAllocated";
            F.Caller.Parameters = [new ParamDef { Position = 0, Type = F.Owner },
                new ParamDef { Position = 1, Type = i4 }, new ParamDef { Position = 2, Type = i8 }];
            F.CallerAbi.Params.Clear();
            F.CallerAbi.Params.Add(new(ParamRole.Argument, 0, F.Owner, PassKind.Integer, 0, false, 8));
            F.CallerAbi.Params.Add(new(ParamRole.Argument, 1, i4, PassKind.Integer, 1, false, 4));
            F.CallerAbi.Params.Add(new(ParamRole.Argument, 2, i8, PassKind.Integer, 2, false, 8));
            F.CallerAbi.Params.Add(new(ParamRole.MethodInfo, -1, null, PassKind.Integer, 3, false, 8));
            F.MethodInfo.Imm = F.Function.Regs.IntArgs[3];
            _root = new HArg(0) { Type = F.Owner };
            _nativeRoot = new Node { Op = Op.Param, Type = VT.I64, Imm = F.Function.Regs.IntArgs[0] };
            F.Function.Params[F.Function.Regs.IntArgs[0]] = _nativeRoot;
            F.Function.Params[F.Function.Regs.IntArgs[3]] = F.MethodInfo;
            F.Semantics[_nativeRoot] = new SVal(_root);
            foreach (Node node in F.StoreLoads.Concat(F.Reloads)) F.Block.Nodes.Remove(node);
            F.Target.Object = _root; F.Target.Field.Attrs = (ushort)(F.Target.Field.Attrs & ~FieldDef.Static); F.Target.Field.Offset = 16;
            F.Data.Owner.Fields = [F.Target.Field,
                new FieldDef { Index = 51, Name = "Count", DeclaringType = F.Data.Owner, Type = i4, Offset = 24, Attrs = 6 },
                new FieldDef { Index = 52, Name = "Epoch", DeclaringType = F.Data.Owner, Type = i8, Offset = 32, Attrs = 6 }];
            F.Data.Owner.Sizes = new RawTypeSizes(40, 40, 0, 0);
            F.Store.In[0] = F.At(_nativeRoot, 16); F.Marker.In[0] = F.At(_nativeRoot, 16);
        }
        Record();
    }

    private ManagedStoreBarrierProof.Witness? InstanceWitness =>
        (ManagedStoreBarrierProof.Witness?)typeof(HirBuilder).GetField("_managedStoreBarrier", Program.Private)!.GetValue(F.Builder);
    private MetadataStaticStoreBarrierProof.Witness? StaticWitness =>
        (MetadataStaticStoreBarrierProof.Witness?)typeof(HirBuilder).GetField("_metadataStaticStoreBarrier", Program.Private)!.GetValue(F.Builder);
    internal bool HasAllocatedSource => Instance ? InstanceWitness is { ParametricReferenceStore: not null, AllocatedSource: not null } :
        StaticWitness?.AllocatedSource != null;
    internal void Record() => F.Record();
    internal bool Match()
    {
        if (!Instance) return F.Match();
        var uses = (Dictionary<Node, List<Node>>)typeof(HirBuilder).GetField("_uses", Program.Private)!.GetValue(F.Builder)!;
        return ManagedStoreBarrierProof.CanElide(InstanceWitness, F.Marker, F.Marker.In[0], F.Hir, true,
            node => uses.TryGetValue(node, out List<Node>? consumers) && consumers.Count != 0);
    }

    internal void ScalarSiblings()
    {
        if (!Instance) throw new InvalidOperationException("instance fixture required");
        FieldDef[] siblings = F.Data.Owner.Fields.Skip(1).ToArray();
        Record();
        for (int i = 0; i < siblings.Length; i++)
        {
            FieldDef field = siblings[i]; var value = new HArg(i + 1) { Type = field.Type };
            var bits = new Node { Op = Op.Param, Type = i == 0 ? VT.I32 : VT.I64, Imm = F.Function.Regs.IntArgs[i + 1] };
            F.Function.Params[F.Function.Regs.IntArgs[i + 1]] = bits;
            F.Semantics[bits] = new SVal(value);
            var store = new Node { Op = Op.Store, Type = VT.None, Block = F.Block, Addr = F.Store.Addr + 4UL * (ulong)(i + 1),
                In = [F.At(_nativeRoot!, field.Offset), bits] };
            var target = new HField { Object = _root, DeclaringType = F.Owner, Field = field, Type = field.Type };
            var assignment = new HAssign(target, value) { Address = store.Addr };
            F.Block.Nodes.Insert(F.Block.Nodes.IndexOf(F.Marker), store); F.Hir.Statements.Add(assignment);
            var previous = HirBuilder.OwnParameters; var layouts = F.Analysis.Layouts.ReferenceParameters;
            (HirBuilder.OwnParameters, F.Analysis.Layouts.ReferenceParameters) = ([F.Data.Generic], [F.Data.Generic]);
            try { typeof(HirBuilder).GetMethod("RecordManagedStoreBarrier", Program.Private)!.Invoke(F.Builder, [store, assignment]); }
            finally { (HirBuilder.OwnParameters, F.Analysis.Layouts.ReferenceParameters) = (previous, layouts); }
        }
    }
}
