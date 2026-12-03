using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedJoinByRefStoreBarrierProof;

internal static class JoinByRefStoreCases
{
    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool value, string name) { checks++; if (!value) throw new InvalidOperationException("byref join: " + name); }
        void Accept(Fixture fixture, string name)
        { fixture.Capture(); Check(fixture.Match(), name); positive++; }
        void Before(string name, Action<Fixture> change, string shape = "local")
        { var f = new Fixture(shape); change(f); f.Capture(); Check(!f.Match(), name); negative++; }
        void After(string name, Action<Fixture> change, string shape = "local")
        {
            var f = new Fixture(shape); f.Capture(); Check(f.Match(), name + " initial witness");
            change(f); Check(!f.Match(), name); negative++;
        }
        Accept(new Fixture(), "same byref argument receives retained local/null");
        Accept(new Fixture("argument"), "same byref argument receives exact native reference argument");
        Accept(new Fixture("null"), "both incoming paths clear same GC slot");
        Accept(new Fixture("load"), "original typed byref load remains before store");
        Accept(new Fixture("call"), "original direct reference-return call remains before store");
        Accept(new Fixture("taken"), "original reference local read remains before store");
        var reordered = new Fixture(); reordered.G.Join.Preds.Reverse();
        Accept(reordered, "incoming list order does not change ownership");
        var scoped = new Fixture();
        scoped.G.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1 });
        foreach (Block b in scoped.G.Function.Blocks) b.Scope = 0;
        foreach (HBlock b in scoped.Hir.Values) b.Scope = 0;
        Accept(scoped, "same protected scope");

        Before("native pointer is not managed byref", f => f.Pointer.Type = f.G.Model.Sigs.Pointer(f.Object));
        Before("byref element is value type", f => f.Pointer.Type = f.G.Model.Sigs.ByRef(f.G.Model.Sigs.Primitive(Il2CppTypeEnum.I8)));
        Before("pointer annotation has different reference element", f => f.Pointer.Type = f.G.Model.Sigs.ByRef(f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String)));
        Before("target annotation differs from byref element", f => f.Target.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String));
        Before("pointer argument index differs", f => f.Pointer.Index = 0);
        Before("negative this index cannot name byref argument", f => f.Pointer.Index = -1);
        Before("pointer type differs from declared caller parameter", f => f.G.Caller.Parameters[3].Type = f.G.Model.Sigs.ByRef(f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String)));
        Before("same index different native Param identity", f => f.G.Function.Params[4] = new Node { Op = Op.Param, Imm = 4, Type = VT.I64 });
        Before("same native pointer wrong register", f => f.G.Destination.Imm = 3);
        Before("native pointer is narrowed", f => f.G.Destination.Type = VT.I32);
        Before("native pointer is undefined", f => f.G.Destination.Op = Op.Undef);
        Before("different native argument address", f => f.G.ReferenceStore.In[0].In[0] = f.G.Input);
        Before("nonzero native displacement", f => f.G.ReferenceStore.In[0].In[1].Imm = 8);
        Before("native store width is I32", f => f.Stored.Type = VT.I32);
        Before("native store has auxiliary memory contract", f => f.G.ReferenceStore.Aux = "atomic");
        Before("native store has direct result", f => f.G.ReferenceStore.Type = VT.I64);
        Before("native store is dead", f => f.G.ReferenceStore.Dead = true);
        Before("native store has no PC", f => f.G.ReferenceStore.Addr = 0);
        Before("managed store lost its original PC", f => f.Assignment.Address++);
        Before("nonzero bits cannot represent typed null", f => f.G.NullStore.In[1].Imm = 1);
        Before("generic caller owner remains unsupported", f => f.G.Owner.GenericParameters =
            [new GenericParam { Index = 900, Position = 0, OwnerType = f.G.Owner }]);
        Before("cached argument ABI slot changed", f => f.Abi.Params[f.OutAbiIndex] = f.Abi.Params[f.OutAbiIndex] with { Position = 3 });
        Before("cached argument ABI element changed", f => f.Abi.Params[f.OutAbiIndex] = f.Abi.Params[f.OutAbiIndex] with { Type = f.Object });
        Before("cached return ABI changed", f => f.Abi.ReturnSize = 4);
        Before("shared runtime ABI unsupported", f => f.Abi.UsesFullySharedRuntime = true);
        Before("source declaration differs", f => f.Variable.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String));
        Before("source binding names a different local", f => f.Binding = new HLocal(new HVar { Type = f.Object }) { Type = f.Object });
        Before("unproved opaque source", f => f.Assignment.Value = new HOpaque("unknown") { Type = f.Object });
        Before("source local is address-taken without original load", f => f.Variable.AddressTaken = true);
        Before("source call ABI narrowed", f => f.SourceAbi!.ReturnSize = 4, "call");
        Before("source call ABI missing", f => f.SourceAbi = null, "call");
        Before("source producer target differs", f => ((CallInfo)f.Stored.In[0].Aux!).Target++, "call");
        Before("source producer returns through other projection", f => f.Stored.Imm = CallResult.IntReturn2, "call");
        Before("source is virtual call", f => ((HCall)f.Value).Virtual = true, "call");
        Before("source has receiver-independent contract", f => ((HCall)f.Value).ReceiverIndependentTarget = f.G.Produce, "call");
        Before("source producer after effect", f => f.BetweenSourceAndStore(Op.Call), "call");
        Before("source read after unknown write", f => f.BetweenSourceAndStore(Op.Store), "load");
        Before("source address points to a different argument", f => f.Stored.In[0].In[0] = f.G.Destination, "load");
        Before("source read is partial", f => f.Stored.Type = VT.I32, "load");
        Before("source read has unsupported auxiliary", f => f.Stored.Aux = "volatile", "load");
        Before("source local read after write", f => f.BetweenSourceAndStore(Op.Store), "taken");
        Before("source local read belongs to another block", f => f.Stored.Block = f.G.Entry, "taken");

        After("byref native root changed", f => f.G.ReferenceStore.In[0].In[0] = f.G.Input);
        After("byref native root map changed", f => f.G.Function.Params[4] = new Node { Op = Op.Param, Imm = 4, Type = VT.I64 });
        After("byref source word changed", f => f.G.ReferenceStore.In[1] = f.G.Input);
        After("typed pointer expression replaced", f => f.Target.Pointer = new HArg(3) { Type = f.G.PointerType });
        After("same parameter index wrong pointer type", f => f.Pointer.Type = f.Object);
        After("target element changed", f => f.Target.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String));
        After("parameter raw Type changed", f => f.G.Caller.Parameters[3].Type = f.Object);
        After("parameter raw Position changed", f => f.G.Caller.Parameters[3].Position = 2);
        After("parameter raw Index changed", f => f.G.Caller.Parameters[3].Index++);
        After("parameter array identity changed", f => f.G.Caller.Parameters[3] =
            new ParamDef { Index = 3, Position = 3, Type = f.G.PointerType });
        After("ABI parameter slot changed", f => f.Abi.Params[f.OutAbiIndex] = f.Abi.Params[f.OutAbiIndex] with { Position = 5 });
        After("return ABI changed", f => f.Abi.ReturnSize = 4);
        After("caller flag changed", f => f.G.Caller.Flags |= MethodDef.Static);
        After("source local identity changed", f => ((HLocal)f.Value).Variable = new HVar { Type = f.Object });
        After("source local declaration changed", f => f.Variable.Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String));
        After("source local AddressTaken flipped", f => f.Variable.AddressTaken = true);
        After("source binding epoch changed", f => f.Bound = false);
        After("source producer removed from graph", f => f.G.Entry.Nodes.Remove(f.G.Source.In[0]));
        After("source producer call shape changed", f => ((CallInfo)f.G.Source.In[0].Aux!).Slots.Clear());
        After("source call metadata return changed", f => f.G.Produce.ReturnType = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String), "call");
        After("source call metadata parameters changed", f => f.G.Produce.Parameters = [], "call");
        After("source call native argument changed", f => f.Stored.In[0].In[0] = f.G.Destination, "call");
        After("source call argument expression changed", f => ((HCall)f.Value).Arguments[0] = new HConst(null, f.Object), "call");
        After("source call argument nested annotation changed", f => ((HCall)f.Value).Arguments[0].Type = f.G.Model.Sigs.Primitive(Il2CppTypeEnum.String), "call");
        After("source call ABI changed", f => f.SourceAbi!.ReturnSize = 4, "call");
        After("call-to-store intervening effect", f => f.BetweenSourceAndStore(Op.Call), "call");
        After("read-to-store intervening write", f => f.BetweenSourceAndStore(Op.Store), "load");
        After("address-taken local read-to-store intervening write", f => f.BetweenSourceAndStore(Op.Store), "taken");
        After("source managed byref pointer expression replaced", f => ((HDeref)f.Value).Pointer = new HArg(4) { Type = f.G.PointerType }, "load");
        After("source byref parameter type changed", f => f.G.Caller.Parameters[4].Type = f.Object, "load");
        After("captured store removed", f => f.G.Reference.Nodes.Remove(f.G.ReferenceStore));
        After("captured statement removed", f => f.Hir[f.G.Reference].Statements.RemoveAt(0));
        After("captured statement identity replaced", f => f.Hir[f.G.Reference].Statements[0] = new HAssign(f.Target, f.Value));
        After("predecessor HIR incomplete", f => f.Hir[f.G.Reference].Statements.RemoveAt(1));
        After("predecessor HIR edge targets another block", f => ((HJump)f.Hir[f.G.Reference].Statements[^1]).Target = f.Hir[f.G.Null]);
        After("extra predecessor HIR effect", f => f.Hir[f.G.Reference].Statements.Insert(1, new HEval(new HConst(null, f.Object))));
        After("extra predecessor native call", f => f.BeforeJump(Op.Call));
        After("extra predecessor native store", f => f.BeforeJump(Op.Store));
        After("extra predecessor native read", f => f.BeforeJump(Op.Load));
        After("missing predecessor witness", f => f.Proofs.Remove(f.G.NullStore));
        After("actual outside edge bypasses store", f =>
        { var block = new Block { Id = 10 }; block.Succs.Add(f.G.Join); f.G.Function.Blocks.Add(block); });
        After("cached Pred list misses actual edge", f => f.G.Join.Preds.Remove(f.G.Null));
        After("cached Pred list duplicates edge", f => f.G.Join.Preds[0] = f.G.Join.Preds[1]);
        After("native incoming edge removed", f => f.G.Reference.Succs.Clear());
        After("predecessor has two successor choices", f => f.G.Reference.Succs.Add(f.G.Entry));
        After("predecessor is no longer in function", f => f.G.Function.Blocks.Remove(f.G.Reference));
        After("wrong predecessor scope", f => f.G.Reference.Scope = 0);
        After("wrong HIR scope", f => f.Hir[f.G.Reference].Scope = 0);
        After("join scope changed", f => f.G.Join.Scope = 0);
        After("join native effect before marker", f => f.G.Join.Nodes.Insert(0, new Node { Op = Op.Call, Type = VT.None, Block = f.G.Join }));
        After("join HIR effect before marker", f => f.Hir[f.G.Join].Statements.Add(new HEval(new HConst(null, f.Object))));
        After("live join phi", f => f.G.Join.Phis.Add(new Node { Op = Op.Phi, Type = VT.I64 }));
        After("live predecessor phi", f => f.G.Reference.Phis.Add(new Node { Op = Op.Phi, Type = VT.I64 }));
        After("marker targets different native argument", f => f.G.Mark.In[0].In[0] = f.G.Input);
        After("marker targets different byte", f => f.G.Mark.In[0].In[1].Imm = 1);
        After("marker direct return value", f => f.G.Mark.Type = VT.I64);
        After("marker used return", f => f.UsedReturn(false));
        After("marker projection in another block Phi collection", f => f.UsedReturn(true));
        After("nonvoid tail marker", f => f.G.Mark.Op = Op.TailCall);
        After("indirect marker", f => ((CallInfo)f.G.Mark.Aux!).Indirect = true);
        After("intrinsic marker", f => ((CallInfo)f.G.Mark.Aux!).Intrinsic = "unknown");
        After("nonreturning marker", f => ((CallInfo)f.G.Mark.Aux!).NoReturn = true);
        After("marker extra argument", f => f.G.Mark.In = [.. f.G.Mark.In, f.G.Input]);
        After("marker wrong ABI slot", f => ((CallInfo)f.G.Mark.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        After("marker dead", f => f.G.Mark.Dead = true);
        After("marker missing native PC", f => f.G.Mark.Addr = 0);

        foreach (bool beforeRecapture in new[] { false, true })
        {
            var prefix = new Fixture(); TypeDef aggregate = prefix.PrecedingAggregate();
            Accept(prefix, "legal 8-byte preceding aggregate keeps the byref parameter in x5");
            Check(prefix.Layouts.SizeOf(aggregate.Sig).Size == 8 &&
                prefix.Abi.Params[prefix.OutAbiIndex].Position == 5, "original aggregate ABI baseline");
            aggregate.Sizes = new RawTypeSizes(32, -1, 0, 0);
            var fresh = new LayoutCalculator(prefix.G.Model);
            MethodAbi current = new Aapcs64Abi(prefix.G.Model, fresh).For(prefix.G.Caller, [], []);
            Check(fresh.SizeOf(aggregate.Sig).Size == 16 &&
                current.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 4).Position == 6,
                "current 16-byte aggregate really moves the byref parameter to x6");
            if (beforeRecapture) prefix.Capture();
            Check(!prefix.Match(), beforeRecapture ? "initial stale layout/ABI rejected" : "captured preceding aggregate epoch rejected");
            negative++;
        }

        foreach (uint word in new[] { 0xF9000080u, 0xF8000C80u })
        {
            var f = new Fixture(fallthrough: true, word: word);
            Accept(f, "byref original STR plus same-PC fallthrough Jump");
            Check(f.Proofs.TryGetValue(f.G.ReferenceStore, out var proof) && proof.Fallthrough?.Invoke() == true,
                "byref positive actually uses exact native fallthrough witness");
        }
        void FallthroughRejected(string name, Action<Fixture> change, bool after)
        {
            var f = new Fixture(fallthrough: true);
            if (after) { f.Capture(); Check(f.Match(), name + " initial witness"); }
            change(f);
            if (!after) f.Capture();
            Check(!f.Match(), name); negative++;
        }
        FallthroughRejected("byref physical gap", f => f.G.Join.Start += 4, false);
        FallthroughRejected("byref branch cannot be fallthrough STR", f => f.NativeWord(0x14000001u), false);
        FallthroughRejected("byref original raw instruction changes", f => f.NativeWord(0xF9000081u), true);
        FallthroughRejected("byref original block boundary changes", f => f.G.Reference.End += 4, true);
        FallthroughRejected("byref intervening read remains unsupported", f => f.BeforeJump(Op.Load), true);
        FallthroughRejected("byref actual second successor remains unsupported", f => f.G.Reference.Succs.Add(f.G.Entry), true);

        var graphs = JoinByRefStoreGraphCases.Run(Check);
        Console.WriteLine($"JOIN_BYREF_STORE_SMOKE_PASS positive={positive} negative={negative} hir_graphs={graphs.Graphs} generated_il_runtime_cases={graphs.Runtime} checks={checks}");
    }

    private sealed class Fixture
    {
        internal readonly JoinByRefStoreGraphCases.Fixture G;
        internal readonly byte[]? NativeBytes;
        internal readonly LayoutCalculator Layouts;
        internal MethodAbi Abi;
        internal MethodAbi? SourceAbi;
        internal readonly TypeSig Object;
        internal readonly HVar Variable;
        internal readonly HExpr Value;
        internal HExpr Binding;
        internal readonly HArg Pointer;
        internal readonly HDeref Target;
        internal readonly HAssign Assignment, NullAssignment;
        internal readonly Dictionary<Block, HBlock> Hir = [];
        internal readonly Dictionary<Node, Proof.Witness> Proofs = [];
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true;
        internal Node Stored => G.ReferenceStore.In[1];
        internal int OutAbiIndex => Abi.Params.FindIndex(p => p.Role == ParamRole.Argument && p.ArgumentIndex == Pointer.Index);
        internal Fixture(string shape = "local", bool fallthrough = false, uint word = 0xF9000080u)
        {
            ClosedAggregateCopyImage? image = null;
            if (fallthrough)
            {
                NativeBytes = new byte[0x100]; NativeWord(word);
                image = new ClosedAggregateCopyImage(NativeBytes, 0x1000);
            }
            G = new JoinByRefStoreGraphCases.Fixture(image: image, fallthrough: fallthrough);
            Object = G.Element;
            Variable = new HVar { Type = Object, Name = "source", Index = 0, AddressTaken = shape == "taken" };
            HExpr value = new HLocal(Variable) { Type = Object };
            if (shape == "argument") { value = new HArg(0) { Type = Object }; G.ReferenceStore.In[1] = G.Input; }
            if (shape == "null") { value = new HConst(null, Object); G.ReferenceStore.In[1] = G.Constant(0); }
            if (shape is "load" or "taken")
            {
                G.Caller.Parameters = [.. G.Caller.Parameters,
                    new ParamDef { Index = 4, Position = 4, Name = "source", Type = G.PointerType }];
                Node pointer = G.Base.Parameter(5); G.Base.Parameter(6);
                Node address = new() { Op = Op.Add, Type = VT.I64, Block = G.Reference, Addr = 0x1048, In = [pointer, G.Constant(0)] };
                Node load = new() { Op = Op.Load, Type = VT.I64, Block = G.Reference, Addr = 0x104C, In = [address] };
                G.Reference.Start = 0x1040; G.Reference.Nodes.InsertRange(0, [address, load]); G.ReferenceStore.In[1] = load;
                if (shape == "load") value = new HDeref(new HArg(4) { Type = G.PointerType }) { Type = Object };
            }
            if (shape == "call")
            {
                Node call = new() { Op = Op.Call, Type = VT.None, Block = G.Reference, Addr = 0x1048,
                    In = [G.Input, G.Constant(0), G.Constant(0)],
                    Aux = new CallInfo { Target = G.Produce.Address,
                        Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] } };
                Node result = new() { Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn, Block = G.Reference, Addr = 0x1048, In = [call] };
                G.Reference.Start = 0x1040; G.Reference.Nodes.InsertRange(0, [call, result]); G.ReferenceStore.In[1] = result;
                value = new HCall { Method = G.Produce, Type = Object, Arguments =
                    [new HArg(0) { Type = Object }, new HConst(false, G.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean))] };
            }
            Value = Binding = value;
            Pointer = new HArg(3) { Type = G.PointerType }; Target = new HDeref(Pointer) { Type = Object };
            Assignment = new HAssign(Target, value) { Address = G.ReferenceStore.Addr };
            NullAssignment = new HAssign(new HDeref(new HArg(3) { Type = G.PointerType }) { Type = Object },
                new HConst(null, Object)) { Address = G.NullStore.Addr };
            foreach (Block block in G.Function.Blocks) Hir[block] = new HBlock { Id = block.Id, Scope = block.Scope };
            Layouts = new(G.Model); var convention = new Aapcs64Abi(G.Model, Layouts);
            Abi = convention.For(G.Caller, [], []);
            if (shape == "call") SourceAbi = convention.For(G.Produce, [], []);
        }
        internal void NativeWord(uint word) => BitConverter.GetBytes(word).CopyTo(
            NativeBytes ?? throw new InvalidOperationException("fixture has no native STR backing"), 0x50);

        internal TypeDef PrecedingAggregate()
        {
            var type = new TypeDef { Index = G.Model.Types.Length, Name = "Prefix", Namespace = "JoinByRefFixture",
                Assembly = G.Owner.Assembly, Flags = 9, IsValueType = true,
                BaseType = G.Model.Types.Single(t => t.Namespace == "System" && t.Name == "ValueType").Sig,
                Sizes = new RawTypeSizes(24, -1, 0, 0) };
            type.Sig = G.Model.Sigs.TypeDef(type);
            var word = new FieldDef { Index = G.Model.Fields.Length, Name = "Word", DeclaringType = type,
                Type = G.Model.Sigs.Primitive(Il2CppTypeEnum.I8), Offset = 16, Attrs = 6 };
            type.Fields = [word]; G.Model.Types = [.. G.Model.Types, type]; G.Model.Fields = [.. G.Model.Fields, word];
            G.Caller.Parameters = [.. G.Caller.Parameters.Take(3),
                new ParamDef { Index = 3, Position = 3, Name = "prefix", Type = type.Sig },
                new ParamDef { Index = 4, Position = 4, Name = "output", Type = G.PointerType }];
            Pointer.Index = 4; ((HArg)((HDeref)NullAssignment.Target).Pointer).Index = 4;
            G.Function.Params[4] = new Node { Op = Op.Param, Type = VT.I64, Imm = 4 };
            G.Destination.Imm = 5; G.Function.Params[5] = G.Destination; G.Base.Parameter(6);
            Abi = new Aapcs64Abi(G.Model, Layouts).For(G.Caller, [], []);
            return type;
        }

        internal void Capture()
        {
            Proofs.Clear();
            foreach (var (store, assignment, binding, sourceAbi) in new[]
            {
                (G.NullStore, NullAssignment, NullAssignment.Value, (MethodAbi?)null),
                (G.ReferenceStore, Assignment, Binding, SourceAbi),
            })
            {
                Block native = store == G.NullStore ? G.Null : G.Reference; HBlock hir = Hir[native];
                hir.Statements.Clear(); hir.Statements.Add(assignment); HExpr originalBinding = binding;
                var proof = Proof.Record(store, assignment, binding, G.Caller, Abi, G.Function, hir,
                    G.Model, Layouts, sourceAbi, null, () => Bound &&
                        (ReferenceEquals(store, G.NullStore) || ReferenceEquals(Binding, originalBinding)));
                if (proof != null) Proofs[store] = proof;
                hir.Statements.Add(new HJump(Hir[G.Join]) { Address = native.Nodes[^1].Addr });
            }
        }
        internal bool Match() => Proof.CanElide(G.Mark, G.Mark.In[0], Hir[G.Join], G.Function, Hir, Proofs, false, Used.Contains);
        internal void BeforeJump(Op op)
        {
            var node = new Node { Op = op, Type = op == Op.Load ? VT.I64 : VT.None, Block = G.Reference, Addr = 0x1052 };
            node.In = op == Op.Load ? [G.ReferenceStore.In[0]] : op == Op.Store ? [G.ReferenceStore.In[0], G.Input] : [];
            if (op == Op.Call) node.Aux = new CallInfo { Target = 0x7777 };
            G.Reference.Nodes.Insert(G.Reference.Nodes.Count - 1, node);
        }
        internal void BetweenSourceAndStore(Op op)
        {
            var node = new Node { Op = op, Type = VT.None, Block = G.Reference, Addr = 0x104E,
                In = op == Op.Store ? [G.ReferenceStore.In[0], G.Input] : [],
                Aux = op == Op.Call ? new CallInfo { Target = 0x7777 } : null };
            G.Reference.Nodes.Insert(G.Reference.Nodes.IndexOf(G.ReferenceStore), node);
        }
        internal void UsedReturn(bool phis)
        {
            var projection = new Node { Op = Op.Proj, Type = VT.I64, In = [G.Mark], Block = phis ? G.Entry : G.Join };
            if (phis) G.Entry.Phis.Add(projection); else G.Join.Nodes.Insert(G.Join.Nodes.IndexOf(G.Mark) + 1, projection);
            Used.Add(projection);
        }
    }
}
