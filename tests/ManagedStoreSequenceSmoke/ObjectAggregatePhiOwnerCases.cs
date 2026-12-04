using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedObjectAggregateStoreBarrierProof;

internal static partial class ObjectAggregateStoreCases
{
    private static void RunPhiOwnerCases()
    {
        int first = _checks, positive = 0, negative = 0;
        foreach (var settings in new (bool Protected, bool Parallel)[] { (false, false), (false, true), (true, true) })
        {
            var f = new PhiOwnerProofFixture(settings.Protected, settings.Parallel);
            Proof.Witness? witness = f.Record();
            Check(witness != null && f.Base.Match(witness), "typed Phi owner retains both different reference inputs and complete edge copies");
            Check(ReferenceEquals(f.Phi.In[0], f.LeftInput) && ReferenceEquals(f.Phi.In[1], f.RightInput) &&
                !ReferenceEquals(f.LeftInput, f.RightInput) &&
                f.Copies[0].Value is HArg { Index: -1 } && f.Copies[1].Value is HArg { Index: 1 },
                "proof never equates the two owner paths");
            positive++; _positive++;
        }
        foreach (var item in new (string Name, Action<PhiOwnerProofFixture> Change)[]
        {
            ("swapped native predecessor order", f => f.Base.Entry.Preds.Reverse()),
            ("swapped native Phi input order", f => Array.Reverse(f.Phi.In)),
            ("missing predecessor", f => f.Base.Entry.Preds.RemoveAt(0)),
            ("stale incoming native value", f => f.RightInput.Imm++),
            ("stale copy value", f => f.Copies[1].Value = f.Copies[0].Value),
            ("stale copy target", f => f.Copies[1].Target = new HLocal(new HVar { Type = f.Owner.Type! }) { Type = f.Owner.Type }),
            ("missing retained edge copy", f => f.RightHir.Statements.Remove(f.Copies[1])),
            ("wrong branch edge", f => ((HBranch)f.LeftHir.Statements[^1]).WhenTrue = f.RightHir),
            ("wrong edge jump", f => ((HJump)f.LeftEdge.Statements[^1]).Target = f.RightHir),
            ("copied predecessor map", f => f.Map[f.Left] = f.RightHir),
            ("owner address taken", f => f.Owner.Variable.AddressTaken = true),
            ("owner reassigned", f => f.Base.Hir.Statements.Insert(0, new HAssign(f.Owner, new HArg(-1) { Type = f.Owner.Type }))),
            ("owner address escaped", f => f.Base.Hir.Statements.Insert(0, new HEval(new HAddressOf(f.Owner)))),
            ("owner passed by reference", f => f.Escape()),
            ("source owner bypass edge", f => f.Left.Succs.Add(f.Base.Entry)),
            ("wrong destination root", f => f.Base.Lanes[0].Store.In[0].In[0] = f.RightInput),
            ("word store order changed", f => { var nodes = f.Base.Entry.Nodes; nodes.Remove(f.Base.Lanes[0].Store); nodes.Insert(nodes.IndexOf(f.Base.Mark), f.Base.Lanes[0].Store); }),
            ("source producer moved after store", f => { var nodes = f.Base.Entry.Nodes; nodes.Remove(f.Base.Producer); nodes.Insert(nodes.IndexOf(f.Base.Mark), f.Base.Producer); }),
            ("exception scope changed", f => f.Right.Scope = 0),
            ("managed scope changed", f => f.LeftEdge.Scope = 0),
            ("mapping contract revoked", f => f.Bound = false)
        })
        {
            var f = new PhiOwnerProofFixture(); Proof.Witness? witness = f.Record();
            Check(witness != null && f.Base.Match(witness), "Phi mutation setup: " + item.Name);
            item.Change(f);
            Check(!f.Base.Match(witness!), "Phi owner rejects " + item.Name);
            negative++; _negative++;
        }
        {
            var f = new PhiOwnerProofFixture(protectedRegion: true); Proof.Witness? witness = f.Record();
            Check(witness != null && f.Base.Match(witness), "protected Phi setup");
            f.Base.Body.TryRegions[0].HandlerEntry = f.Base.Hir;
            Check(!f.Base.Match(witness!), "Phi owner rejects changed exception handler mapping"); negative++; _negative++;
        }
        {
            var f = new PhiOwnerProofFixture(); f.Copies[0].Value = f.Copies[1].Value;
            Check(f.Record() == null, "Phi owner rejects an already stale original copy before capture"); negative++; _negative++;
        }
        {
            var f = new PhiOwnerProofFixture(materializedInput: true); Proof.Witness? witness = f.Record();
            Check(witness != null && f.Base.Match(witness), "original uncoalesced input materialization setup");
            f.InputDefinition!.Value = new HArg(-1) { Type = f.Owner.Type };
            Check(!f.Base.Match(witness!), "Phi owner rejects a stale predecessor source definition"); negative++; _negative++;
        }
        foreach (bool loadOnBothEdges in new[] { false, true })
        {
            var f = new PhiOwnerGraphFixture(loadOnBothEdges);
            string before = f.Base.Function.Dump();
            HMethod body = f.Base.Build();
            Check(before == f.Base.Function.Dump(), "Phi owner helper hook leaves all original MIR unchanged");
            CheckGraph(f.Base, body, accepted: true); _graphs++;
            Check(body.Blocks.SelectMany(b => b.Statements).Any(s => s is HBranch), "Phi owner branch remains in fresh HIR");
            if (!loadOnBothEdges) EmitPhiOwnerAndRun(f.Base, body);
        }
        Console.WriteLine($"OBJECT_PHI_OWNER_PASS positive={positive} negative={negative} checks={_checks - first}; actual_game_hits_not_claimed");
    }

    private sealed class PhiOwnerProofFixture
    {
        internal readonly ProofFixture Base = new(2);
        internal readonly Block Left = new() { Id = 1, Start = 0x900, End = 0x940 }, Right = new() { Id = 2, Start = 0x940, End = 0x980 };
        internal readonly HBlock LeftHir = new() { Id = 1 }, RightHir = new() { Id = 2 }, LeftEdge = new() { Id = 3 };
        internal readonly Node Phi, LeftInput, RightInput;
        internal readonly HLocal Owner;
        internal readonly HAssign[] Copies;
        internal readonly HAssign? InputDefinition;
        internal readonly Dictionary<Block, HBlock> Map;
        internal readonly Dictionary<(Node Phi, Block From), Proof.PhiOwnerCopy> Observations = [];
        internal bool Bound = true;

        internal PhiOwnerProofFixture(bool protectedRegion = false, bool parallelPhis = false, bool materializedInput = false)
        {
            TypeSig type = Base.Data.Base.Host.Sig, boolean = Base.Data.Base.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
            Base.Data.Caller.Parameters = [.. Base.Data.Caller.Parameters,
                new ParamDef { Position = 1, Name = "other", Type = type }, new ParamDef { Position = 2, Name = "choose", Type = boolean }];
            LeftInput = new Node { Op = Op.Param, Type = VT.I64, Imm = 0 };
            RightInput = new Node { Op = Op.Param, Type = VT.I64, Imm = 2 };
            var condition = new Node { Op = Op.Param, Type = VT.I1, Imm = 3 };
            Base.Function.Params[0] = LeftInput; Base.Function.Params[2] = RightInput; Base.Function.Params[3] = condition;
            Phi = Base.NativeOwner; Phi.Op = Op.Phi; Phi.Block = Base.Entry; Phi.In = [LeftInput, RightInput];
            Base.Entry.Phis.Add(Phi);
            Left.Succs.AddRange([Base.Entry, Right]); Right.Preds.Add(Left); Right.Succs.Add(Base.Entry);
            Base.Entry.Preds.AddRange([Left, Right]); Base.Function.Blocks.InsertRange(0, [Left, Right]);
            Left.Nodes.Add(new Node { Op = Op.Branch, Type = VT.None, Block = Left, Addr = 0x930, In = [condition] });
            Right.Nodes.Add(new Node { Op = Op.Jump, Type = VT.None, Block = Right, Addr = 0x970 });
            Owner = new HLocal(new HVar { Type = type }) { Type = type }; Base.Body.Locals.Add(Owner.Variable);
            Base.Target.Object = Owner;
            Copies = [new HAssign(new HLocal(Owner.Variable) { Type = type }, new HArg(-1) { Type = type }),
                new HAssign(new HLocal(Owner.Variable) { Type = type }, new HArg(1) { Type = type }) { Address = 0x970 }];
            HExpr branchCondition = new HArg(2) { Type = boolean };
            LeftHir.Statements.Add(new HBranch(branchCondition, LeftEdge, RightHir) { Address = 0x930 });
            LeftEdge.Statements.Add(Copies[0]); LeftEdge.Statements.Add(new HJump(Base.Hir));
            RightHir.Statements.Add(Copies[1]); RightHir.Statements.Add(new HJump(Base.Hir) { Address = 0x970 });
            Base.Body.Blocks.AddRange([LeftHir, RightHir, LeftEdge]);
            if (materializedInput)
            {
                var receiver = new Node { Op = Op.Param, Type = VT.I64, Imm = 0 }; Base.Function.Params[0] = receiver;
                LeftInput.Op = Op.Load; LeftInput.Block = Left; LeftInput.Addr = 0x924;
                LeftInput.In = [new Node { Op = Op.Add, Type = VT.I64,
                    In = [receiver, Base.Constant(Base.Data.Other.Offset)] }];
                Left.Nodes.Insert(0, LeftInput);
                var local = new HVar { Type = type }; Base.Body.Locals.Add(local);
                InputDefinition = new HAssign(new HLocal(local) { Type = type },
                    new HField { Object = new HArg(-1) { Type = type }, Field = Base.Data.Other,
                        DeclaringType = type, Type = type }) { Address = LeftInput.Addr };
                LeftHir.Statements.Insert(0, InputDefinition);
                Copies[0].Value = new HLocal(local) { Type = type };
            }
            Map = new() { [Left] = LeftHir, [Right] = RightHir, [Base.Entry] = Base.Hir };
            if (parallelPhis)
            {
                var extra = new Node { Op = Op.Phi, Type = VT.I32, Block = Base.Entry,
                    In = [new Node { Op = Op.Const, Type = VT.I32 }, new Node { Op = Op.Const, Type = VT.I32, Imm = 1 }] };
                Base.Entry.Phis.Add(extra);
            }
            if (protectedRegion) Protect();
            var epoch = TypedInterfaceIntegerSnapshot.Epoch.Capture(Base.Function)!;
            for (int i = 0; i < 2; i++)
            {
                Block from = i == 0 ? Left : Right;
                var copy = Proof.RecordPhiOwnerCopy(Base.Function, Base.Body, epoch, Phi, Phi.In[i], from, Base.Entry,
                    i, Owner.Variable, Copies[i], Copies[i].Value, i == 0 ? branchCondition : null,
                    Base.Layouts, () => Bound);
                Check(copy != null, "original Phi copy fixture observation"); Observations[(Phi, from)] = copy!;
            }
        }
        internal Proof.Witness? Record()
        {
            var owner = Proof.CapturePhiOwner(Base.Function, Base.Body, Phi, Owner, Base.Producer, Base.Mark,
                Map, Observations, () => Bound);
            if (owner == null) return null;
            return Proof.Record(Base.Function, new Cfg(Base.Function), Base.Body, Base.Hir, Base.Target, Phi,
                new Proof.Source(Base.Producer, Base.Invocation, Base.Abi, Base.Emitted, Base.Snapshot, Base.Produced),
                Base.Lanes, Base.Writes, Base.Layouts, Base.Data.Base.Model.Sigs, () => Bound && Base.Bound, owner);
        }
        internal void Escape()
        {
            var escape = new MethodDef { DeclaringType = Base.Data.Base.Host, Flags = 6 | MethodDef.Static,
                ReturnType = Base.Data.Void, Parameters = [new ParamDef { Position = 0, Type = Base.Data.Base.Model.Sigs.ByRef(Owner.Type!) }] };
            Base.Hir.Statements.Insert(0, new HEval(new HCall { Method = escape, Arguments = [Owner], Type = Base.Data.Void }));
        }
        private void Protect()
        {
            foreach (Block block in new[] { Left, Right, Base.Entry }) block.Scope = 0;
            foreach (HBlock block in new[] { LeftHir, RightHir, LeftEdge, Base.Hir }) block.Scope = 0;
            var gate = new Block { Id = 4, Start = 0x800, End = 0x820 };
            var handler = new Block { Id = 5, Start = 0x820, End = 0x840, Scope = 1 };
            var enter = new Node { Op = Op.Idiom, Type = VT.I1, Imm = (long)IdiomKind.TryEntry, Aux = 0, Block = gate };
            gate.Nodes.Add(enter); gate.Nodes.Add(new Node { Op = Op.Branch, Type = VT.None, Block = gate, Addr = 0x804, In = [enter] });
            gate.Succs.AddRange([handler, Left]); handler.Preds.Add(gate); Left.Preds.Add(gate);
            Base.Function.Blocks.Insert(0, gate); Base.Function.Blocks.Add(handler);
            Base.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = handler.Start });
            var gateHir = new HBlock { Id = 4 }; var handlerHir = new HBlock { Id = 5, Scope = 1 };
            gateHir.Statements.Add(new HJump(LeftHir)); handlerHir.Statements.Add(new HThrow(null));
            Base.Body.Blocks.AddRange([gateHir, handlerHir]); Map[gate] = gateHir; Map[handler] = handlerHir;
            var exception = new HVar { Type = Base.Data.Base.Model.FindType("System.Exception")!.Sig };
            Base.Body.Locals.Add(exception);
            Base.Body.TryRegions[0] = new HTryRegion { Index = 0, Outer = -1, Entry = LeftHir, HandlerEntry = handlerHir, Exception = exception };
        }
    }

    private sealed class PhiOwnerGraphFixture
    {
        internal readonly GraphFixture Base = new(2, returnResult: false);
        internal PhiOwnerGraphFixture(bool loadOnBothEdges)
        {
            Function function = Base.Function; Block join = function.Entry;
            var left = new Block { Id = 1, Start = 0x900, End = 0x940 };
            var right = new Block { Id = 2, Start = 0x940, End = 0x980 };
            function.Blocks.InsertRange(0, [left, right]); function.Address = 0x900;
            left.Succs.AddRange([join, right]); right.Preds.Add(left); right.Succs.Add(join); join.Preds.AddRange([left, right]);
            Node Add(Block block, Op op, VT type, params Node[] inputs)
            { Node node = function.NewNode(op, type, block, inputs); node.Addr = block.Start + (ulong)(block.Nodes.Count + 1) * 4; block.Nodes.Add(node); return node; }
            Node Constant(long value) { Node node = function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node; }
            Node receiver = function.Params[0];
            Node Address(Block block, int offset) => Add(block, Op.Add, VT.I64, receiver, Constant(offset));
            Node leftOwner = loadOnBothEdges ? Add(left, Op.Load, VT.I64, Address(left, Base.Data.Other.Offset)) : receiver;
            Node choose = Add(left, Op.Load, VT.I32, Address(left, Base.Data.Tail.Offset));
            Node zero = function.NewNode(Op.Const, VT.I32, null);
            Add(left, Op.Branch, VT.None, Add(left, Op.CmpNe, VT.I1, choose, zero));
            Node rightOwner = Add(right, Op.Load, VT.I64, Address(right, Base.Data.Other.Offset));
            Add(right, Op.Jump, VT.None);
            Node phi = function.NewNode(Op.Phi, VT.I64, join, leftOwner, rightOwner); join.Phis.Add(phi);
            foreach (Node node in join.Nodes)
                if (node.Op == Op.Add && node.In.Length == 2 && ReferenceEquals(node.In[0], receiver)) node.In[0] = phi;
        }
    }
}
