using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class WholeInterfaceOwnedFieldReadCases
{
    private sealed record Case(Fixture F, Node Owner, Node Earlier, Node Read, Node Address,
        Node Stage, FieldDef Value, FieldDef Prior, FieldDef Next, FieldDef Protocol,
        bool Reference, bool ByRef, bool FieldReceiver);

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (bool reference in new[] { false, true })
        {
            Case c = Prepare(reference: reference);
            HMethod body = Positive(reference ? "owned-reference-read" : "owned-i64-read", c);
            runtime += Runtime(c, body); positive++;
        }
        {
            Case c = Prepare(reference: true, byRef: true, fieldReceiver: true);
            Positive("exact-byref-context-snapshot-prior-protocol-read", c); positive++;
        }
        {
            Case c = Prepare(reference: true, materializedEarlier: true);
            Positive("original-materialized-earlier-read", c); positive++;
        }
        {
            Case c = Prepare();
            c.F.Dispatch.In[2] = c.F.Argument;
            Node destination = c.F.Insert(c.F.Join.Terminator!, Op.Add, VT.I64, c.Owner, c.F.Constant(c.F.Join, 24));
            c.F.Insert(c.F.Join.Terminator!, Op.Store, VT.None, destination, c.Read);
            Positive("original-read-retained-for-later-store", c); positive++;
        }
        {
            Case c = Prepare(); MoveEarlierToPredecessor(c, bypass: false);
            Positive("successful-owner-dereference-in-dominating-block", c); positive++;
        }
        {
            Case c = Prepare(reference: true, projectedOwner: true);
            Positive("exact-materialized-selected-call-return-owner", c); positive++;
        }
        {
            Case c = Prepare(narrow: true);
            Positive("original-i32-field-with-retained-sign-extension", c); positive++;
        }
        {
            Case c = Prepare();
            Node badAddress = c.F.Insert(c.Earlier, Op.Add, VT.I64, c.Owner, c.F.Constant(c.F.Start, 16));
            Node unused = c.F.Insert(c.Earlier, Op.Load, VT.I64, badAddress);
            NormalizeStartPcs(c.F);
            HirBuilder builder = Build(c, out _);
            TypedInterfaceManagedFieldRead proof = ManagedReads(builder).Single(p => ReferenceEquals(p.Load, c.Read));
            Program.Check(proof.Unchanged(), "later valid witness survives earlier unused-read candidate refusal");
            unused.Addr += 1;
            Program.Check(proof.Unchanged(), "rejected candidate native stamp does not leak into successful binder closure");
            // The whole graph epoch independently refuses this later native mutation.
            string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
                "shared-read rollback does not bypass whole-function frozen epoch");
            positive++; negative++;
        }

        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("unused-earlier-native-load-is-not-executed-hir-evidence", c => c.Stage.In[0] = c.F.Function.Params[1]),
            ("another-owner-is-not-an-alias-witness", c =>
            {
                var f = c.F;
                f.Caller.Parameters = [.. f.Caller.Parameters,
                    new ParamDef { Position = 3, Name = "other", Type = f.Payload.Sig }];
                var other = new Node { Id = f.Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = 3 };
                f.Function.Params[3] = other; c.Earlier.In[0].In[0] = other;
            }),
            ("no-earlier-read-on-bypass-path", c => MoveEarlierToPredecessor(c, bypass: true)),
            ("nonordinary-native-read-annotation", c => c.Read.Aux = new object()),
            ("ordering-intrinsic-after-read-remains-an-effect", c =>
            {
                Node barrier = c.F.Insert(c.F.Start.Terminator!, Op.Call, VT.None);
                barrier.Aux = new CallInfo { Intrinsic = "memory_barrier", Slots = [] };
            }),
            ("intervening-user-call-is-not-made-pure", c =>
            {
                Node effect = c.F.Insert(c.F.Start.Terminator!, Op.Call, VT.None, c.F.Function.Params[1]);
                effect.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("incomplete-eh-cannot-authorize-readability", c =>
                c.F.Function.Problems.Add("exception handling not reconstructed: owned-read fixture"))
        })
        {
            Case c = Prepare(); item.Change(c); Refuse(item.Name, c); negative++;
        }
        {
            Case c = Prepare(reference: true, byRef: true, fieldReceiver: true);
            // A fresh load through the same byref address is a different owner value.
            // There is no successful dereference of that second snapshot before Klass.
            Node freshOwner = c.F.Insert(c.F.Klass, Op.Load, VT.I64, c.F.PayloadNode);
            c.Address.In[0] = freshOwner; NormalizeStartPcs(c.F);
            Refuse("same-field-text-on-another-byref-reload", c); negative++;
        }
        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("i32-zero-offset-alias-feeding-phi-is-not-an-immutable-read", c =>
            {
                Node zero = c.F.Insert(c.F.Start.Terminator!, Op.Const, VT.I32);
                Node alias = c.F.Insert(c.F.Start.Terminator!, Op.Add, VT.I32, c.Read, zero);
                var phi = new Node { Id = c.F.Function.NextId++, Op = Op.Phi, Type = VT.I32,
                    Block = c.F.Join, In = [alias, alias] };
                c.F.Join.Phis.Add(phi); NormalizeStartPcs(c.F);
            }),
            ("i32-load-cannot-bind-an-eight-byte-field", c => c.Value.Type = c.F.Long)
        })
        {
            Case c = Prepare(narrow: true); item.Change(c);
            HirBuilder builder = Build(c, out _);
            Program.Check(!ManagedReads(builder).Any(p => ReferenceEquals(p.Load, c.Read)),
                item.Name + ": the shared binder itself refuses the invalid scalar read");
            string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
                item.Name + ": refusal leaves the original graph untouched");
            negative++;
        }
        {
            Case c = Prepare(narrow: true); HirBuilder builder = Build(c, out _);
            TypedInterfaceManagedFieldRead proof = ManagedReads(builder).Single(p => ReferenceEquals(p.Load, c.Read));
            Program.Check(proof.Unchanged(), "i32 read has an original unique native owner before mutation");
            c.F.Join.Nodes.Insert(0, c.Read);
            Program.Check(!proof.Unchanged(), "duplicate native membership invalidates the scalar read witness itself");
            string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
                "duplicate native scalar read membership cannot be rewritten");
            negative++;
        }

        foreach (var item in new (string Name, Action<Case, HirBuilder, HMethod, HField> Change)[]
        {
            ("stale-field-offset", (c, b, h, field) => field.Field.Offset += 1),
            ("stale-field-type", (c, b, h, field) => field.Field.Type = c.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4)),
            ("stale-field-static-flag", (c, b, h, field) => field.Field.Attrs |= FieldDef.Static),
            ("lost-model-field-membership", (c, b, h, field) => c.F.Model.Fields[field.Field.Index] = c.Prior),
            ("changed-managed-field-owner", (c, b, h, field) => field.Object = new HArg(0) { Type = c.F.Interface.Sig }),
            ("changed-owner-argument-index", (c, b, h, field) => ((HArg)field.Object!).Index = 0),
            ("changed-read-statement-pc", (c, b, h, field) =>
                h.Blocks.SelectMany(x => x.Statements).OfType<HAssign>().Single(x => ReferenceEquals(x.Value, field)).Address++),
            ("lost-earlier-selected-call", (c, b, h, field) => b.ChosenCalls.Remove(c.Stage)),
            ("changed-earlier-return-abi", (c, b, h, field) => b.ChosenCalls[c.Stage].Abi.Return = ReturnKind.Void),
            ("changed-earlier-call-field-argument", (c, b, h, field) =>
                Program.Expressions(h).OfType<HCall>().Single(x => ReferenceEquals(x.Method, c.F.Stage)).Arguments[0] = new HArg(1) { Type = c.F.Long }),
            ("removed-earlier-completed-statement", (c, b, h, field) =>
            {
                HCall call = Program.Expressions(h).OfType<HCall>().Single(x => ReferenceEquals(x.Method, c.F.Stage));
                HBlock block = h.Blocks.Single(x => x.Statements.Any(s =>
                    s is HEval e && ReferenceEquals(e.Expression, call) || s is HAssign a && ReferenceEquals(a.Value, call)));
                block.Statements.RemoveAll(s => s is HEval e && ReferenceEquals(e.Expression, call) ||
                    s is HAssign a && ReferenceEquals(a.Value, call));
            }),
            ("reordered-original-hir-field-and-call", (c, b, h, field) =>
            {
                HAssign read = h.Blocks.SelectMany(x => x.Statements).OfType<HAssign>().Single(x => ReferenceEquals(x.Value, field));
                HBlock block = h.Blocks.Single(x => x.Statements.Contains(read));
                block.Statements.Remove(read); block.Statements.Insert(0, read);
            }),
            ("changed-native-read-owner", (c, b, h, field) => c.Address.In[0] = c.F.ReceiverNode),
            ("changed-native-earlier-address", (c, b, h, field) => c.Earlier.In[0] = c.F.ReceiverNode),
            ("changed-native-read-pc", (c, b, h, field) => c.Read.Addr += 4),
            ("changed-native-scope", (c, b, h, field) => c.F.Start.Scope = 0)
        })
        {
            Case c = Prepare(); HirBuilder builder = Build(c, out HMethod body);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 &&
                ManagedReads(builder).Any(p => ReferenceEquals(p.Load, c.Read) && p.Unchanged()),
                item.Name + ": actual builder captures the exact original typed read");
            HField field = Program.Expressions(body).OfType<HField>().Single(x => ReferenceEquals(x.Field, c.Value));
            item.Change(c, builder, body, field); string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
                item.Name + ": stale proof preserves the current native graph without rewrites");
            negative++;
        }
        Console.WriteLine($"WHOLE_INTERFACE_OWNED_FIELD_READ_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Case Prepare(bool reference = false, bool byRef = false, bool fieldReceiver = false,
        bool materializedEarlier = false, bool projectedOwner = false, bool narrow = false)
    {
        var f = new Fixture();
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        FieldDef Field(string name, TypeSig type, int offset)
        {
            var field = new FieldDef { Index = f.Model.Fields.Length, Name = name, Type = type,
                DeclaringType = f.Payload, Offset = offset, Attrs = 6 };
            f.Model.Fields = [.. f.Model.Fields, field]; return field;
        }
        TypeSig valueType = narrow ? f.Model.Sigs.Primitive(Il2CppTypeEnum.I4) : f.Long;
        if (narrow) f.Invoke.Parameters[0].Type = valueType;
        FieldDef value = Field("Value", valueType, 16), prior = Field("Prior", f.Long, 24),
            next = Field("Next", f.Payload.Sig, 32), protocol = Field("Protocol", f.Interface.Sig, 40);
        f.Payload.Fields = [value, prior, next, protocol];
        Node stage = f.Argument.In[0]; Node owner = f.PayloadNode;
        if (byRef)
        {
            f.Caller.Parameters[2].Type = f.Model.Sigs.ByRef(f.Payload.Sig);
            owner = f.Insert(stage, Op.Load, VT.I64, f.PayloadNode);
        }
        if (projectedOwner)
        {
            var factory = new MethodDef { Index = f.Model.Methods.Length, Name = "MakeOwner", DeclaringType = f.Host,
                Flags = 6 | MethodDef.Static, ReturnType = f.Payload.Sig, Address = 0x7100,
                Parameters = [new ParamDef { Position = 0, Name = "input", Type = f.Payload.Sig }] };
            f.Model.Methods = [.. f.Model.Methods, factory]; f.Host.Methods = [f.Caller, f.Stage, factory];
            f.Model.MethodsByAddress[factory.Address] = [factory];
            Node call = f.Insert(stage, Op.Call, VT.None, f.PayloadNode);
            call.Aux = new CallInfo { Target = factory.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
            owner = f.Insert(stage, Op.Proj, VT.I64, call); owner.Imm = CallResult.IntReturn;
        }
        Node earlierAt = fieldReceiver ? f.Klass : stage;
        Node oldOffset = f.Insert(earlierAt, Op.Const, VT.I64); oldOffset.Imm = fieldReceiver ? 40 : 24;
        Node oldAddress = f.Insert(earlierAt, Op.Add, VT.I64, owner, oldOffset);
        Node earlier = f.Insert(earlierAt, Op.Load, VT.I64, oldAddress);
        if (!fieldReceiver) stage.In[0] = earlier;
        else
        {
            foreach (Node node in f.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
                for (int i = 0; i < node.In.Length; i++)
                    if (ReferenceEquals(node.In[i], f.ReceiverNode)) node.In[i] = earlier;
        }
        Node offset = f.Insert(f.Count, Op.Const, VT.I64); offset.Imm = reference ? 32 : 16;
        Node address = f.Insert(f.Count, Op.Add, VT.I64, owner, offset);
        Node read = f.Insert(f.Count, Op.Load, narrow ? VT.I32 : VT.I64, address);
        if (reference) f.Dispatch.In[3] = read;
        else
        {
            f.Dispatch.In[2] = narrow ? f.Insert(f.Dispatch, Op.SExt, VT.I64, read) : read;
            f.Dispatch.In[3] = owner;
        }
        if (materializedEarlier) f.Dispatch.In[2] = earlier;
        // Keep the original Stage result observable. This fixture proves the
        // retained original call statement, without relying on cleanup replacing
        // a dead result assignment with a different HEval wrapper.
        Node ret = f.Join.Terminator!;
        ret.In[0] = f.Insert(ret, Op.Add, VT.I64, ret.In[0], f.Argument);
        NormalizeStartPcs(f);
        return new(f, owner, earlier, read, address, stage, value, prior, next, protocol, reference, byRef, fieldReceiver);
    }

    private static void NormalizeStartPcs(Fixture f)
    {
        for (int i = 0; i < f.Start.Nodes.Count; i++) f.Start.Nodes[i].Addr = f.Start.Start + (ulong)(4 * i);
    }

    private static void MoveEarlierToPredecessor(Case c, bool bypass)
    {
        Fixture f = c.F;
        // This variant uses the incoming owner, so all moved operands are either
        // parameters or part of this exact earlier load/call slice.
        Node[] slice = [c.Earlier.In[0].In[1], c.Earlier.In[0], c.Earlier, c.Stage, f.Argument];
        var prior = new Block { Id = 6, Start = 0xFF00, End = 0xFF80 };
        foreach (Node n in slice)
        {
            f.Start.Nodes.Remove(n); n.Block = prior; n.Addr = prior.Start + (ulong)(4 * prior.Nodes.Count); prior.Nodes.Add(n);
        }
        f.Add(prior, Op.Jump, VT.None); prior.Succs.Add(f.Start); f.Start.Preds.Add(prior);
        f.Function.Blocks.Insert(0, prior); f.Function.Address = prior.Start;
        if (bypass)
        {
            f.Dispatch.In[2] = c.Read;
            // Do not require a value produced only on the other branch. This
            // negative isolates absence of an owner proof on the bypass path.
            Node ret = f.Join.Terminator!, sum = f.Join.Terminator!.In[0];
            ret.In[0] = sum.In[0]; f.Join.Nodes.Remove(sum);
            var entry = new Block { Id = 7, Start = 0xFE00, End = 0xFE40 };
            Node zero = f.Constant(entry, 0);
            Node condition = f.Add(entry, Op.CmpEq, VT.I1, f.Function.Params[1], zero);
            f.Add(entry, Op.Branch, VT.None, condition);
            entry.Succs.Add(prior); entry.Succs.Add(f.Start); prior.Preds.Add(entry); f.Start.Preds.Add(entry);
            f.Function.Blocks.Insert(0, entry); f.Function.Address = entry.Start;
        }
    }

    private static TypedInterfaceManagedFieldRead[] ManagedReads(HirBuilder builder) =>
        builder.TypedInterfaceSearchCollapses.SelectMany(p =>
            (TypedInterfaceManagedFieldRead[])typeof(TypedInterfaceSearchCollapse)
                .GetField("_managedFieldReads", Fixture.Private)!.GetValue(p)!).ToArray();

    private static HirBuilder Build(Case c, out HMethod body)
    {
        Fixture f = c.F;
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        body = builder.Build(); return builder;
    }
    private static int Fold(Case c, HirBuilder builder) => TypedInterfaceSearchCollapse.Fold(c.F.Function,
        builder.TypedInterfaceSearchCollapses, c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt);
    private static string Snapshot(Case c) => c.F.IrSnapshot() + "/" +
        string.Join(';', c.F.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Select(n => $"{n.Id}:{n.Addr}:{n.Block?.Id}")) +
        "/" + string.Join(';', c.F.Function.Blocks.Select(b => $"{b.Id}:{b.Scope}"));

    private static void Refuse(string name, Case c)
    {
        string before = Snapshot(c);
        Node[] effects = c.F.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).ToArray();
        HirBuilder builder = Build(c, out _);
        Program.Check(Fold(c, builder) == 0 && before == Snapshot(c) &&
            c.F.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).SequenceEqual(effects),
            name + ": no receiver non-null assumption, no native effect or edge rewritten");
    }

    private static HMethod Positive(string name, Case c)
    {
        Fixture f = c.F; string before = Snapshot(c);
        Node[] readInputs = [.. c.Read.In], actual = f.Dispatch.In.Take(5).ToArray();
        ulong readPc = c.Read.Addr; HirBuilder builder = Build(c, out HMethod initial);
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 && before == Snapshot(c) &&
            ManagedReads(builder).Any(p => ReferenceEquals(p.Load, c.Read) && ReferenceEquals(p.Owner, c.Owner) && p.Unchanged()),
            name + $": actual builder binds original owner/field/read; captures={builder.TypedInterfaceSearchCollapses.Count}; problems=[{string.Join("; ", initial.Problems)}]");
        int changed = Fold(c, builder);
        Program.Check(changed == 1 && !c.Read.Dead && ReferenceEquals(c.Read.Block, f.Start) &&
            f.Start.Nodes.Contains(c.Read) && c.Read.Addr == readPc && c.Read.In.SequenceEqual(readInputs) &&
            f.Dispatch.In.SequenceEqual(actual) && !c.Earlier.Dead && !c.Stage.Dead,
            name + $": original prior access and fresh current read both survive; changed={changed}");
        DeadCode.Run(f.Function);
        Program.Check(!c.Read.Dead && f.Start.Nodes.Contains(c.Read) && !c.Earlier.Dead,
            name + ": original reads remain rooted after DCE");
        HMethod after = f.Build();
        Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(after).OfType<HOpaque>().Any() &&
            Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, f.Invoke) && x.Virtual) == 1 &&
            Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, f.Stage)) == 1,
            name + ": fresh HIR preserves original typed field and real virtual call: " + string.Join("; ", after.Problems));
        Program.Check(Fold(c, builder) == 0, name + ": frozen proof cannot run twice");
        return after;
    }
}
