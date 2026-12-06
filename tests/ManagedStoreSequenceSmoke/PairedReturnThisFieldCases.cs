using System.Reflection;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using Proof = Rewind.Analysis.Recover.ManagedPairedReturnStoreBarrierProof;

// Saved N5 1A65: a direct managed pair return, two original 8-byte writes
// into the unboxed receiver's closed field, then one mark-only helper.
// These graphs enter HirBuilder.Build; no HIR value, semantic map or local type
// is supplied by the fixture. Names, offsets and incoming source registers vary.
internal static class PairedReturnThisFieldCases
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _freshness, _knownNullControls;
    private static void Check(bool condition, string label)
    { if (!condition) throw new InvalidOperationException(label); _checks++; }
    private static T Field<T>(HirBuilder builder, string name) =>
        (T)typeof(HirBuilder).GetField(name, Hidden)!.GetValue(builder)!;

    internal static void Run()
    {
        foreach (string variant in new[] { "raw64-payload48", "renamed-offset16", "different-input-registers", "nested-address-arithmetic" })
        {
            var f = new Fixture(variant); bool checkedFreshness = false, checkedAddressFreshness = false;
            List<Node> originalNodeList = f.Block.Nodes;
            Node[] originalNodes = originalNodeList.ToArray(); Node[] lowInputs = f.LowStore.In.ToArray(), highInputs = f.HighStore.In.ToArray();
            HMethod body = Build(f, out string[] gates, (builder, gate) =>
            {
                if (gate != "paired-this-captured") return;
                if (variant == "raw64-payload48" && !checkedFreshness)
                { CheckFreshness(f, builder); checkedFreshness = true; }
                if (variant == "nested-address-arithmetic" && !checkedAddressFreshness)
                { CheckAddressFreshness(f, builder); checkedAddressFreshness = true; }
            });
            string text = HirPrinter.Canonical(body);
            Console.WriteLine("PAIRED_THIS_FIELD_GRAPH " + variant + " gates=" + string.Join(",", gates.Distinct()) + "\n" + text);
            Check(gates.Contains("paired-this-candidate") && gates.Contains("paired-this-captured") &&
                gates.Contains("paired-this-accepted"), variant + ": actual retained pair reaches final consumer");
            Check(body.Problems.Count == 0 && !text.Contains("WriteBarrier", StringComparison.Ordinal),
                variant + ": complete builder consumes only the proved mark: " + string.Join("; ", body.Problems));
            Check(ReferenceEquals(f.Block.Nodes, originalNodeList) && f.Block.Nodes.SequenceEqual(originalNodes) && f.LowStore.In.SequenceEqual(lowInputs) &&
                f.HighStore.In.SequenceEqual(highInputs) && !f.LowStore.Dead && !f.HighStore.Dead,
                variant + ": original call, two stores and their native order remain untouched");
            HAssign[] complete = body.Blocks.SelectMany(block => block.Statements).OfType<HAssign>()
                .Where(assignment => assignment.Target is HField { Object: HField field } && ReferenceEquals(field.Field, f.Stored)).ToArray();
            Check(complete.Length == 2 && complete[0].Address == f.LowStore.Addr && complete[1].Address == f.HighStore.Addr,
                variant + ": Builder retains the two complete typed leaves at the two original store PCs");
            int producerCalls = 0;
            foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements))
                FinallyFolding.Visit(statement, expression =>
                { if (expression is HCall call && ReferenceEquals(call.Method, f.Data.Caller)) producerCalls++; });
            Check(producerCalls == 1, variant + ": managed producer is evaluated exactly once");
            if (variant == "raw64-payload48") Check(checkedFreshness, "freshness variants execute after production capture");
            if (variant == "nested-address-arithmetic") Check(checkedAddressFreshness, "address variants execute after production capture");
            _positive++; _graphs++;
        }

        foreach (string mutation in new[] { "receiver", "field", "owner-type", "producer-abi", "lane", "store", "retained-effect",
            "marker-target", "producer-target", "helper-contract-after-capture", "address-offset", "address-extra-use" })
        {
            var f = new Fixture(mutation.StartsWith("address-", StringComparison.Ordinal) ? "nested-address-arithmetic" : "raw64-payload48");
            int captured = 0;
            HMethod body = Build(f, out string[] gates, (builder, gate) =>
            {
                if (gate != "paired-this-captured") return;
                captured++;
                var p = Field<Proof.ThisFieldWitness>(builder, "_managedPairedReturnThisField").Evidence;
                switch (mutation)
                {
                    case "receiver": p.Receiver.Imm = 1; break;
                    case "field": p.Target.Field = new FieldDef { Index = p.Target.Field.Index, Token = p.Target.Field.Token,
                        Name = p.Target.Field.Name, DeclaringType = p.Target.Field.DeclaringType,
                        Type = p.Target.Field.Type, Offset = p.Target.Field.Offset, Attrs = p.Target.Field.Attrs }; break;
                    case "owner-type": p.Owner.Type = f.Data.Host.Sig; break;
                    case "producer-abi": p.Abi.ReturnSize = 8; break;
                    case "lane": p.HighStore.In[1] = p.LowStore.In[1]; break;
                    case "store":
                        int at = f.Block.Nodes.IndexOf(p.HighStore);
                        var replacementNodes = f.Block.Nodes.ToList();
                        replacementNodes[at] = new Node { Id = p.HighStore.Id, Op = p.HighStore.Op, Type = p.HighStore.Type,
                            In = p.HighStore.In.ToArray(), Block = p.HighStore.Block, Addr = p.HighStore.Addr };
                        f.Block.Nodes = replacementNodes;
                        break;
                    case "retained-effect": p.Hir.Statements.Add(new HEval(new HOpaque("unproved-late-effect")) { Address = f.Mark.Addr }); break;
                    case "marker-target": ((CallInfo)f.Mark.Aux!).Target += 4; break;
                    case "producer-target": ((CallInfo)p.Producer.Aux!).Target += 4; break;
                    case "helper-contract-after-capture":
                        f.Analysis.Helpers.Add(HirFixture.Barrier, f.Analysis.Helpers.At(HirFixture.Barrier)! with { ManagedStoreBarrierOnly = false });
                        break;
                    case "address-offset":
                        var amount = (HConst)((HBinary)p.AddressSnapshot!.Assignment.Value).Right;
                        amount.Value = (long)amount.Value! + 8;
                        break;
                    case "address-extra-use":
                        var extra = new HBlock { Id = p.Body.Blocks.Count };
                        extra.Statements.Add(new HEval(new HLocal(p.AddressSnapshot!.Variable) { Type = p.AddressSnapshot.Variable.Type }));
                        p.Body.Blocks.Add(extra);
                        break;
                }
            });
            Check(captured > 0 && gates.Contains("paired-this-current") && !gates.Contains("paired-this-accepted"),
                mutation + ": concrete mutation invalidates an already captured production certificate");
            Check(HirPrinter.Canonical(body).Contains("WriteBarrier", StringComparison.Ordinal), mutation + ": mark remains");
            Console.WriteLine("PAIRED_THIS_FIELD_LATE_NEGATIVE " + mutation + " captured=" + captured);
            _negative++; _graphs++;
        }

        foreach (string mutation in new[] { "helper-contract", "wrong-mark-slot", "other-owner", "wide-gap",
            "swapped-lanes", "narrow-lane", "intervening-store", "intervening-raw-store", "intervening-call", "ambiguous-producer" })
        {
            var f = new Fixture(mutation);
            Node[] originalNodes = f.Block.Nodes.ToArray();
            var storeInputs = originalNodes.Where(node => node.Op == Op.Store).ToDictionary(node => node, node => node.In.ToArray());
            var storePcs = storeInputs.Keys.ToDictionary(node => node, node => node.Addr);
            ManagedStoreBarrierProof.Witness? nullWitness = null;
            HStmt[] retained = []; bool knownNullAccepted = false;
            HMethod body = Build(f, out string[] gates, (builder, gate) =>
            {
                // Existing RecordManagedStoreBarrier records the scalar witness before
                // this existing passive callback. Inspect the actual live HIR prefix;
                // do not reconstruct, remove, or replace any emitted statement.
                if (mutation != "intervening-store" || nullWitness != null || gate != "capture-single-jump" ||
                    !ReferenceEquals(Field<Node>(builder, "_node"), f.InterveningStore)) return;
                nullWitness = Field<ManagedStoreBarrierProof.Witness?>(builder, "_managedStoreBarrier");
                HBlock current = Field<HBlock>(builder, "_cur"); retained = current.Statements.ToArray();
                var used = (Func<Node, bool>)typeof(HirBuilder).GetMethod("IsUsed", Hidden, null, [typeof(Node)], null)!
                    .CreateDelegate(typeof(Func<Node, bool>), builder);
                knownNullAccepted = nullWitness != null && ReferenceEquals(nullWitness.Store, f.InterveningStore) &&
                    nullWitness.InlineOwner is { Length: > 0 } && nullWitness.Value is HConst { Value: null } &&
                    ReferenceEquals(nullWitness.Address, f.Mark.In[0]) &&
                    ManagedStoreBarrierProof.CanElide(nullWitness, f.Mark, f.Mark.In[0], current, f.Caller.ReturnType.IsVoid, used);
            });
            string text = HirPrinter.Canonical(body);
            Console.WriteLine("PAIRED_THIS_FIELD_INITIAL_GRAPH " + mutation + " gates=" + string.Join(",", gates.Distinct()) + "\n" + text);
            if (f.InterveningStore is { } extra)
            {
                Console.WriteLine("PAIRED_THIS_FIELD_ORIGINAL_STORES " + mutation + " " + JsonSerializer.Serialize(
                    originalNodes.Where(node => node.Op == Op.Store).Select(node => new {
                        node.Id, original_pc = $"0x{storePcs[node]:X}", pc = $"0x{node.Addr:X}", retained = f.Block.Nodes.Any(now => ReferenceEquals(now, node)), node.Dead,
                        role = ReferenceEquals(node, f.LowStore) ? "pair-low" : ReferenceEquals(node, f.HighStore) ? "pair-high" : "third",
                        inputs = node.In.Select(input => new { input.Id, op = input.Op.ToString(), type = input.Type.ToString(), input.Imm }) })));
                Check(f.Block.Nodes.SequenceEqual(originalNodes) && storeInputs.All(pair =>
                    pair.Key is { Op: Op.Store, Type: VT.None, Dead: false } && pair.Key.Addr == storePcs[pair.Key] &&
                    pair.Key.In.SequenceEqual(pair.Value) && pair.Key.In[1].Type == VT.I64),
                    mutation + ": all three original native store identities, PCs, widths and inputs survive");
                HAssign[] writes = body.Blocks.SelectMany(block => block.Statements).OfType<HAssign>()
                    .Where(write => storeInputs.Keys.Any(store => store.Addr == write.Address)).ToArray();
                Check(writes.Length == 3 && writes.Select(write => write.Address).SequenceEqual(new[] { storePcs[f.LowStore], storePcs[f.HighStore], storePcs[extra] }) &&
                    writes.All(write => write.Target is HField { Object: HField owner } && ReferenceEquals(owner.Field, f.Stored)) &&
                    writes[0].Target is HField first && ReferenceEquals(first.Field, f.Data.Token.Fields[0]) &&
                    writes[1].Target is HField second && ReferenceEquals(second.Field, f.Data.Token.Fields[1]) &&
                    writes[2].Target is HField third && ReferenceEquals(third.Field, f.Data.Token.Fields[0]),
                    mutation + ": two original typed pair writes and the third field write remain in order");
                int producerCalls = 0;
                foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements))
                    FinallyFolding.Visit(statement, expression => { if (expression is HCall call && ReferenceEquals(call.Method, f.Data.Caller)) producerCalls++; });
                Check(producerCalls == 1, mutation + ": original producer is evaluated once");
                Check(extra.In[1] is { Op: Op.Const, Type: VT.I64 } bits &&
                    bits.Imm == (mutation == "intervening-store" ? 0 : 1) &&
                    (mutation == "intervening-store" ? writes[2].Value is HConst { Value: null } : writes[2].Value is not HConst { Value: null }),
                    mutation + ": known null and unproved nonzero raw pointer remain distinct");
            }
            if (mutation == "intervening-store")
            {
                Check(knownNullAccepted && nullWitness != null && retained.Length == 4 &&
                    body.Blocks.Any(block => block.Statements.Take(retained.Length).SequenceEqual(retained)),
                    "known-null control: existing scalar certificate proves the actual retained third store");
                Check(!gates.Contains("paired-this-captured") && !gates.Contains("paired-this-accepted") &&
                    !text.Contains("WriteBarrier", StringComparison.Ordinal) && body.Problems.Count == 0,
                    "known-null control: earlier scalar route succeeds without the new pair certificate");
                Console.WriteLine("PAIRED_THIS_FIELD_KNOWN_NULL_CONTROL store=0x1050 original_stores=3 existing_certificate=true");
                _knownNullControls++;
            }
            else
            {
                Check(!gates.Contains("paired-this-accepted") && text.Contains("WriteBarrier", StringComparison.Ordinal),
                    mutation + ": unproved helper, alias, ABI lane or intervening effect remains opaque");
                _negative++;
            }
            _graphs++;
        }
        Console.WriteLine($"PAIRED_THIS_FIELD_PASS positive={_positive} negative={_negative} hir_graphs={_graphs} freshness={_freshness} known_null_controls={_knownNullControls} checks={_checks}");
    }

    private static void CheckFreshness(Fixture f, HirBuilder builder)
    {
        var witness = Field<Proof.ThisFieldWitness>(builder, "_managedPairedReturnThisField");
        Proof.ThisFieldEvidence p = witness.Evidence;
        Check(witness.Current(), "actual builder certificate is current before perturbation");
        Check(p.Writes.Length == 2 && p.Writes[0].Target is HField && p.Writes[1].Target is HField,
            "the observed initial lowering supplies the two actual typed word stores");
        void Mutate(string name, Action change, Action restore)
        {
            change();
            try { Check(!witness.Current(), name + ": captured certificate must become stale"); }
            finally { restore(); }
            Check(witness.Current(), name + ": restoring exact original evidence restores currentness");
            _freshness++; _negative++;
        }
        foreach (var pair in new[] { (Name: "marker", Node: f.Mark), (Name: "producer", Node: p.Producer) })
        {
            var info = (CallInfo)pair.Node.Aux!;
            ulong target = info.Target;
            Mutate(pair.Name + " target within the same CallInfo", () => info.Target = target + 4, () => info.Target = target);
            List<ArgSlot> slots = info.Slots;
            Mutate(pair.Name + " slot list identity", () => info.Slots = slots.ToList(), () => info.Slots = slots);
            ArgSlot slot = slots[0];
            Mutate(pair.Name + " slot content", () => slots[0] = new ArgSlot(ArgSlotKind.IntReg, 7), () => slots[0] = slot);
        }
        var helper = f.Analysis.Helpers.At(HirFixture.Barrier)!;
        Mutate("current helper mark-only contract", () => f.Analysis.Helpers.Add(HirFixture.Barrier,
            helper with { ManagedStoreBarrierOnly = false }), () => f.Analysis.Helpers.Add(HirFixture.Barrier, helper));
        Mutate("equal helper registry replacement", () => f.Analysis.Helpers.Add(HirFixture.Barrier,
            helper with { }), () => f.Analysis.Helpers.Add(HirFixture.Barrier, helper));
        long receiver = p.Receiver.Imm;
        Mutate("native receiver", () => p.Receiver.Imm = 1, () => p.Receiver.Imm = receiver);
        var replacementReceiver = new Node { Op = Op.Param, Type = VT.I64, Imm = 0 };
        Mutate("receiver parameter identity", () => f.Function.Params[0] = replacementReceiver,
            () => f.Function.Params[0] = p.Receiver);
        TypeSig? ownerType = p.Owner.Type;
        Mutate("owner annotation", () => p.Owner.Type = f.Data.Host.Sig, () => p.Owner.Type = ownerType);
        uint token = f.Stored.Token;
        Mutate("original field token", () => f.Stored.Token ^= 1u, () => f.Stored.Token = token);
        int raw = f.Stored.Offset;
        Mutate("raw field layout after cache", () => f.Stored.Offset += 8, () => f.Stored.Offset = raw);
        TypeSig fieldType = f.Stored.Type;
        Mutate("closed field type", () => f.Stored.Type = f.Data.Wrapper.Sig, () => f.Stored.Type = fieldType);
        TypeSig snapshotType = p.Snapshot.Type;
        Mutate("source local declaration", () => p.Snapshot.Type = f.Data.State.Sig, () => p.Snapshot.Type = snapshotType);
        int returnSize = p.Abi.ReturnSize;
        Mutate("return pair ABI", () => p.Abi.ReturnSize = 8, () => p.Abi.ReturnSize = returnSize);
        Node high = p.HighStore.In[1];
        Mutate("second lane", () => p.HighStore.In[1] = p.LowStore.In[1], () => p.HighStore.In[1] = high);
        List<Node> nativeNodes = f.Block.Nodes;
        int storeAt = nativeNodes.IndexOf(p.HighStore);
        var replacement = new Node { Id = p.HighStore.Id, Op = p.HighStore.Op, Type = p.HighStore.Type,
            In = p.HighStore.In.ToArray(), Block = p.HighStore.Block, Addr = p.HighStore.Addr };
        // ProcessBlock is enumerating nativeNodes. Present the changed native
        // evidence through a different list without invalidating that iterator.
        var changedNodes = nativeNodes.ToList(); changedNodes[storeAt] = replacement;
        Mutate("same-shaped store identity", () => f.Block.Nodes = changedNodes, () => f.Block.Nodes = nativeNodes);
        HExpr oldValue = p.Writes[1].Value;
        Mutate("typed payload copy", () => p.Writes[1].Value = p.Writes[0].Value, () => p.Writes[1].Value = oldValue);
        int scope = f.Block.Scope;
        Mutate("protected scope", () => f.Block.Scope = 0, () => f.Block.Scope = scope);
        Version version = f.Data.State.Assembly.Version;
        Mutate("assembly identity", () => f.Data.State.Assembly.Version = new Version(99, 0), () => f.Data.State.Assembly.Version = version);
        var culture = f.Data.State.Assembly.Culture;
        Mutate("assembly culture", () => f.Data.State.Assembly.Culture = "changed", () => f.Data.State.Assembly.Culture = culture);
        var escape = new HEval(new HAddressOf(new HLocal(p.Snapshot) { Type = p.Type }) { Type = f.Data.Model.Sigs.ByRef(p.Type) });
        Mutate("snapshot address escape", () => p.Hir.Statements.Insert(0, escape), () => p.Hir.Statements.Remove(escape));
        var unrelated = new HBlock { Id = p.Body.Blocks.Count };
        var hiddenAddress = new HAddressOf(new HLocal(p.Snapshot) { Type = p.Type }) { Type = f.Data.Model.Sigs.ByRef(p.Type) };
        unrelated.Statements.Add(new HEval(new HCachedDelegate(new HField { Object = hiddenAddress,
            Field = f.Stored, DeclaringType = f.Data.State.Sig, Type = p.Type },
            new HNewObject { Constructor = f.Data.Caller, Type = f.Data.Host.Sig })));
        Mutate("hidden cache receiver escape", () => p.Body.Blocks.Add(unrelated), () => p.Body.Blocks.Remove(unrelated));
    }

    private static void CheckAddressFreshness(Fixture f, HirBuilder builder)
    {
        var witness = Field<Proof.ThisFieldWitness>(builder, "_managedPairedReturnThisField");
        Proof.ThisFieldEvidence p = witness.Evidence;
        Proof.ThisAddressSnapshot address = p.AddressSnapshot ?? throw new InvalidOperationException("missing actual address materialization");
        Check(witness.Current() && address.Assignment.Address == address.Native.Addr,
            "actual nested native address and retained assignment are current");
        void Mutate(string name, Action change, Action restore)
        {
            change();
            try { Check(!witness.Current(), name + ": address certificate becomes stale"); }
            finally { restore(); }
            Check(witness.Current(), name + ": exact address evidence restores currentness");
            _freshness++; _negative++;
        }
        HExpr target = address.Assignment.Target;
        Mutate("address assignment target", () => address.Assignment.Target = new HLocal(p.Snapshot) { Type = p.Type },
            () => address.Assignment.Target = target);
        var arithmetic = (HBinary)address.Assignment.Value;
        var amount = (HConst)arithmetic.Right;
        object? value = amount.Value;
        Mutate("address constant offset", () => amount.Value = (long)value! + 8, () => amount.Value = value);
        var field = (HField)((HAddressOf)arithmetic.Left).Target;
        HExpr? receiver = field.Object;
        Mutate("address receiver identity", () => field.Object = new HArg(0) { Type = p.Owner.Type }, () => field.Object = receiver);
        var redefine = new HBlock { Id = p.Body.Blocks.Count };
        redefine.Statements.Add(new HAssign(new HLocal(address.Variable) { Type = address.Variable.Type }, new HConst(0L, address.Variable.Type)));
        Mutate("address temporary redefinition", () => p.Body.Blocks.Add(redefine), () => p.Body.Blocks.Remove(redefine));
        var use = new HBlock { Id = p.Body.Blocks.Count };
        use.Statements.Add(new HEval(new HLocal(address.Variable) { Type = address.Variable.Type }));
        Mutate("address temporary extra use", () => p.Body.Blocks.Add(use), () => p.Body.Blocks.Remove(use));
        List<Node> nativeNodes = f.Block.Nodes;
        var nativeUse = new Node { Id = nativeNodes.Max(node => node.Id) + 1, Op = Op.Add, Type = VT.I64,
            In = [address.Native, address.Native], Block = f.Block, Addr = f.Mark.Addr };
        var changedNodes = nativeNodes.ToList(); changedNodes.Add(nativeUse);
        Mutate("address native extra use", () => f.Block.Nodes = changedNodes, () => f.Block.Nodes = nativeNodes);
        var hidden = new HBlock { Id = p.Body.Blocks.Count };
        hidden.Statements.Add(new HEval(new HCachedDelegate(new HField {
            Object = new HLocal(address.Variable) { Type = address.Variable.Type }, Field = f.Stored,
            DeclaringType = f.Data.State.Sig, Type = p.Type },
            new HNewObject { Constructor = f.Data.Caller, Type = f.Data.Host.Sig })));
        Mutate("address hidden cache read", () => p.Body.Blocks.Add(hidden), () => p.Body.Blocks.Remove(hidden));
        var semantics = Field<System.Collections.IDictionary>(builder, "_sem");
        object originalMeaning = semantics[address.Native]!;
        object unrelatedMeaning = semantics[p.Receiver]!;
        Mutate("address semantic binding", () => semantics[address.Native] = unrelatedMeaning,
            () => semantics[address.Native] = originalMeaning);
        int addressFieldOffset = field.Field.Offset;
        Mutate("address field metadata offset", () => field.Field.Offset += 8, () => field.Field.Offset = addressFieldOffset);
    }

    private static HMethod Build(Fixture f, out string[] gates, Action<HirBuilder, string>? observe = null)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Function = f.Function, Normalization = new NormalizeResult() });
        var found = new List<string>();
        var old = HirBuilder.ManagedJoinReferenceStoreObserver;
        var selected = HirBuilder.ManagedJoinReferenceStoreObserveSite;
        HirBuilder.ManagedJoinReferenceStoreObserveSite = (method, pc) => ReferenceEquals(method, f.Caller) && pc == f.Mark.Addr;
        HirBuilder.ManagedJoinReferenceStoreObserver = value =>
        {
            string gate = JsonSerializer.SerializeToElement(value).GetProperty("gate").GetString()!;
            found.Add(gate); observe?.Invoke(builder, gate);
        };
        try { HMethod result = builder.Build(); gates = found.ToArray(); return result; }
        finally { HirBuilder.ManagedJoinReferenceStoreObserver = old; HirBuilder.ManagedJoinReferenceStoreObserveSite = selected; }
    }

    private sealed class Fixture
    {
        internal readonly SingleReferenceMetadata Data = new();
        internal readonly MethodDef Caller;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        internal readonly FieldDef Stored;
        internal readonly Node Receiver, LowStore, HighStore, Mark;
        internal readonly Node? InterveningStore;

        internal Fixture(string variant = "raw64-payload48")
        {
            TypeSig boolean = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean), shortType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
            Data.Token.Fields = [new FieldDef { DeclaringType = Data.Token, Name = "OwnerReference", Type = Data.Object, Offset = 16, Attrs = 6 },
                new FieldDef { DeclaringType = Data.Token, Name = "Revision", Type = shortType, Offset = 24, Attrs = 6 }];
            int prefix = variant == "renamed-offset16" ? 2 : 6;
            Stored = new FieldDef { DeclaringType = Data.State, Name = variant == "renamed-offset16" ? "AlternatePayload" : "CapturedValue",
                Type = Data.Token.Sig, Offset = 16 + prefix * 8, Attrs = 1 };
            Data.State.Fields = Enumerable.Range(0, prefix).Select(i => new FieldDef { DeclaringType = Data.State,
                Name = "Prefix" + i, Type = Data.Long, Offset = 16 + i * 8, Attrs = 6 }).Append(Stored)
                .Append(new FieldDef { DeclaringType = Data.State, Name = "Suffix", Type = Data.Long, Offset = 32 + prefix * 8, Attrs = 6 }).ToArray();
            Data.Model.Fields = [.. Data.State.Fields, .. Data.Token.Fields, .. Data.Wrapper.Fields];
            for (int i = 0; i < Data.Model.Fields.Length; i++)
            { Data.Model.Fields[i].Index = i; Data.Model.Fields[i].Token = 0x04000001u + (uint)i; }
            foreach (TypeDef type in Data.Model.Types) type.Token = 0x02000001u + (uint)type.Index;
            Data.Caller.Address = 0x2000; Data.Caller.Token = 0x06000001;
            Data.Caller.Parameters = [new ParamDef { Position = 0, Name = "flag", Type = boolean }];
            if (variant == "renamed-offset16") { Data.Token.Name = "RenamedPair"; Data.Caller.Name = "CreateDifferentValue"; }
            bool shifted = variant == "different-input-registers";
            var parameters = new List<ParamDef>();
            if (shifted) parameters.AddRange([new ParamDef { Position = 0, Name = "unusedA", Type = Data.Int },
                new ParamDef { Position = 1, Name = "unusedB", Type = Data.Long }]);
            parameters.Add(new ParamDef { Position = parameters.Count, Name = "producer", Type = Data.Host.Sig });
            parameters.Add(new ParamDef { Position = parameters.Count, Name = "flag", Type = boolean });
            Caller = new MethodDef { Index = 1, Token = 0x06000002, Name = "StoreReturnedPair", DeclaringType = Data.State,
                Flags = 6, Address = Function.Address, ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = parameters.ToArray() };
            Data.State.Methods = [Caller]; Data.Model.Methods = [Data.Caller, Caller];
            Data.Model.MethodsByAddress[Data.Caller.Address] = [Data.Caller];
            if (variant == "ambiguous-producer") Data.Model.MethodsByAddress[Data.Caller.Address].Add(Data.Caller);
            var helpers = new Helpers();
            helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing complete mark-only contract")
                { ManagedStoreBarrierOnly = variant != "helper-contract", Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            Analysis = new ProgramAnalysis(Data.Model, helpers); Function.Blocks.Add(Block);
            Node Parameter(int register)
            { Node node = Function.NewNode(Op.Param, VT.I64, null); node.Imm = register; Function.Params[register] = node; return node; }
            Receiver = Parameter(0); Parameter(31);
            for (int register = 1; register <= parameters.Count; register++) Parameter(register);
            Node Constant(long value) { Node node = Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node; }
            Node Add(Op op, VT type, ulong pc, params Node[] input)
            { Node node = Function.NewNode(op, type, Block, input); node.Addr = pc; Block.Nodes.Add(node); return node; }
            Node producer = Add(Op.Call, VT.None, 0x1040, Function.Params[shifted ? 3 : 1], Function.Params[shifted ? 4 : 2], Constant(0));
            producer.Aux = new CallInfo { Target = Data.Caller.Address,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            Node low = Add(Op.Proj, VT.I64, 0x1040, producer); low.Imm = CallResult.IntReturn;
            Node high = Add(Op.Proj, VT.I64, 0x1040, producer); high.Imm = CallResult.IntReturn2;
            Node baseAddress = variant == "nested-address-arithmetic"
                ? Add(Op.Sub, VT.I64, 0x1044, Add(Op.Add, VT.I64, 0x1044, Receiver, Constant(prefix * 8 + 16)), Constant(16))
                : Add(Op.Add, VT.I64, 0x1044, Receiver, Constant(prefix * 8));
            Node highAddress = Add(Op.Add, VT.I64, 0x104C, baseAddress, Constant(variant == "wide-gap" ? 16 : 8));
            if (variant == "narrow-lane") high.Type = VT.I32;
            LowStore = Add(Op.Store, VT.None, 0x1048, baseAddress, variant == "swapped-lanes" ? high : low);
            HighStore = Add(Op.Store, VT.None, 0x104C, highAddress, variant == "swapped-lanes" ? low : high);
            if (variant is "intervening-store" or "intervening-raw-store")
                InterveningStore = Add(Op.Store, VT.None, 0x1050, baseAddress, Constant(variant == "intervening-store" ? 0 : 1));
            if (variant == "intervening-call")
            {
                Node effect = Add(Op.Call, VT.None, 0x1050, Function.Params[shifted ? 3 : 1], Function.Params[shifted ? 4 : 2], Constant(0));
                effect.Aux = new CallInfo { Target = Data.Caller.Address,
                    Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            }
            Node marked = variant == "wrong-mark-slot" ? highAddress : variant == "other-owner"
                ? Add(Op.Add, VT.I64, 0x1054, Function.Params[shifted ? 3 : 1], Constant(prefix * 8)) : baseAddress;
            Mark = Add(Op.Call, VT.None, 0x1058, marked);
            Mark.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Add(Op.Return, VT.None, 0x105C);
        }
    }
}
