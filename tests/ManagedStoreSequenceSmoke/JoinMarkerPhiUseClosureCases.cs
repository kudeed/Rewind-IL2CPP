using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

internal static partial class JoinMarkerPhiCases
{
    // The real builder lowers a metadata method slot to HMethodPointer in an
    // original preceding call. No semantic map, Phi type or edge copy is supplied.
    // This is a saved-shape reproduction, not a replay of original 06001730.
    internal static void RunUseClosure()
    {
        int positive = 0, negative = 0, graphs = 0, freshness = 0, leafChecks = 0;
        foreach (string variant in new[] { "original-two-users", "renamed-reordered-reversed" })
        {
            var fixture = new Fixture(variant);
            UsePrelude prelude = AddUsePrelude(fixture);
            Node[] phiInputs = fixture.Phi.In.ToArray(), nativeUsers = fixture.Users();
            Node[][] userInputs = nativeUsers.Select(node => node.In.ToArray()).ToArray();
            Node[] entryNodes = fixture.G.Entry.Nodes.ToArray();
            ulong[] entryAddresses = entryNodes.Select(node => node.Addr).ToArray();
            Node[][] entryInputs = entryNodes.Select(node => node.In.ToArray()).ToArray();
            ulong originalCallPc = prelude.Call.Addr;
            HCall? retainedCall = null; HMethodPointer? retainedPointer = null; HirBuilder? capturedBuilder = null;
            bool checkedFreshness = false;
            HMethod body = Build(fixture, out string[] gates, (builder, gate) =>
            {
                if (gate != "path-marker-phi-captured") return;
                var blocks = Field<Dictionary<Block, HBlock>>(builder, "_hblock");
                var expressions = new List<HExpr>();
                Check(blocks.Values.All(block => block.Statements.All(statement =>
                    InlineProofTraversal.TryVisit(statement, expressions.Add))), "actual captured body has complete known expression shapes");
                retainedCall = expressions.OfType<HCall>().Single(call => ReferenceEquals(call.Method, prelude.Sink));
                retainedPointer = retainedCall.Arguments.OfType<HMethodPointer>().Single();
                Check(ReferenceEquals(retainedPointer.Method, fixture.G.Produce) && retainedPointer.VirtualOn == null,
                    "actual metadata-slot lowering produced the original static method pointer before capture");
                capturedBuilder = builder;
                if (!checkedFreshness && variant == "original-two-users")
                {
                    var counts = CheckUseClosureFreshness(fixture, prelude, builder, retainedCall, retainedPointer);
                    freshness += counts.Negative; leafChecks += counts.Leaves; checkedFreshness = true;
                }
            });
            string text = HirPrinter.Canonical(body);
            Check(body.Problems.Count == 0 && !text.Contains("WriteBarrier", StringComparison.Ordinal),
                variant + ": complete builder removes only the proved marker: " + string.Join("; ", body.Problems));
            Check(gates.Contains("path-marker-phi-copy-recorded") && gates.Contains("path-marker-phi-coalesced-recorded") &&
                gates.Contains("path-source-witness") && gates.Contains("path-null-witness") &&
                gates.Contains("path-marker-phi-captured") && gates.Contains("path-marker-phi-preserved") &&
                gates.Contains("path-elide-accepted"), variant + ": copies and all final store/source/effect consumers are reached");
            Check(ReferenceEquals(capturedBuilder, fixture.LastBuilder) && retainedCall != null && retainedPointer != null,
                variant + ": the retained evidence belongs to the final real build");
            var finalExpressions = new List<HExpr>();
            Check(InlineProofTraversal.TryVisit(body, finalExpressions.Add), variant + ": final full expression traversal completes");
            Check(finalExpressions.Count(expression => ReferenceEquals(expression, retainedCall)) == 1 &&
                finalExpressions.Count(expression => ReferenceEquals(expression, retainedPointer)) == 1 &&
                body.Blocks.SelectMany(block => block.Statements).Any(statement =>
                    statement is HEval effect && ReferenceEquals(effect.Expression, retainedCall) && statement.Address == originalCallPc),
                variant + ": original method-pointer evaluation and observable call survive once at their original PC");
            HBlock originalCallBlock = body.Blocks.Single(block => block.Statements.Any(statement =>
                statement is HEval effect && ReferenceEquals(effect.Expression, retainedCall)));
            int effectPosition = originalCallBlock.Statements.FindIndex(statement =>
                statement is HEval effect && ReferenceEquals(effect.Expression, retainedCall));
            int producerPosition = originalCallBlock.Statements.FindIndex(statement =>
            {
                bool found = false;
                bool complete = InlineProofTraversal.TryVisit(statement,
                    expression => found |= expression is HCall call && ReferenceEquals(call.Method, fixture.G.Produce));
                return complete && found;
            });
            Check(effectPosition >= 0 && producerPosition > effectPosition, variant + ": the original effect call still precedes Produce in the same block");
            Check(fixture.G.Entry.Nodes.SequenceEqual(entryNodes) && fixture.Phi.In.SequenceEqual(phiInputs) &&
                entryNodes.Select((node, index) => node.Addr == entryAddresses[index] && node.In.SequenceEqual(entryInputs[index])).All(value => value) &&
                !fixture.Phi.Dead && fixture.Users().SequenceEqual(nativeUsers) &&
                nativeUsers.Select((node, index) => !node.Dead && node.In.SequenceEqual(userInputs[index])).All(value => value),
                variant + ": original native prelude, Phi inputs and every user remain unchanged");
            HAssign[] stores = body.Blocks.SelectMany(block => block.Statements).OfType<HAssign>()
                .Where(assignment => assignment.Target is HField field && ReferenceEquals(field.Field, fixture.G.Target)).ToArray();
            Check(stores.Length == 2 && stores.Any(store => store.Address == fixture.G.NullStore.Addr) &&
                stores.Any(store => store.Address == fixture.G.ReferenceStore.Addr) &&
                body.Blocks.SelectMany(block => block.Statements).OfType<HBranch>().Any(branch => branch.Address == fixture.Shape.RootBranch.Addr),
                variant + ": both original stores and the original post-store type-check branch remain");
            Check(fixture.G.Function.Blocks.Select(block => block.Id).Order().SequenceEqual(Enumerable.Range(0, fixture.G.Function.Blocks.Count)),
                variant + ": permuted native IDs remain dense");
            if (variant == "original-two-users") Check(checkedFreshness, "freshness runs only after actual capture");
            Console.WriteLine("MARKER_PHI_USE_GRAPH " + variant + " gates=" + string.Join(",", gates.Distinct()));
            positive++; graphs++;
        }

        foreach (string mutation in new[] { "implicit-ref-argument", "implicit-ref-constructor", "implicit-ref-receiver",
            "cache-creation-escape", "additional-write", "opaque-expression", "unknown-expression" })
        {
            var fixture = new Fixture(); UsePrelude prelude = AddUsePrelude(fixture);
            var injectedBuilders = new HashSet<HirBuilder>();
            HMethod body = Build(fixture, out string[] gates, (builder, gate) =>
            {
                if (gate != "path-consume-candidate" || !injectedBuilders.Add(builder)) return;
                var blocks = Field<Dictionary<Block, HBlock>>(builder, "_hblock");
                HVar variable = Field<Dictionary<Node, HVar>>(builder, "_phiVar")[fixture.Phi];
                HLocal Local() => new(variable) { Type = variable.Type };
                HExpr address = new HAddressOf(Local()) { Type = fixture.G.Model.Sigs.ByRef(variable.Type) };
                HStmt extra = mutation switch
                {
                    "implicit-ref-argument" => new HEval(new HCall { Method = prelude.RefCall, Arguments = [Local()], Type = prelude.RefCall.ReturnType }),
                    "implicit-ref-constructor" => new HEval(new HNewObject { Constructor = prelude.RefConstructor,
                        Arguments = [Local()], DeclaringType = fixture.G.Owner.Sig, Type = fixture.G.Owner.Sig }),
                    "implicit-ref-receiver" => new HEval(new HCall { Method = prelude.Instance, This = Local(),
                        Constrained = variable.Type, Type = prelude.Instance.ReturnType }),
                    "cache-creation-escape" => new HEval(new HCachedDelegate(
                        new HField { Field = prelude.Cache, DeclaringType = fixture.G.Owner.Sig, Type = fixture.G.Owner.Sig },
                        new HNewObject { Constructor = prelude.RefConstructor, Arguments = [address],
                            DeclaringType = fixture.G.Owner.Sig, Type = fixture.G.Owner.Sig }) { Type = fixture.G.Owner.Sig }),
                    "additional-write" => new HAssign(Local(), new HConst(null, variable.Type)),
                    "opaque-expression" => new HEval(new HOpaque("unproved-marker-use", Local())),
                    _ => new HEval(new HiddenUseClosureExpression(address)),
                };
                // HIR mutation of an already built unrelated block does not alter
                // the native node list currently enumerated by ProcessBlock.
                blocks[fixture.G.Entry].Statements.Insert(blocks[fixture.G.Entry].Statements.Count - 1, extra);
                Check(!variable.AddressTaken, mutation + ": the historical bit alone does not expose this injected use");
            });
            string suffix = mutation switch
            {
                "cache-creation-escape" => "address-escape",
                "opaque-expression" => "unproved-expression",
                "unknown-expression" => "unclosed-traversal",
                _ => mutation,
            };
            Check(injectedBuilders.Count > 0 && gates.Contains("path-marker-phi-use-" + suffix) &&
                gates.Contains("path-marker-phi-current"), mutation + ": exact use child and original refusal both occur");
            Check(!gates.Contains("path-marker-phi-captured") && !gates.Contains("path-elide-accepted") &&
                HirPrinter.Canonical(body).Contains("WriteBarrier", StringComparison.Ordinal) && !fixture.Phi.Dead,
                mutation + ": unknown write or escape retains the original marker and live Phi");
            Console.WriteLine("MARKER_PHI_USE_NEGATIVE " + mutation + " gates=" + string.Join(",", gates.Distinct()));
            negative++; graphs++;
        }
        Console.WriteLine($"MARKER_PHI_USE_CLOSURE_PASS positive={positive} negative={negative} hir_graphs={graphs} freshness={freshness} known_leaf_checks={leafChecks} checks={_checks}");
    }

    private static (int Negative, int Leaves) CheckUseClosureFreshness(Fixture fixture, UsePrelude prelude,
        HirBuilder builder, HCall retainedCall, HMethodPointer retainedPointer)
    {
        var blocks = Field<Dictionary<Block, HBlock>>(builder, "_hblock");
        var paths = Field<Dictionary<Node, Proof.PathTopology>>(builder, "_managedJoinPaths");
        var copies = Field<Dictionary<(Node Phi, Block From), Proof.PhiCopyObservation>>(builder, "_managedJoinMarkerPhiCopies");
        MethodInfo capture = typeof(Proof).GetMethod("CaptureRetainedMarkerPhi", BindingFlags.Static | BindingFlags.NonPublic)!;
        object?[] arguments = [paths[fixture.G.ReferenceStore], fixture.G.Function, blocks, copies, null];
        var witness = (Proof.MarkerPhiWitness?)capture.Invoke(null, arguments);
        Check(witness != null && witness.Current(), "real pointer-containing body captures a current marker witness");
        Proof.MarkerPhiWitness held = witness!;
        HBlock entry = blocks[fixture.G.Entry]; int negative = 0, leaves = 0;
        HLocal Local() => new(held.Variable) { Type = held.Type };
        void Mutate(string label, Action change, Action restore)
        {
            Check(held.Current(), label + ": original proof is current");
            try { change(); Check(!held.Current(), label + ": added target address/write expires the proof"); negative++; }
            finally { restore(); }
            Check(held.Current(), label + ": exact original state restores the proof");
        }
        HExpr[] originalArguments = retainedCall.Arguments;
        Mutate("pointer-argument-becomes-target-address",
            () => retainedCall.Arguments = [new HAddressOf(Local()) { Type = fixture.G.Model.Sigs.ByRef(held.Type) }],
            () => retainedCall.Arguments = originalArguments);
        foreach (HStmt extra in new HStmt[]
        {
            new HEval(new HCall { Method = prelude.RefCall, Arguments = [Local()], Type = prelude.RefCall.ReturnType }),
            new HEval(new HNewObject { Constructor = prelude.RefConstructor, Arguments = [Local()],
                DeclaringType = fixture.G.Owner.Sig, Type = fixture.G.Owner.Sig }),
        })
            Mutate("implicit-address-" + ((HEval)extra).Expression.GetType().Name,
                () => entry.Statements.Insert(entry.Statements.Count - 1, extra), () => entry.Statements.Remove(extra));
        // These are local coverage lemmas on an already captured real body, not
        // claims that this fixture emitted or executed ldvirtftn/ldtoken.
        var receiver = new HArg(-1) { Type = fixture.G.Owner.Sig };
        foreach (HExpr expression in new HExpr[]
        {
            new HMethodPointer { Method = prelude.Instance, VirtualOn = receiver, DeclaringType = fixture.G.Owner.Sig, Type = retainedPointer.Type },
            new HMemberToken { Method = fixture.G.Produce, DeclaringType = fixture.G.Owner.Sig },
            new HMemberToken { Field = fixture.G.Target, DeclaringType = fixture.G.Owner.Sig },
        })
        {
            var statement = new HEval(expression); HStmt[] original = entry.Statements.ToArray();
            try
            {
                entry.Statements.Insert(entry.Statements.Count - 1, statement);
                Check(held.Current() && ReferenceEquals(statement.Expression, expression) &&
                    entry.Statements.Contains(statement), expression.GetType().Name + ": coverage never rewrites or discards the original node");
                if (expression is HMethodPointer pointer)
                    Check(ReferenceEquals(pointer.VirtualOn, receiver), "virtual receiver evaluation stays attached to the original pointer");
                leaves++;
            }
            finally { entry.Statements.Remove(statement); }
            Check(entry.Statements.SequenceEqual(original) && held.Current(), "known-leaf lemma restores the exact original body");
        }
        return (negative, leaves);
    }

    private sealed class HiddenUseClosureExpression(HExpr child) : HExpr { internal HExpr Child = child; }
    private sealed record UsePrelude(MethodDef Sink, MethodDef RefCall, MethodDef RefConstructor,
        MethodDef Instance, FieldDef Cache, Node Slot, Node Call);

    private static UsePrelude AddUsePrelude(Fixture fixture)
    {
        var graph = fixture.G; var sigs = graph.Model.Sigs;
        TypeSig nativeInt = sigs.Primitive(Il2CppTypeEnum.I), nothing = sigs.Primitive(Il2CppTypeEnum.Void);
        TypeSig reference = graph.Caller.ReturnType;
        MethodDef Method(string name, ulong pc, bool isStatic, params TypeSig[] parameters)
        {
            var method = new MethodDef { Index = graph.Model.Methods.Length, Name = name,
                DeclaringType = graph.Owner, Address = pc, Flags = (ushort)((isStatic ? MethodDef.Static : 0) | 6),
                ReturnType = nothing, Parameters = parameters.Select((type, index) =>
                    new ParamDef { Index = index, Position = index, Name = "arg" + index, Type = type }).ToArray() };
            graph.Owner.Methods = [.. graph.Owner.Methods, method]; graph.Model.Methods = [.. graph.Model.Methods, method];
            graph.Model.MethodsByAddress.Add(pc, [method]); return method;
        }
        MethodDef sink = Method("KeepMethodAddress", 0x4000, true, nativeInt);
        MethodDef byref = Method("MayReplaceReference", 0x4100, true, sigs.ByRef(reference));
        MethodDef constructor = Method(".ctor", 0x4200, false, sigs.ByRef(reference));
        MethodDef instance = Method("InstanceEffect", 0x4300, false);
        var cache = new FieldDef { Index = graph.Model.Fields.Length, Name = "RememberedCreation", DeclaringType = graph.Owner,
            Type = graph.Owner.Sig, Offset = 0, Attrs = 0x16 };
        graph.Owner.Fields = [.. graph.Owner.Fields, cache]; graph.Model.Fields = [.. graph.Model.Fields, cache];
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
            .GetField("_usageCache", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(graph.Model)!;
        usages[0x6100] = new MetadataUsage(UsageKind.MethodDef, graph.Produce.Index) { Method = graph.Produce };
        Node slot = graph.Add(graph.Entry, Op.SlotValue, VT.I64, 0x1000); slot.Imm = 0x6100;
        Node call = graph.Add(graph.Entry, Op.Call, VT.None, 0x1008, slot, graph.Constant(0));
        call.Aux = new CallInfo { Target = sink.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        graph.Entry.Nodes.Remove(slot); graph.Entry.Nodes.Remove(call); graph.Entry.Nodes.InsertRange(0, [slot, call]);
        BinaryPrimitives.WriteUInt32LittleEndian(fixture.Shape.Bytes.AsSpan(0), 0x58028800); // LDR x0, metadata slot 0x6100
        BinaryPrimitives.WriteUInt32LittleEndian(fixture.Shape.Bytes.AsSpan(4), 0xAA1F03E1); // MOV x1, xzr
        BinaryPrimitives.WriteUInt32LittleEndian(fixture.Shape.Bytes.AsSpan(8), 0x94000BFE); // BL 0x4000
        return new(sink, byref, constructor, instance, cache, slot, call);
    }
}
