using System.Reflection;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json.Nodes;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Diagnostics.RuleCoverage;
using Rewind.Model;
using Rewind.Runtime;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

// Diagnostic-only synthetic objects: these exercise the real producer/collector/reader,
// not a successful field/type proof, a Builder run, or original method recovery.
internal static class CopiedFieldContextCases
{
    private const string Clause = "different-field-definition";
    private static string KeyDigest(string key) => Convert.ToBase64String(SHA256.HashData(Encoding.Unicode.GetBytes(key)))
        .TrimEnd('=').Replace('+', '-').Replace('/', '_');
    private static JsonObject Sample(BoundedRuleCoverage collector, string original, string position) =>
        (JsonObject)((JsonArray)CoreCases.Family(collector, original)["representatives"]!)
            .Single(n => n!["position"]!.GetValue<string>() == position)!;
    private static JsonArray Context(JsonObject sample) => (JsonArray)sample["semantic"]!["copied_field_context"]!;

    internal static void Run(string output)
    {
        var target = ProducerCasesRunner.Target(2);
        var block = new Block { Id = 0, Start = target.NativeAddress, End = target.NativeEnd };
        var function = new Function { Address = target.NativeAddress, End = target.NativeEnd,
            Regs = RegisterModel.Arm64, Blocks = [block] };
        Node witness = function.NewNode(Op.Load, VT.I64, block); witness.Addr = target.NativeAddress + 4;
        block.Nodes.Add(witness);
        // The actual producer serializes 128 users, exceeding its default full-sample
        // allowance. No hand-added large_detail or reduced budget creates this case.
        for (int i = 0; i < 128; i++)
        {
            Node use = function.NewNode(Op.Add, VT.I64, block);
            use.Addr = target.NativeAddress + 8; use.In = [witness, witness]; block.Nodes.Add(use);
        }
        Node call = function.NewNode(Op.Call, VT.None, block); call.Addr = target.NativeAddress + 0x10;
        call.Aux = new CallInfo { Target = 0x8000, Slots = [] }; block.Nodes.Add(call);
        Node[] originalNodes = block.Nodes.ToArray(); object auxiliary = call.Aux;

        var sigs = new SigFactory();
        TypeSig objectType = sigs.Primitive(Il2CppTypeEnum.Object);
        var owner = new TypeDef { Index = 7, Assembly = new AssemblyModel { Name = "Fixture" }, Name = "Owner`1" };
        owner.Sig = sigs.TypeDef(owner);
        owner.GenericParameters = [new GenericParam { Index = 42, Position = 0, OwnerType = owner }];
        TypeSig a = sigs.Primitive(Il2CppTypeEnum.I4), b = sigs.Primitive(Il2CppTypeEnum.Boolean);
        for (int i = 0; i < 256; i++) { a = sigs.SzArray(a); b = sigs.SzArray(b); }
        TypeSig keyA = sigs.GenericInst(owner, [a]), keyB = sigs.GenericInst(owner, [b]);
        Program.Check(keyA.Key.Length == keyB.Key.Length && keyA.Key[..256] == keyB.Key[..256] &&
            keyA.Key != keyB.Key, "two long declaring keys have the same prefix and length, but different suffixes");
        FieldDef Field(int index) => new() { Index = index, Token = 0x04000001u + (uint)index,
            DeclaringType = owner, Name = "f" + index, Type = objectType, Offset = 16 + 8 * index };
        FieldDef[] rows = [Field(0), Field(1), Field(2)]; owner.Fields = rows;
        HLocal Local(int index, TypeSig type) => new(new HVar { Index = index, Name = "v" + index, Type = type }) { Type = type };
        HLocal source = Local(1, objectType), reload = Local(2, objectType);
        var sourceField = new HField { Field = rows[0], DeclaringType = keyA, Type = objectType, Object = Local(3, keyA) };
        var reloadField = new HField { Field = rows[1], DeclaringType = keyA, Type = objectType, Object = Local(4, keyA) };
        Type hook = ProducerCasesRunner.HookType;
        Type siteType = hook.GetNestedType("CopiedFieldTypeSite", BindingFlags.NonPublic)!;
        MethodInfo record = hook.GetMethod("Record", BindingFlags.Static | BindingFlags.NonPublic)!;
        PropertyInfo modelFields = siteType.GetProperty("ModelFields", BindingFlags.Instance | BindingFlags.NonPublic)!;
        void Record(string clause = Clause, bool missingReloadField = false)
        {
            object site = Activator.CreateInstance(siteType, [1, witness.Addr, 2, target.NativeAddress + 12,
                clause, source, reload, sourceField, missingReloadField ? null : reloadField, null, null, null, null])!;
            modelFields.SetValue(site, rows);
            record.Invoke(null, [function, call, "copied-frame-receiver", "exact-closed-field-type",
                null, null, witness, null, null, site, null]);
        }

        using (var session = ProducerCasesRunner.Session(output, "actual-copied-field-compact", [target]))
        {
            session.Begin(target);
            Record();
            JsonObject first = Sample(session.Collector, target.OriginalId, "first");
            JsonArray firstContext = Context(first);
            Program.Check(first["detail_state"]!.GetValue<string>() == "compact_only_size" && first["observation"] == null &&
                Encode(first["semantic"]).Length <= 512 && firstContext[1]!.GetValue<bool>() == false &&
                firstContext[2]![5]!.GetValue<bool>() && firstContext[3]![5]!.GetValue<bool>(),
                "real oversized producer retains both canonical field rows and different reference identity");
            Program.Check(firstContext[2]![0]!.GetValue<ulong>() == witness.Addr &&
                firstContext[3]![0]!.GetValue<ulong>() == target.NativeAddress + 12 &&
                firstContext[3]![4]![0]!.GetValue<string>() == KeyDigest(keyA.Key) &&
                firstContext[3]![4]![1]!.GetValue<int>() == keyA.Key.Length,
                "compact identity binds both original load PCs and the complete stored declaring key");

            reloadField.Field = Field(1); // same index/token/owner, different instance from the model row
            Record();
            JsonArray cloneContext = Context(Sample(session.Collector, target.OriginalId, "latest"));
            Program.Check(cloneContext[3]![1]!.GetValue<int>() == 1 && !cloneContext[3]![5]!.GetValue<bool>() &&
                Count(CoreCases.Site(session.Collector, target.OriginalId), "semantic_transitions") == 1,
                "same metadata token with a noncanonical wrapper is a semantic transition at the same stable site");

            reloadField.Field = rows[1]; reloadField.DeclaringType = keyB; reloadField.Object!.Type = keyB;
            Record();
            JsonArray suffixContext = Context(Sample(session.Collector, target.OriginalId, "latest"));
            Program.Check(suffixContext[3]![4]![0]!.GetValue<string>() == KeyDigest(keyB.Key) &&
                suffixContext[3]![4]![0]!.GetValue<string>() != firstContext[3]![4]![0]!.GetValue<string>() &&
                Count(CoreCases.Site(session.Collector, target.OriginalId), "semantic_transitions") == 2,
                "long keys differing only beyond the old prefix remain distinct in first/latest semantics");

            reloadField.Field = rows[2]; Record();
            JsonObject latest = Sample(session.Collector, target.OriginalId, "latest");
            JsonArray latestContext = Context(latest);
            Program.Check(Count(CoreCases.Family(session.Collector, target.OriginalId), "stable_sites_saved") == 1 &&
                Count(CoreCases.Site(session.Collector, target.OriginalId), "observations") == 4 &&
                Count(CoreCases.Site(session.Collector, target.OriginalId), "semantic_transitions") == 3 &&
                latestContext[3]![1]!.GetValue<int>() == 2 && latestContext[3]![2]!.GetValue<uint>() == rows[2].Token &&
                latest["semantic"]!["source_semantic"]!.GetValue<string>() == "copied-field-type:" + Clause,
                "changed original field definition survives while stable site and first clause stay unchanged");
            Record("reload-field-not-recorded", missingReloadField: true);
            JsonArray missing = Context(Sample(session.Collector, target.OriginalId, "latest"));
            Program.Check(missing[1] == null && missing[2]![0]!.GetValue<ulong>() == witness.Addr &&
                missing[3]![0]!.GetValue<ulong>() == target.NativeAddress + 12 &&
                ((JsonArray)missing[3]!).Skip(1).All(n => n == null) &&
                Count(CoreCases.Site(session.Collector, target.OriginalId), "semantic_transitions") == 4,
                "actual producer preserves both known load PCs when the reload field identity was not reached");
            session.End(target); session.Finish();
            JsonObject read = RuleCoverageReader.Read(session.Collector.Render());
            Program.Check(Count(read, "observed_callbacks") == 5 && Count(read, "saved_stable_sites") == 1 &&
                Count(read, "malformed_events") == 0 && Count(read, "collector_errors") == 0 &&
                Count(session.LastReceipt, "producer_diagnostic_failures") == 0 && read["full_details_limited"]!.GetValue<bool>(),
                "actual readback preserves compact facts without claiming complete full details or hiding producer failure");
        }
        Program.Check(block.Nodes.SequenceEqual(originalNodes) && ReferenceEquals(call.Aux, auxiliary) &&
            originalNodes.All(n => !n.Dead) && ProducerCasesRunner.Sink.GetValue(null) == null &&
            ProducerCasesRunner.Selection.GetValue(null) == null,
            "passive producer leaves original IR and restored hooks intact");
        Program.ProducerCases++;
        WorstCaseAndMalformed();
        Console.WriteLine("COPIED_FIELD_CONTEXT_PASS producer_callbacks=5 semantic_transitions=4 compact_limit=512");
    }

    private static void WorstCaseAndMalformed()
    {
        JsonArray Row() => new(ulong.MaxValue, int.MinValue, uint.MaxValue, int.MinValue,
            new JsonArray(new string('A', 43), int.MaxValue), false);
        JsonObject Payload() => new()
        {
            ["schema"] = RuleCoverageSchema.Interface, ["function"] = "0x10", ["call_pc"] = "0x100",
            ["phase"] = "copied-frame-receiver", ["gate"] = "exact-closed-field-type",
            ["detail"] = new JsonObject
            {
                ["source_semantic"] = "copied-field-type:inflated-type-not-closed-interface",
                ["copied_field_context"] = new JsonArray(1, false, Row(), Row()),
            },
            ["oversized_detail"] = new string('x', 40000),
        };
        // Round-trip numbers exactly as the real collector parses producer JSON.
        JsonObject value = (JsonObject)Parse(Text(Payload()));
        JsonObject shape = RuleCoverageSchema.SemanticShape(value);
        JsonObject compact = RuleCoverageSchema.Compact(shape, 512);
        Program.Check(Encode(compact).Length <= 512 && compact["copied_field_context"] is JsonArray { Count: 4 },
            "maximum numeric identities/full digests/longest clause fit the unchanged default compact budget");
        var collector = CoreCases.Make(); CoreCases.Send(collector, value);
        JsonObject first = Sample(collector, "original-a", "first");
        value["detail"]!["source_semantic"] = "copied-field-type:different-field-definition";
        CoreCases.Send(collector, value);
        Program.Check(Count(CoreCases.Family(collector), "stable_sites_saved") == 1 &&
            Count(CoreCases.Site(collector), "semantic_transitions") == 1 &&
            first["semantic"]!["source_semantic"]!.GetValue<string>() !=
                Sample(collector, "original-a", "latest")["semantic"]!["source_semantic"]!.GetValue<string>(),
            "changed first unmet clause is visible without modifying the stable key");
        _ = RuleCoverageReader.Read(collector.Render());
        Program.Reject(() => RuleCoverageSchema.Compact(shape, 192), "insufficient compact budget cannot silently drop the identity contract");
        foreach (Action<JsonObject> change in new Action<JsonObject>[]
        {
            x => x["detail"]!["copied_field_context"]![0] = 2,
            x => x["detail"]!["copied_field_context"]![1] = "false",
            x => x["detail"]!["copied_field_context"]![2]![4]![0] = "prefix-only",
            x => x["detail"]!["copied_field_context"]![2]![5] = 1,
            x => x["phase"] = "plan",
        })
        {
            JsonObject bad = (JsonObject)Parse(Text(Payload())); change(bad);
            var rejected = CoreCases.Make(); CoreCases.Send(rejected, bad);
            Program.Check(Count(rejected.Summary(), "malformed_events") == 1 &&
                Count(CoreCases.Family(rejected), "stable_sites_saved") == 0,
                "malformed copied context cannot be counted as complete observed coverage");
        }
        Program.ProducerCases++;
    }
}
