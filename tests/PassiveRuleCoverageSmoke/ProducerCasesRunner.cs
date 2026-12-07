using System.Reflection;
using System.Text.Json.Nodes;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Diagnostics.RuleCoverage;
using Rewind.Model;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

internal static class ProducerCasesRunner
{
    internal const string Source = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    internal static RuleCoverageTarget Target(int ordinal = 1) =>
        new($"Assembly-CSharp:0x{0x06000000u + (uint)ordinal:X8}", "Assembly-CSharp", 0x06000000u + (uint)ordinal,
            0x1000UL + (ulong)(ordinal - 1) * 0x100, 0x1100UL + (ulong)(ordinal - 1) * 0x100);
    internal static Type HookType => typeof(MethodPipeline).Assembly.GetType("Rewind.Analysis.Recover.InterfaceSearchCollapseDiagnostic", true)!;
    internal static PropertyInfo Sink => HookType.GetProperty("DiagnosticSink", BindingFlags.Static | BindingFlags.NonPublic)!;
    internal static PropertyInfo Selection => HookType.GetProperty("DiagnosticSelection", BindingFlags.Static | BindingFlags.NonPublic)!;
    internal static PassiveRuleCoverageSession Session(string output, string name, RuleCoverageTarget[] targets) =>
        new(Path.Combine(output, name), targets, targets.Select(t => t.OriginalId), Source, Source);
    internal static JsonObject Payload(RuleCoverageTarget target)
    {
        JsonObject value = CoreCases.Event($"0x{target.NativeAddress + 0x10:X}");
        value["function"] = target.NativeHex; return value;
    }
    internal static void Send(RuleCoverageTarget target, JsonObject? value = null) =>
        ((Action<string>)Sink.GetValue(null)!)(Text(value ?? Payload(target)));

    internal static void RecordActualInterface(RuleCoverageTarget target)
    {
        var block = new Block { Id = 1, Start = target.NativeAddress, End = target.NativeEnd };
        var function = new Function { Address = target.NativeAddress, End = target.NativeEnd,
            Regs = RegisterModel.Arm64, Blocks = [block] };
        Node witness = function.NewNode(Op.Load, VT.I64, block); witness.Addr = target.NativeAddress + 4;
        Node call = function.NewNode(Op.Call, VT.None, block); call.Addr = target.NativeAddress + 0x10;
        call.Aux = new CallInfo { Target = 0x8000, Slots = [] };
        block.Nodes.Add(witness); block.Nodes.Add(call);
        Node[] before = block.Nodes.ToArray(); object auxiliary = call.Aux;
        MethodInfo record = HookType.GetMethod("Record", BindingFlags.Static | BindingFlags.NonPublic)!;
        ParameterInfo[] parameters = record.GetParameters();
        Program.Check(parameters.Length == 11, "actual reviewed producer entry includes retained-search metadata");
        Type? copiedReceiverType = HookType.GetNestedType("CopiedReceiverSite", BindingFlags.NonPublic);
        Type? copiedFieldTypesType = HookType.GetNestedType("CopiedFieldTypeSite", BindingFlags.NonPublic);
        Type? searchObservationType = HookType.Assembly.GetType("Rewind.Analysis.Recover.RetainedInterfaceSearchObservation", false);
        Program.Check(copiedReceiverType != null && parameters[8].Name == "copiedReceiver" &&
            Nullable.GetUnderlyingType(parameters[8].ParameterType) == copiedReceiverType &&
            parameters[8].IsOptional && parameters[8].HasDefaultValue && parameters[8].DefaultValue == null,
            "original copied receiver metadata remains optional and exactly nullable");
        Program.Check(copiedFieldTypesType != null && parameters[9].Name == "copiedFieldTypes" &&
            Nullable.GetUnderlyingType(parameters[9].ParameterType) == copiedFieldTypesType &&
            parameters[9].IsOptional && parameters[9].HasDefaultValue && parameters[9].DefaultValue == null,
            "copied field type metadata has the reviewed optional nullable contract");
        Program.Check(searchObservationType != null && parameters[10].Name == "searchObservation" &&
            Nullable.GetUnderlyingType(parameters[10].ParameterType) == searchObservationType &&
            parameters[10].IsOptional && parameters[10].HasDefaultValue && parameters[10].DefaultValue == null,
            "retained search metadata has the reviewed optional nullable contract");
        record.Invoke(null, [function, call, "plan", "fixture-native-gate", null, null, witness, null, null, null, null]);
        Program.Check(block.Nodes.SequenceEqual(before) && ReferenceEquals(call.Aux, auxiliary) &&
            call.Op == Op.Call && !call.Dead && witness.Op == Op.Load && !witness.Dead &&
            call.In.Length == 0 && witness.In.Length == 0, "real diagnostic entry cannot mutate synthetic IR");
    }
    internal static void RecordActualJoinedAdapter(RuleCoverageTarget target)
    {
        var assembly = new AssemblyModel { Name = target.Assembly };
        var owner = new TypeDef { Assembly = assembly, Name = "SyntheticOwner" };
        var method = new MethodDef { DeclaringType = owner, Token = target.Token };
        ulong mark = target.NativeAddress + 0x10;
        Program.Check(HirBuilder.ManagedJoinReferenceStoreObserveSite!(method, mark), "actual joined-store selector matches frozen original");
        HirBuilder.ManagedJoinReferenceStoreObserver!(new
        {
            gate = "capture-single-jump", method_token = $"0x{target.Token:X8}", method_index = 123,
            function = target.NativeHex, mark_pc = $"0x{mark:X}",
            node = new { Id = 123, pc = $"0x{target.NativeAddress + 4:X}", op = "Store", type = "None",
                inputs = Array.Empty<object>() },
            source_semantic = "SVal",
            target = new { kind = "HField", annotation = new { key = "P10" },
                field = new { Index = 49201, Name = "source", Offset = 0, owner = "SyntheticOwner",
                    type = new { key = "P10" }, declaring = new { key = "D1" } } },
            source = new { kind = "HLocal", annotation = new { key = "P10" },
                local = new { Index = 8, declared = new { key = "P10" }, AddressTaken = false } },
        });
    }
    internal static void Run(string output)
    {
        var fixture = (JsonObject)Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Fixtures", "producer-snapshots.json")));
        foreach (JsonNode? item in (JsonArray)fixture["cases"]!)
        {
            var row = (JsonObject)item!["row"]!; var value = (JsonObject)row["observation"]!;
            string native = row["original_native_address"]!.GetValue<string>();
            JsonObject key = RuleCoverageSchema.StableKey(native, value);
            Program.Check(Text(key) == Text(item["expected_site"]) &&
                Hash(key) == item["expected_site_sha256"]!.GetValue<string>() &&
                Hash(RuleCoverageSchema.SemanticShape(value)) == item["expected_semantic_sha256"]!.GetValue<string>(),
                "independent Python golden projection matches real saved producer schema: " + item["name"]);
            var collector = new BoundedRuleCoverage([row["original_id"]!.GetValue<string>()], Source,
                evidenceScope: "three-saved-payloads-only-no-recovery");
            collector.Observe(row["original_id"]!.GetValue<string>(), native, Text(value));
            JsonObject read = RuleCoverageReader.Read(collector.Render());
            Program.Check(Count(read, "observed_callbacks") == 1 && Count(read, "malformed_events") == 0,
                "real saved schema reaches collector and new reader");
            Program.ProducerCases++;
        }
        var target = Target();
        using (var session = Session(output, "actual-producer-schema", [target]))
        {
            session.Begin(target);
            RecordActualInterface(target);
            RecordActualJoinedAdapter(target);
            session.End(target);
            session.Finish();
            JsonObject record = session.Collector.MethodRecord(target.OriginalId);
            Program.Check(Count(record["families"]!["interface"], "observed_callbacks") == 1 &&
                Count(record["families"]!["joined-store"], "observed_callbacks") == 1,
                "both actual hook entrypoints reach their separate family");
            Program.Check(Count(session.LastReceipt, "producer_diagnostic_failures") == 0 &&
                Count(session.LastReceipt, "producer_join_observer_failures") == 0, "producer callback failures remain zero");
            Program.ProducerCases++;
        }
        Program.Check(Sink.GetValue(null) == null && Selection.GetValue(null) == null &&
            HirBuilder.ManagedJoinReferenceStoreObserver == null && HirBuilder.ManagedJoinReferenceStoreObserveSite == null,
            "production hooks restored after successful schema test");
        CopiedFieldContextCases.Run(output);
    }
}
