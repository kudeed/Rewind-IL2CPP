using System.Text.Json.Nodes;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

namespace Rewind.Diagnostics.RuleCoverage;

public static class RuleCoverageSchema
{
    public const string Output = "rewind.bounded-rule-coverage.v1";
    public const string Receipt = "rewind.bounded-rule-coverage.receipt.v1";
    public const string Interface = "rewind.interface-search-collapse.first-gate.v1";
    public const string JoinedStore = "rewind.join-store.first-gate.v1";
    public static readonly string[] Families = ["interface", "joined-store"];
    public static string? Family(string schema) => schema switch
    {
        Interface => Families[0],
        JoinedStore => Families[1],
        _ => null,
    };

    public static JsonObject? Leaf(JsonNode? value)
    {
        var node = Object(value);
        if (node.Count == 0) return null;
        var result = new JsonObject();
        foreach (string key in new[] { "op", "type" })
            if (node.ContainsKey(key)) result[key] = Copy(node[key]);
        if (node.ContainsKey("immediate") || node.ContainsKey("Imm"))
            result["immediate"] = Fallback(node, "immediate", "Imm");
        if (node.ContainsKey("auxiliary_kind") || node.ContainsKey("auxiliary"))
            result["auxiliary_kind"] = Fallback(node, "auxiliary_kind", "auxiliary");
        result["pc"] = Pc(Get(node, "pc"));
        return result;
    }
    public static JsonObject? Origin(JsonNode? value)
    {
        var node = Object(value); var result = Leaf(node);
        if (result == null) return null;
        JsonArray inputs;
        if (!node.ContainsKey("inputs")) inputs = new();
        else inputs = node["inputs"] as JsonArray ?? throw new FormatException("Node inputs must be an array.");
        var leaves = inputs.Select(Leaf).ToList();
        if (Get(node, "op")?.GetValue<string>() == "Phi")
            leaves.Sort((a, b) => Encode(a).AsSpan().SequenceCompareTo(Encode(b)));
        var origins = new JsonArray();
        foreach (var leaf in leaves) origins.Add(leaf);
        result["input_origins"] = Hash(origins);
        return result;
    }
    public static JsonObject StableKey(string? nativeAddress, JsonObject value)
    {
        string schema = Label(Get(value, "schema"));
        string family = Family(schema) ?? throw new FormatException("Unsupported producer schema.");
        var detail = Object(Get(value, "detail")); var copied = Object(Get(value, "copied_receiver"));
        var result = new JsonObject
        {
            ["native_address"] = Pc(nativeAddress),
            ["schema"] = schema, ["phase"] = Label(Get(value, "phase")),
            ["gate"] = Label(Get(value, "gate")), ["reported_pc"] = Pc(Get(value, "call_pc")),
        };
        if (result["reported_pc"] == null) throw new FormatException("Missing native call/mark PC.");
        if (family == "joined-store") result["actual_node"] = Leaf(Get(detail, "node"));
        else result["witness"] = Origin(Get(value, "witness"));
        if (copied.Count != 0)
        {
            var direction = new JsonObject();
            foreach (string name in new[] { "source_pc", "reload_pc", "hir_pc" })
                direction[name] = Pc(Get(copied, name));
            result["copied_direction"] = direction;
            result["copied_expression"] = Pick(copied, "statement_kind", "expression_kind", "opaque_kind");
        }
        if (Encode(result).Length > 4096) throw new FormatException("Stable key exceeds its bounded index contract.");
        return result;
    }
    public static JsonObject HirShape(JsonNode? value, int depth = 0)
    {
        var expression = Object(value); var annotation = Object(Get(expression, "annotation"));
        var field = Object(Get(expression, "field")); var local = Object(Get(expression, "local"));
        var result = new JsonObject
        {
            ["kind"] = Copy(Get(expression, "kind")),
            ["type_key"] = Copy(Get(annotation, "key")),
            ["argument"] = Copy(Get(expression, "argument")),
            ["local_declared_type"] = Copy(Get(Get(local, "declared"), "key")),
            ["address_taken"] = Copy(Get(local, "AddressTaken")),
            ["field"] = field.Count == 0 ? new JsonObject() : new JsonObject
            {
                ["index"] = Fallback(field, "Index", "index"),
                ["name"] = Fallback(field, "Name", "name"),
                ["offset"] = Fallback(field, "Offset", "offset"),
                ["owner"] = Copy(Get(field, "owner")),
                ["type_key"] = Copy(Get(Get(field, "type"), "key")),
                ["declaring_key"] = Copy(Get(Get(field, "declaring"), "key")),
            },
        };
        if (Get(expression, "child") is { } child)
        {
            if (depth < 8) result["child"] = HirShape(child, depth + 1);
            else result["child_semantic_depth_limited"] = true;
        }
        return result;
    }
    public static JsonObject SemanticShape(JsonObject value)
    {
        var detail = Object(Get(value, "detail")); var abi = Object(Get(value, "abi"));
        JsonArray parameters = !abi.ContainsKey("parameters") ? new() :
            abi["parameters"] as JsonArray ?? throw new FormatException("ABI parameters must be an array of objects.");
        if (parameters.Any(p => p is not JsonObject))
            throw new FormatException("ABI parameters must be an array of objects.");
        var projected = new JsonArray();
        foreach (JsonNode? parameter in parameters)
            projected.Add(Pick(parameter, "role", "pass", "Position", "Count"));
        var result = new JsonObject
        {
            ["call"] = Origin(Get(value, "call")),
            ["witness"] = Origin(Get(value, "witness")),
            ["call_abi"] = Pick(Get(value, "call_info"), "target", "Indirect", "NoReturn", "slots"),
            ["abi"] = Pick(abi, "Known", "UsesFullySharedRuntime", "UsesFullySharedReturnBuffer",
                "has_return_buffer", "return_kind", "ReturnSize", "ReturnCount"),
            ["abi_parameters"] = projected,
            ["actual_node"] = Origin(Get(detail, "node")),
            ["source_semantic"] = Copy(Get(detail, "source_semantic")),
            ["source"] = HirShape(Get(detail, "source")),
            ["target"] = HirShape(Get(detail, "target")),
            ["expression"] = HirShape(Get(detail, "semantic_expression")),
        };
        if (Get(detail, "retained_search_core") is { } searchCore)
        {
            string source = Label(Get(detail, "source_semantic"));
            if (Label(Get(value, "schema")) != Interface || Label(Get(value, "phase")) != "dispatch" ||
                !Label(Get(value, "gate")).StartsWith("search/", StringComparison.Ordinal) ||
                !source.StartsWith("retained-search-core-v1:", StringComparison.Ordinal) ||
                source.Length != 88 || source[24..].Any(c => c is not (>= '0' and <= '9') and not (>= 'a' and <= 'f')))
                throw new FormatException("Retained search core must describe its original dispatch refusal.");
            result["retained_search_core"] = RetainedSearchCore(searchCore, Label(Get(value, "gate")));
        }
        if (Get(detail, "copied_field_context") is { } context)
        {
            string clause = Label(Get(detail, "source_semantic"));
            if (Label(Get(value, "schema")) != Interface ||
                Label(Get(value, "phase")) != "copied-frame-receiver" ||
                Label(Get(value, "gate")) != "exact-closed-field-type" ||
                !clause.StartsWith("copied-field-type:", StringComparison.Ordinal) || clause.Length is <= 18 or > 52 ||
                clause[18..].Any(c => c is not (>= 'a' and <= 'z') and not '-'))
                throw new FormatException("Copied field context must describe the original exact-field refusal.");
            result["copied_field_context"] = CopiedFieldContext(context);
        }
        return result;
    }

    // [1, [[arm, predicate, witnessId, witnessOp, witnessPc,
    //        exactOwnedCapture, captureClause, factId, factOp, factPc], ...]].
    // This is a value-only producer contract, not a new proof. Maximum 320 UTF8
    // bytes leaves room for hash/size accounting in the existing 512-byte budget.
    private static JsonArray RetainedSearchCore(JsonNode value, string gate)
    {
        if (value is not JsonArray { Count: 2 } core ||
            core[0] is not JsonValue version || !version.TryGetValue<int>(out int v) || v != 1 ||
            core[1] is not JsonArray { Count: >= 1 and <= 2 } rows)
            throw new FormatException("Unsupported retained search core contract.");
        static bool LabelValue(JsonNode? node, int maximum) => node is JsonValue val &&
            val.TryGetValue<string>(out string? s) && s is { Length: > 0 } && s.Length <= maximum &&
            s.All(c => c is >= 'a' and <= 'z' or >= 'A' and <= 'Z' or >= '0' and <= '9' or '-');
        static bool NodeValue(JsonArray row, int offset) => row[offset] == null
            ? row[offset + 1] == null && row[offset + 2] == null
            : row[offset] is JsonValue id && id.TryGetValue<int>(out int number) && number >= 0 &&
                LabelValue(row[offset + 1], 24) && row[offset + 2] is JsonValue pc && pc.TryGetValue<ulong>(out _);
        var arms = new HashSet<int>();
        foreach (JsonNode? item in rows)
        {
            if (item is not JsonArray { Count: 10 } row ||
                row[0] is not JsonValue arm || !arm.TryGetValue<int>(out int a) || a is < -1 or > 1 || !arms.Add(a) ||
                !LabelValue(row[1], 40) || !NodeValue(row, 2) || !NodeValue(row, 7) ||
                row[5] != null && (row[5] is not JsonValue capture || !capture.TryGetValue<bool>(out _)) ||
                (row[5] == null ? row[6] != null || row[7] != null : row[2] == null || !LabelValue(row[6], 32)))
                throw new FormatException("Malformed retained search first-failure facts.");
        }
        if (arms.Contains(-1) ? rows.Count != 1 : !arms.SetEquals(new[] { 0, 1 }))
            throw new FormatException("Retained search refusal must have its root or both actual arms.");
        string Predicate(int arm) => ((JsonArray)rows.Single(row => row![0]!.GetValue<int>() == arm)!)[1]!.GetValue<string>();
        string expectedGate = arms.Contains(-1) ? "search/root:" + Predicate(-1) :
            "search/a0:" + Predicate(0) + "|a1:" + Predicate(1);
        if (gate != expectedGate)
            throw new FormatException("Retained search core labels differ from the original first gate.");
        if (Encode(core).Length > 320)
            throw new FormatException("Retained search core exceeds its bounded contract.");
        return (JsonArray)core.DeepClone();
    }

    // The versioned tuple is documented at the producer. SHA256 describes the full
    // stored key, not the mutable TypeSig graph or a successful metadata proof.
    private static JsonArray CopiedFieldContext(JsonNode value)
    {
        if (value is not JsonArray { Count: 4 } context ||
            context[0] is not JsonValue version || !version.TryGetValue<int>(out int v) || v != 1 ||
            context[1] != null && (context[1] is not JsonValue same || !same.TryGetValue<bool>(out _)))
            throw new FormatException("Unsupported copied field context contract.");
        foreach (int side in new[] { 2, 3 })
        {
            if (context[side] is not JsonArray { Count: 6 } row ||
                row[0] is not JsonValue pc || !pc.TryGetValue<ulong>(out _))
                throw new FormatException("Missing original load PC in copied field context.");
            if (row[1] == null)
            {
                if (row.Skip(1).Any(n => n != null) || context[1] != null)
                    throw new FormatException("Unavailable copied field must retain its PC and explicitly unknown identity.");
                continue;
            }
            if (row[1] is not JsonValue index || !index.TryGetValue<int>(out _) ||
                row[2] is not JsonValue token || !token.TryGetValue<uint>(out _) ||
                row[3] != null && (row[3] is not JsonValue owner || !owner.TryGetValue<int>(out _)) ||
                row[5] != null && (row[5] is not JsonValue canonical || !canonical.TryGetValue<bool>(out _)))
                throw new FormatException("Invalid copied field identity tuple.");
            if (row[4] == null) continue;
            if (row[4] is not JsonArray { Count: 2 } key ||
                key[0] is not JsonValue hashValue || !hashValue.TryGetValue<string>(out string? hash) || hash == null ||
                hash.Length != 43 ||
                hash.Any(c => c is not (>= 'A' and <= 'Z') and not (>= 'a' and <= 'z') and
                    not (>= '0' and <= '9') and not '-' and not '_') ||
                key[1] is not JsonValue length || !length.TryGetValue<int>(out int characters) || characters < 0)
                throw new FormatException("Invalid complete stored-key digest context.");
        }
        return (JsonArray)context.DeepClone();
    }
    public static JsonObject Compact(JsonObject shape, int limit)
    {
        byte[] raw = Encode(shape);
        if (raw.Length <= limit) return (JsonObject)shape.DeepClone();
        if (Get(shape, "retained_search_core") is { } searchCore)
        {
            var essential = new JsonObject
            {
                ["semantic_sha256"] = Hash(raw), ["semantic_bytes"] = raw.Length,
                ["semantic_details_compacted"] = true,
                ["retained_search_core"] = Copy(searchCore),
            };
            if (Encode(essential).Length > limit)
                throw new FormatException("Compact budget cannot retain search first-failure facts.");
            return essential;
        }
        if (Get(shape, "copied_field_context") is { } context)
        {
            var essential = new JsonObject
            {
                ["semantic_sha256"] = Hash(raw), ["semantic_bytes"] = raw.Length,
                ["semantic_details_compacted"] = true,
                ["source_semantic"] = Copy(Get(shape, "source_semantic")),
                ["copied_field_context"] = Copy(context),
            };
            // Default 512-byte compact samples retain this entire bounded contract.
            // A deliberately smaller budget is an explicit malformed event, never
            // a silently successful record containing only a hash of lost identities.
            if (Encode(essential).Length > limit)
                throw new FormatException("Compact budget cannot retain copied field identity context.");
            return essential;
        }
        var result = new JsonObject
        {
            ["semantic_sha256"] = Hash(raw), ["semantic_bytes"] = raw.Length,
            ["semantic_details_compacted"] = true,
            ["actual_node"] = Leaf(Get(shape, "actual_node")),
            ["source_semantic"] = Copy(Get(shape, "source_semantic")),
            ["source_kind"] = Copy(Get(Get(shape, "source"), "kind")),
            ["target_kind"] = Copy(Get(Get(shape, "target"), "kind")),
        };
        if (Encode(result).Length > limit)
            return new JsonObject { ["semantic_sha256"] = Hash(raw), ["semantic_bytes"] = raw.Length,
                ["semantic_details_compacted"] = true };
        return result;
    }
}
