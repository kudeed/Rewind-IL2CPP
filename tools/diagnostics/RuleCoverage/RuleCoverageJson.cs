using System.Globalization;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;

namespace Rewind.Diagnostics.RuleCoverage;

// Stable projection keys use integers and strings. Object property order is
// canonicalized; mutable producer object identities never enter a site key.
public static class RuleCoverageJson
{
    public static readonly UTF8Encoding Utf8 = new(false, true);
    public static JsonObject Object(JsonNode? value) => value as JsonObject ?? new();
    public static JsonNode? Copy(JsonNode? value) => value?.DeepClone();
    public static JsonNode? Get(JsonNode? value, string name) =>
        value is JsonObject obj && obj.TryGetPropertyValue(name, out var child) ? child : null;
    public static JsonNode? Fallback(JsonObject value, string first, string second) =>
        value.ContainsKey(first) ? Copy(value[first]) : Copy(Get(value, second));
    public static JsonObject Pick(JsonNode? value, params string[] names)
    {
        var result = new JsonObject();
        foreach (string name in names) result[name] = Copy(Get(value, name));
        return result;
    }
    public static JsonNode Parse(string text) => JsonNode.Parse(text, documentOptions: new JsonDocumentOptions
        { MaxDepth = 64, CommentHandling = JsonCommentHandling.Disallow, AllowTrailingCommas = false })
        ?? throw new FormatException("A JSON value is required.");
    public static string Label(JsonNode? value, int maximumBytes = 128)
    {
        if (value is not JsonValue v || !v.TryGetValue<string>(out var text) ||
            string.IsNullOrEmpty(text) || Utf8.GetByteCount(text) > maximumBytes)
            throw new FormatException("Missing, non-string or overlong label.");
        return text;
    }
    public static string Label(string text, int maximumBytes = 128) => Label(JsonValue.Create(text), maximumBytes);
    public static string? Pc(JsonNode? value)
    {
        if (value == null) return null;
        string text;
        if (value is JsonValue v && v.TryGetValue<string>(out var s)) text = s;
        else if (value.GetValueKind() == JsonValueKind.Number) text = value.ToJsonString();
        else throw new FormatException("Invalid native PC.");
        bool hex = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase);
        string digits = hex ? text[2..] : text;
        if (digits.Length == 0 || (!hex && digits.Length > 1 && digits[0] == '0') ||
            !ulong.TryParse(digits, hex ? NumberStyles.AllowHexSpecifier : NumberStyles.None,
                CultureInfo.InvariantCulture, out ulong pc))
            throw new FormatException("Invalid native PC.");
        return $"0x{pc:X}";
    }
    public static string? Pc(string? value) => Pc(value == null ? null : JsonValue.Create(value));
    public static long Add(long count, long amount = 1) =>
        amount < 0 ? throw new ArgumentOutOfRangeException(nameof(amount)) :
        count >= long.MaxValue - amount ? long.MaxValue : count + amount;
    public static long Count(JsonNode? node, string name)
    {
        if (Get(node, name) is not JsonValue value || value.GetValueKind() != JsonValueKind.Number ||
            !long.TryParse(value.ToJsonString(), NumberStyles.None, CultureInfo.InvariantCulture, out long result) || result < 0)
            throw new FormatException("Missing or invalid counter: " + name);
        return result;
    }
    public static byte[] Encode(JsonNode? value)
    {
        var text = new StringBuilder();
        Write(value, text, 0);
        return Utf8.GetBytes(text.ToString());
    }
    public static string Text(JsonNode? value) => Utf8.GetString(Encode(value));
    public static string Hash(JsonNode? value) => Hash(Encode(value));
    public static string Hash(byte[] data) => Convert.ToHexString(SHA256.HashData(data)).ToLowerInvariant();

    private static void Write(JsonNode? value, StringBuilder output, int depth)
    {
        if (depth > 96) throw new FormatException("JSON depth exceeds the output contract.");
        if (value == null) { output.Append("null"); return; }
        if (value is JsonObject obj)
        {
            output.Append('{'); bool first = true;
            foreach (var item in obj.OrderBy(p => p.Key, UnicodeOrder.Instance))
            {
                if (!first) output.Append(','); first = false;
                WriteString(item.Key, output); output.Append(':'); Write(item.Value, output, depth + 1);
            }
            output.Append('}'); return;
        }
        if (value is JsonArray array)
        {
            output.Append('[');
            for (int i = 0; i < array.Count; i++)
            { if (i != 0) output.Append(','); Write(array[i], output, depth + 1); }
            output.Append(']'); return;
        }
        if (value.GetValueKind() == JsonValueKind.String)
        { WriteString(value.GetValue<string>(), output); return; }
        // Producer numeric facts are integral; keep JSON numeric values, not
        // locale-sensitive strings. Raw payload hashes are informational only.
        output.Append(value.ToJsonString());
    }
    private static void WriteString(string text, StringBuilder output)
    {
        _ = Utf8.GetByteCount(text); // Reject an unpaired UTF-16 surrogate.
        output.Append('"');
        foreach (char c in text)
        {
            switch (c)
            {
                case '"': output.Append("\\\""); break;
                case '\\': output.Append("\\\\"); break;
                case '\b': output.Append("\\b"); break;
                case '\f': output.Append("\\f"); break;
                case '\n': output.Append("\\n"); break;
                case '\r': output.Append("\\r"); break;
                case '\t': output.Append("\\t"); break;
                default:
                    if (c < 0x20) output.Append("\\u").Append(((int)c).ToString("x4", CultureInfo.InvariantCulture));
                    else output.Append(c);
                    break;
            }
        }
        output.Append('"');
    }
    // Match scalar Unicode ordering rather than ordering UTF-16 surrogate halves.
    private sealed class UnicodeOrder : IComparer<string>
    {
        public static readonly UnicodeOrder Instance = new();
        public int Compare(string? a, string? b)
        {
            if (a == null || b == null) return a == b ? 0 : a == null ? -1 : 1;
            var left = a.EnumerateRunes().GetEnumerator(); var right = b.EnumerateRunes().GetEnumerator();
            while (true)
            {
                bool l = left.MoveNext(), r = right.MoveNext();
                if (!l || !r) return l == r ? 0 : l ? 1 : -1;
                int comparison = left.Current.Value.CompareTo(right.Current.Value);
                if (comparison != 0) return comparison;
            }
        }
    }
}
