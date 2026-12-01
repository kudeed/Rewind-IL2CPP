using System.Globalization;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;

// Original Android bytes stay in the private external supplement, never in this source commit.
// This opt-in suite has not been run. It does not claim desktop COM behavior or mobile acceptance.
internal static class RuntimeIsInstFullNativeCases
{
    internal static void Run(string fixturePath)
    {
        using JsonDocument supplement = JsonDocument.Parse(File.ReadAllText(fixturePath));
        JsonElement root = supplement.RootElement;
        string basePath = Path.Combine(AppContext.BaseDirectory, "native-bodies.json");
        byte[] baseBytes = File.ReadAllBytes(basePath);
        Check(Hash(baseBytes) == root.GetProperty("base_fixture").GetProperty("sha256").GetString(), "frozen base fixture");
        using JsonDocument baseFixture = JsonDocument.Parse(baseBytes);
        Check(root.GetProperty("native_sha256").GetString() ==
            baseFixture.RootElement.GetProperty("native_sha256").GetString(), "same original native image");
        var bodies = new Dictionary<ulong, A64Instruction[]>();
        void AddBodies(JsonElement rows)
        {
            foreach (JsonElement row in rows.EnumerateArray())
            {
                ulong at = row.GetProperty("address").GetUInt64();
                byte[] bytes = Convert.FromHexString(row.GetProperty("bytes").GetString()!);
                Check(bytes.Length > 0 && bytes.Length % 4 == 0 && Hash(bytes) == row.GetProperty("sha256").GetString(), "body bytes and hash");
                var decoded = Enumerable.Range(0, bytes.Length / 4)
                    .Select(i => A64Decoder.Decode(BitConverter.ToUInt32(bytes, i * 4), at + (ulong)i * 4)).ToArray();
                if (bodies.TryGetValue(at, out var old)) Check(old.Select(i => i.Word).SequenceEqual(decoded.Select(i => i.Word)), "same overlapping frozen body");
                bodies[at] = decoded;
            }
        }
        AddBodies(baseFixture.RootElement.GetProperty("bodies")); AddBodies(root.GetProperty("bodies"));
        var exports = baseFixture.RootElement.GetProperty("exports").EnumerateObject()
            .ToDictionary(x => x.Name, x => x.Value.GetUInt64());
        foreach (JsonProperty p in root.GetProperty("exports").EnumerateObject()) exports[p.Name] = p.Value.GetProperty("address").GetUInt64();
        Dictionary<ulong, string> Named(string name, string property) => root.GetProperty(name).EnumerateObject()
            .ToDictionary(x => ulong.Parse(x.Name, CultureInfo.InvariantCulture), x => x.Value.GetProperty(property).GetString()!);
        var imports = Named("imports", "name"); var slots = Named("slot_symbols", "name"); var texts = Named("texts", "text");
        var executable = root.GetProperty("executable_endpoints").EnumerateArray().Select(x => x.GetProperty("address").GetUInt64()).ToHashSet();
        executable.UnionWith(bodies.Keys);
        var unwinds = new Dictionary<ulong, Arm64RuntimeIsInstEffectsShape.CppUnwind>();
        var ends = new Dictionary<ulong, ulong>();
        foreach (JsonElement row in root.GetProperty("unwind").EnumerateArray())
        {
            ulong start = row.GetProperty("start").GetUInt64();
            var table = new ItaniumExceptionTable { Lsda = row.GetProperty("lsda").GetUInt64() };
            foreach (JsonElement c in row.GetProperty("call_sites").EnumerateArray())
                table.CallSites.Add(new CallSite(c.GetProperty("start").GetUInt64(), c.GetProperty("end").GetUInt64(),
                    c.GetProperty("landing_pad").GetUInt64(), c.GetProperty("action").GetInt32(), c.GetProperty("filter").GetInt64(),
                    c.GetProperty("catch_all").GetBoolean()));
            unwinds.Add(start, new(table, Convert.FromHexString(row.GetProperty("cfi").GetString()!),
                Convert.FromHexString(row.GetProperty("raw_lsda").GetString()!)));
            ends.Add(start, row.GetProperty("end").GetUInt64());
        }
        A64Instruction[] Body(ulong at) => bodies.GetValueOrDefault(at) ?? [];
        ulong? Export(string name) => exports.TryGetValue(name, out ulong at) ? at : null;
        ulong? Pointer(ulong at) => at == 0x4CF2430 ? 0x51B5470UL : null; // unchanged original base fixture contract
        string? Text(ulong at) => texts.GetValueOrDefault(at) ?? (at switch { 0xD15493 => "System", 0xD295BC => "Object", 0xD3DB6E => "", _ => null });
        Arm64RuntimeIsInstEffectsShape.CppUnwind? Unwind(ulong start, ulong end) =>
            ends.GetValueOrDefault(start) == end ? unwinds.GetValueOrDefault(start) : null;
        var ordinary = Arm64ManagedIsInstShape.FromExports(Export, Body, Pointer, Text,
            KlassLayout.For(MetaVersion.V31_1, 8, new UnityVersion(2022, 3, 62, 'f', 2)));
        Check(ordinary != null, "ordinary whole helper contract");
        Arm64RuntimeIsInstEffectsShape.Anchors? Anchors() =>
            Arm64RuntimeIsInstEffectsShape.FromExports(Export, Body, at => imports.GetValueOrDefault(at),
                at => slots.GetValueOrDefault(at), Text, executable.Contains);
        bool Matches()
        {
            var anchors = Anchors();
            return anchors != null && Arm64RuntimeIsInstEffectsShape.Matches(Body(0x1EF5334), ordinary!, anchors,
                Body, Pointer, at => imports.GetValueOrDefault(at), at => slots.GetValueOrDefault(at), Text, Unwind);
        }
        Check(Matches(), "full original closed-interface helper contract");
        int negative = 0;
        void Reject(string message) { Check(!Matches(), message); negative++; }
        void Change(ulong at, int index, uint word, string reason)
        {
            var saved = bodies[at];
            var replacement = (A64Instruction[])saved.Clone();
            replacement[index] = A64Decoder.Decode(word, saved[index].Address);
            bodies[at] = replacement;
            try { Reject(reason); } finally { bodies[at] = saved; }
        }
        uint Branch(ulong from, ulong target)
        {
            long offset = checked((long)target - (long)from);
            Check(offset % 4 == 0 && offset >= -(1L << 27) && offset < (1L << 27), "bounded BL redirection");
            return 0x94000000U | ((uint)(offset / 4) & 0x03FFFFFFU);
        }
        // Full schedules, not just marker names or nonempty bodies.
        foreach (ulong at in new[] { 0x1F089F4UL, 0x1F08A84UL, 0x1FD2788UL, 0x1FBA9B8UL, 0x1FD258CUL, 0x1FD2664UL, 0x1FD2810UL })
        {
            var original = bodies[at];
            for (int i = 0; i < original.Length; i++) Change(at, i, 0, $"full instruction {at:X}:{i}");
            bodies[at] = original[..^1];
            try { Reject($"truncated full body {at:X}"); } finally { bodies[at] = original; }
        }
        foreach (int index in new[] { 7, 13, 19 })
            Change(0x1FD2788, index, Branch(Body(0x1FD2788)[index].Address, 0x1F1027C),
                "resume cannot redirect an ABI endpoint to an unrelated nonempty executable function");
        foreach (int index in new[] { 12, 14, 19, 42 })
            Change(0x1FD2810, index, Branch(Body(0x1FD2810)[index].Address, 0x1F1027C),
                "forced phase uses the independently bound cursor endpoints");
        ulong rethrow = exports["__cxa_rethrow"];
        exports.Remove("__cxa_rethrow");
        try { Reject("public C++ ABI anchor required"); } finally { exports["__cxa_rethrow"] = rethrow; }
        executable.Remove(0x1FD67A4);
        try { Reject("no-FDE getcontext must still be a mapped executable entry"); } finally { executable.Add(0x1FD67A4); }
        foreach (ulong start in unwinds.Keys.ToArray())
        {
            var original = unwinds[start];
            for (int i = 0; i < original.RawLsda.Length; i++)
            {
                byte[] bytes = (byte[])original.RawLsda.Clone(); bytes[i] ^= 0x80;
                unwinds[start] = original with { RawLsda = bytes };
                try { Reject($"all raw LSDA bytes, including encoding/action/length/padding {start:X}:{i}"); }
                finally { unwinds[start] = original; }
            }
            // Parsed call-site equality cannot hide the old reader's 0x01 -> 0x81 encoding alias.
            byte[] indirect = (byte[])original.RawLsda.Clone(); indirect[3] = 0x81;
            unwinds[start] = original with { RawLsda = indirect };
            try { Reject("indirect ULEB call-site encoding is not canonical"); } finally { unwinds[start] = original; }
            byte[] cfi = (byte[])original.Cfi.Clone(); cfi[0] ^= 1;
            unwinds[start] = original with { Cfi = cfi };
            try { Reject("CFI must preserve the original cleanup frame"); } finally { unwinds[start] = original; }
            var site = original.Table.CallSites[^1];
            original.Table.CallSites[^1] = site with { Action = site.Action + 1 };
            try { Reject("parsed action semantics also constrained"); } finally { original.Table.CallSites[^1] = site; }
            unwinds.Remove(start);
            try { Reject("missing unwind evidence is not no-throw evidence"); } finally { unwinds[start] = original; }
        }
        Check(Matches(), "fixture restored after every mutation");
        Console.WriteLine($"RUNTIME_ISINST_FULL_NATIVE_PASS negative={negative}");
    }

    private static string Hash(byte[] bytes) => Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
    private static void Check(bool condition, string message)
    {
        if (!condition) throw new InvalidOperationException(message);
    }
}
