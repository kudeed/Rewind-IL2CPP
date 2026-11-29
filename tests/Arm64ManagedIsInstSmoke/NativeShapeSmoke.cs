using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Metadata;

internal static class NativeShapeSmoke
{
    internal static void Run()
    {
        using JsonDocument fixture = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        var bodies = new Dictionary<ulong, A64Instruction[]>();
        foreach (JsonElement row in fixture.RootElement.GetProperty("bodies").EnumerateArray())
        {
            ulong at = row.GetProperty("address").GetUInt64();
            byte[] bytes = Convert.FromHexString(row.GetProperty("bytes").GetString()!);
            Check(Convert.ToHexString(SHA256.HashData(bytes)).Equals(row.GetProperty("sha256").GetString(), StringComparison.OrdinalIgnoreCase),
                "frozen byte fixture hash");
            bodies.Add(at, Enumerable.Range(0, bytes.Length / 4)
                .Select(i => A64Decoder.Decode(BitConverter.ToUInt32(bytes, i * 4), at + (ulong)i * 4)).ToArray());
        }
        var exports = fixture.RootElement.GetProperty("exports").EnumerateObject().ToDictionary(x => x.Name, x => x.Value.GetUInt64());
        A64Instruction[] Body(ulong at) => bodies.GetValueOrDefault(at) ?? [];
        ulong? Export(string name) => exports.TryGetValue(name, out ulong at) ? at : null;
        ulong? Pointer(ulong at) => at == 0x4CF2430 ? 0x51B5470UL : null;
        string? Text(ulong at) => at switch { 0xD15493 => "System", 0xD295BC => "Object", 0xD3DB6E => "C", _ => null };
        KlassLayout Layout() => KlassLayout.For(MetaVersion.V31_1, 8, new UnityVersion(2022, 3, 62, 'f', 2));
        Arm64ManagedIsInstShape.Contract? Contract() => Arm64ManagedIsInstShape.FromExports(Export, Body, Pointer, Text, Layout());
        int positive = 0, negative = 0;
        var known = Contract();
        Check(known is { Assignable: 0x1EE10C4, Defaults: 0x51B5470, Flags: 0x118, TypeCode: 0x2A }, "complete public anchors"); positive++;
        A64Instruction[] original = Body(0x1EF5334);
        bool Matches(A64Instruction[] value) => Arm64ManagedIsInstShape.Matches(value, known!, Body, Pointer);
        Check(Matches(original), "entire native IsInst implementation"); positive++;
        Check(Body(0x1F2D8D0) is [{ Op: A64Op.B, Target: 0x1EF5334 }], "entire public caller thunk"); positive++;
        Check(!Matches(original[..^1]), "truncated epilogue"); negative++;
        Check(!Matches(original.Append(A64Decoder.Decode(0xD65F03C0, original[^1].Address + 4)).ToArray()), "neighbour function"); negative++;
        for (int i = 0; i < original.Length; i++)
        {
            var mutant = (A64Instruction[])original.Clone();
            mutant[i] = A64Decoder.Decode(0, mutant[i].Address);
            Check(!Matches(mutant), "every native instruction constrained: " + i); negative++;
        }
        Check(!Arm64ManagedIsInstShape.Matches(original, known! with { Assignable = known!.Assignable + 4 }, Body, Pointer),
            "assignability is an exact export target"); negative++;
        Check(!Arm64ManagedIsInstShape.Matches(original, known! with { Defaults = known!.Defaults + 8 }, Body, Pointer),
            "fallback must use the proven System.Object slot"); negative++;
        Check(!Arm64ManagedIsInstShape.Matches(original, known! with { Flags = known!.Flags + 1 }, Body, Pointer),
            "unrecognized class layout"); negative++;
        Check(!Arm64ManagedIsInstShape.Matches(original, known!, Body, _ => null), "unresolved/mutable GOT"); negative++;
        foreach (ulong cache in new[] { original[28].Target, original[41].Target })
        {
            var saved = bodies[cache]; bodies[cache] = [];
            Check(!Matches(original), "cold path still needs complete function extents"); negative++;
            bodies[cache] = saved;
        }

        foreach (string name in exports.Keys.ToArray())
        {
            ulong at = exports[name]; exports.Remove(name);
            Check(Contract() == null, "missing public anchor " + name); negative++;
            exports[name] = at;
        }
        foreach (ulong at in new[] { exports["il2cpp_class_is_assignable_from"], exports["il2cpp_class_is_interface"],
                                     exports["il2cpp_get_corlib"], exports["il2cpp_class_from_name"], exports["il2cpp_init"],
                                     0x1F1BC08UL })
        {
            var saved = bodies[at];
            for (int i = 0; i < saved.Length; i++)
            {
                var mutant = (A64Instruction[])saved.Clone();
                mutant[i] = A64Decoder.Decode(0, mutant[i].Address);
                bodies[at] = mutant;
                Check(Contract() == null, $"public anchor instruction {at:X}:{i}"); negative++;
            }
            bodies[at] = saved;
        }
        var initializer = Body(0x1F63A74);
        int slot = Array.FindIndex(initializer, i => i.Word == 0xF9000A80);
        Check(slot >= 9, "object initialization record present"); positive++;
        for (int i = slot - 9; i <= slot; i++)
        {
            var mutant = (A64Instruction[])initializer.Clone();
            mutant[i] = A64Decoder.Decode(0, mutant[i].Address);
            bodies[0x1F63A74] = mutant;
            Check(Contract() == null, "object slot call/dataflow instruction " + i); negative++;
        }
        bodies[0x1F63A74] = initializer;
        var bypass = (A64Instruction[])initializer.Clone();
        uint jump = 0x14000000U | (uint)((initializer[slot - 7].Address - initializer[0].Address) / 4);
        bypass[0] = A64Decoder.Decode(jump, initializer[0].Address);
        Check(!Arm64ManagedIsInstShape.ObjectSlot(bypass, 0x1EE2A3C, 0x51B5470, Text),
            "branch into the object lookup cannot bypass its root definition"); negative++;
        Check(Arm64ManagedIsInstShape.FromExports(Export, Body, Pointer,
            at => at == 0xD295BC ? "String" : Text(at), Layout()) == null, "Object literal cannot be guessed"); negative++;
        Check(Arm64ManagedIsInstShape.FromExports(Export, Body, Pointer, _ => null, Layout()) == null,
            "immutable literal evidence required"); negative++;
        Check(!Arm64ManagedIsInstShape.ObjectSlot(initializer.Concat(initializer).ToArray(), 0x1EE2A3C, 0x51B5470, Text),
            "ambiguous default object writes"); negative++;
        var wrongLayout = Layout(); wrongLayout.ByvalArg += 8;
        Check(Arm64ManagedIsInstShape.FromExports(Export, Body, Pointer, Text, wrongLayout) == null, "wrong type-code field"); negative++;
        Console.WriteLine($"MANAGED_ISINST_NATIVE_SHAPE_PASS positive={positive} negative={negative}");
    }
    private static void Check(bool condition, string message)
    {
        if (!condition) throw new InvalidOperationException(message);
    }
}
