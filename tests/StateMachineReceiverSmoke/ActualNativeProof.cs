using System.Globalization;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

internal static class ActualNativeProof
{
    internal static void Check()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-receiver.json")));
        static ulong Address(JsonElement value) => ulong.Parse(value.GetString()![2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture);
        var bodies = json.RootElement.GetProperty("functions").EnumerateArray().Select(f =>
            (Start: Address(f.GetProperty("start")), End: Address(f.GetProperty("end")),
             Bytes: Convert.FromHexString(f.GetProperty("hex").GetString()!), Sha: f.GetProperty("sha256").GetString()!)).ToArray();
        foreach (var body in bodies)
            Program.Check((ulong)body.Bytes.Length == body.End - body.Start &&
                Convert.ToHexString(SHA256.HashData(body.Bytes)).Equals(body.Sha, StringComparison.OrdinalIgnoreCase),
                "complete real native function bytes bind their frozen SHA");
        var image = new Image(bodies.Select(b => (b.Start, b.End, b.Bytes)).ToArray());
        ulong target = Address(json.RootElement.GetProperty("target")), site = Address(json.RootElement.GetProperty("callsite"));
        var callee = bodies.Single(b => b.Start == target);
        Program.Check(Arm64ReceiverProof.IsUnused(image, callee.Start, callee.End),
            "real target all entry paths kill x0 before consumption");
        Program.Check(Arm64ReceiverProof.ExactDirectTransfer(image, site, target, false),
            "real guarded callsite names the exact direct callee");
        Program.Check(!Arm64ReceiverProof.ExactDirectTransfer(image, site, target + 4, false),
            "real callsite does not prove a shifted target");
    }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image((ulong Start, ulong End, byte[] Bytes)[] bodies)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = bodies.Min(b => b.Start); Memory = new byte[checked((int)(bodies.Max(b => b.End) - MemoryBase))];
            foreach (var body in bodies)
            {
                body.Bytes.CopyTo(Memory, checked((int)(body.Start - MemoryBase)));
                Sections.Add(new ImageSection(".text", body.Start, body.End - body.Start, SectionFlags.Read | SectionFlags.Execute));
                FunctionTable.Add(new FunctionRange(body.Start, body.End, 0));
            }
        }
    }
}
