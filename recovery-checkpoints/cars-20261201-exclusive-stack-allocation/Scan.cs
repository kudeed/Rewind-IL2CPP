using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;

if (args.Length != 3) throw new ArgumentException("native metadata output.json");
if (File.Exists(args[2])) throw new IOException("Preserve previous scan");
string Hash(byte[] b) => Convert.ToHexString(SHA256.HashData(b)).ToLowerInvariant();
byte[] native = File.ReadAllBytes(args[0]), metadata = File.ReadAllBytes(args[1]);
if (!UnityVersion.TryParse("6000.3.11f1", out var version)) throw new InvalidDataException();
var image = NativeImage.Load(native, "original");
var model = Il2CppModel.Load(image, metadata, version);
if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) throw new InvalidDataException("ARM64 expected");
var scope = new HashSet<string> { "Assembly-CSharp", "Assembly-CSharp-firstpass", "EnvKit" };
var definitions = model.Methods.Where(m => scope.Contains(m.DeclaringType.Assembly.Name)).ToArray();
var instances = model.MethodInsts.Where(m => scope.Contains(m.Method.DeclaringType.Assembly.Name) && m.Address != 0).ToArray();
var allRanges = image.FunctionTable.Where(f => !f.Chained).OrderBy(f => f.Start).ToArray();
var exact = allRanges.GroupBy(f => f.Start).ToDictionary(g => g.Key, g => g.Max(f => f.End));
var allStarts = model.Methods.Select(m => m.Address).Concat(model.MethodInsts.Select(m => m.Address))
    .Concat(image.FunctionTable.Select(f => f.Start)).Where(a => a != 0).Distinct().Order().ToArray();
var addresses = definitions.Where(m => m.Address != 0).Select(m => m.Address).Concat(instances.Select(i => i.Address)).Distinct().Order().ToArray();
var rows = new List<object>(); var candidates = new List<object>(); var uncovered = new List<object>();
long scannedBytes = 0; int pairs = 0, exactBodies = 0, conservativeBodies = 0;
foreach (ulong start in addresses)
{
    ulong end; string rangeKind;
    if (exact.TryGetValue(start, out end)) { rangeKind = "original-unwind-function"; exactBodies++; }
    else
    {
        int next = Array.BinarySearch(allStarts, start); if (next < 0) throw new InvalidDataException(); next++;
        var section = image.Sections.SingleOrDefault(s => s.IsExecutable && s.Contains(start));
        if (section == null) { uncovered.Add(new { start = $"0x{start:x}", reason = "no-executable-section" }); continue; }
        end = next < allStarts.Length && allStarts[next] <= section.End ? allStarts[next] : section.End;
        rangeKind = "conservative-next-known-start"; conservativeBodies++;
    }
    if (end <= start || end - start > int.MaxValue || !image.IsMapped(start, (int)(end - start)))
    { uncovered.Add(new { start = $"0x{start:x}", reason = "unmapped-or-invalid-extent" }); continue; }
    var sites = new List<(ulong Address, int Register, long Bytes)>();
    for (ulong at = start; at + 8 <= end; at += 4)
    {
        uint word = image.U32(at), register = word & 31;
        if (register == 31 || (word & 0xff8003e0u) != 0xd10003e0u || image.U32(at + 4) != (0x9100001fu | (register << 5))) continue;
        long count = ((word >> 10) & 4095u) << (((word >> 22) & 1) == 0 ? 0 : 12);
        if (count > 0) sites.Add((at, (int)register, count));
    }
    var identities = definitions.Where(m => m.Address == start).Select(m => new { index = m.Index, assembly = m.DeclaringType.Assembly.Name,
        type = m.DeclaringType.ReflectionName, name = m.Name, token = $"0x{m.Token:x8}", genericInstance = false })
        .Concat(instances.Where(m => m.Address == start).Select(m => new { index = m.Method.Index, assembly = m.Method.DeclaringType.Assembly.Name,
        type = m.Method.DeclaringType.ReflectionName, name = m.Method.Name, token = $"0x{m.Method.Token:x8}", genericInstance = true })).Distinct().ToArray();
    object row = new { start = $"0x{start:x}", end = $"0x{end:x}", rangeKind, bytes = end-start,
        nativeSha256 = Hash(image.Span(start, (int)(end-start)).ToArray()), identities,
        allocationPairs = sites.Select(s => new { address = $"0x{s.Address:x}", s.Register, s.Bytes }).ToArray(),
        duplicateExtents = sites.GroupBy(s => s.Bytes).Where(g => g.Count() > 1).Select(g => new { bytes = g.Key, sites = g.Select(s => $"0x{s.Address:x}").ToArray() }).ToArray() };
    rows.Add(row); scannedBytes += (long)(end-start); pairs += sites.Count;
    if (sites.GroupBy(s => s.Bytes).Any(g => g.Count() > 1)) candidates.Add(row);
}
var result = new { schema = "original-native-duplicate-stack-allocation-scan/v1", complete = uncovered.Count == 0,
    native = new { path = Path.GetFullPath(args[0]), sha256 = Hash(native) }, metadata = new { path = Path.GetFullPath(args[1]), sha256 = Hash(metadata) },
    assemblies = definitions.GroupBy(m => m.DeclaringType.Assembly.Name).Select(g => new { name = g.Key, definitions = g.Count(), directlyAddressed = g.Count(m => m.Address != 0),
        genericInstances = instances.Count(i => i.Method.DeclaringType.Assembly.Name == g.Key) }).ToArray(),
    scopeDefinitions = definitions.Length, genericInstanceRows = instances.Length, uniqueNativeBodies = addresses.Length,
    exactBodies, conservativeBodies, scannedBytes, constantAllocationPairCount = pairs, candidateBodyCount = candidates.Count,
    candidates, uncovered, bodies = rows,
    contract = "Complete byte scan of every mapped original body in the three named assemblies, including metadata generic instances. Repeated constant SUB-register,SP,#extent; MOV SP,register pairs form a conservative same-rule candidate set. Equal extents alone do not prove equal entry-SP displacement or exclusive control flow. Candidates require cached IR or targeted current recovery proof. No game methods were recovered or source bodies changed by this scan.",
    wholeGameSemanticAcceptance = false };
File.WriteAllText(args[2], JsonSerializer.Serialize(result, new JsonSerializerOptions { WriteIndented = true }) + "\n");
Console.WriteLine(JsonSerializer.Serialize(new { result.complete, result.scopeDefinitions, result.genericInstanceRows, result.uniqueNativeBodies, result.exactBodies,
    result.conservativeBodies, result.scannedBytes, result.constantAllocationPairCount, result.candidateBodyCount, candidateIdentities = candidates }));
