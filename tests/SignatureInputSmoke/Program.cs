using Rewind.Analysis.Runtime;
string root = args.Single();
string temporary = Path.Combine(Path.GetTempPath(), "rewind-signatures-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(temporary);
try
{
    var originals = Directory.GetFiles(root, "*.sig");
    if (originals.Length == 0) throw new Exception("No shipped signature libraries tested.");
    foreach (string path in originals)
    {
        var library = HelperLibrary.Load(path);
        string output = Path.Combine(temporary, Path.GetFileName(path));
        library.Save(output);
        var loaded = HelperLibrary.Load(output);
        if (loaded.Unity != library.Unity || loaded.Arch != library.Arch ||
            loaded.Platform != library.Platform || loaded.Entries.Count != library.Entries.Count)
            throw new Exception("Signature round trip changed identity or record count: " + path);
    }
    string original = File.ReadAllText(originals[0]);
    string[] lines = original.Split('\n', StringSplitOptions.RemoveEmptyEntries);
    string header = lines[0];
    string record = lines[1];
    string[] fields = record.Split('\t');
    var malformed = new List<string> { "", header, record, header + "\ninvalid", header + "\n" + record + "\n# bad header" };
    malformed.Add(header.Replace("Arm64", "InvalidArch").Replace("X64", "InvalidArch") + "\n" + record);
    foreach ((int column, string value) in new[] { (0, "UnknownHelper"), (2, "yes"), (3, "-1"), (5, "true"), (9, "2"), (1, "-1") })
    {
        var broken = (string[])fields.Clone();
        broken[column] = value;
        malformed.Add(header + "\n" + string.Join('\t', broken));
    }
    foreach (string text in malformed)
    {
        string file = Path.Combine(temporary, "invalid.sig");
        File.WriteAllText(file, text);
        try { HelperLibrary.Load(file); }
        catch (FormatException) { continue; }
        throw new Exception("Invalid signature input accepted: " + text);
    }
    try { HelperLibrary.Load(Path.Combine(temporary, "missing.sig")); throw new Exception("Missing input accepted."); }
    catch (FileNotFoundException) { }
    Console.WriteLine($"PASS: {originals.Length} shipped libraries, round trips, {malformed.Count} malformed cases and missing input.");
}
finally { Directory.Delete(temporary, recursive: true); }
