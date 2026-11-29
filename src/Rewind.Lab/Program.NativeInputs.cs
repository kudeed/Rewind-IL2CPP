using Rewind.Analysis;

namespace Rewind.Lab;

internal static partial class Program
{
    private static (string Path, string Sha256)? _burstInputOptions, _unityInputOptions;

    // Keep each command's positional syntax and remove only explicit, paired dependency options.
    private static string[] ReadNativeInputOptions(string[] args)
    {
        var inputs = new Dictionary<string, string>(StringComparer.Ordinal);
        var positional = new List<string>();
        for (int i = 0; i < args.Length; i++)
        {
            string option = args[i];
            if (option is not ("--burst-image" or "--burst-sha256" or "--unity-image" or "--unity-sha256"))
            {
                positional.Add(option);
                continue;
            }
            if (++i >= args.Length || string.IsNullOrWhiteSpace(args[i]) || args[i].StartsWith("--", StringComparison.Ordinal))
                throw new ArgumentException(option + " requires a value.");
            if (!inputs.TryAdd(option, args[i]))
                throw new ArgumentException(option + " may be specified only once.");
        }
        (string Path, string Sha256)? Pair(string prefix)
        {
            bool hasPath = inputs.TryGetValue(prefix + "-image", out string? path);
            bool hasHash = inputs.TryGetValue(prefix + "-sha256", out string? hash);
            if (hasPath != hasHash)
                throw new ArgumentException(prefix + "-image and " + prefix + "-sha256 must be supplied together.");
            if (!hasPath) return null;
            if (hash!.Length != 64 || !hash.All(char.IsAsciiHexDigit))
                throw new ArgumentException(prefix + "-sha256 requires a complete SHA-256.");
            return (path!, hash);
        }
        var burst = Pair("--burst");
        var unity = Pair("--unity");
        if ((burst != null || unity != null) && (positional.Count == 0 || positional[0] is not
            ("norm" or "ir" or "generic-try" or "pinvoke" or "marker-patterns" or "copy-check" or
             "inline-why" or "frame-dump" or "pdb-labels" or "hir" or "type-stats" or "hir-stats" or
             "inline-check" or "gap-cover" or "nearest" or "code")))
            throw new ArgumentException("Native inputs apply only to lab commands that create a program analysis.");
        _burstInputOptions = burst;
        _unityInputOptions = unity;
        return positional.ToArray();
    }

    internal static ProgramAnalysis BindNativeInputs(ProgramAnalysis program)
    {
        if (_burstInputOptions is { } burst)
        {
            NativeInputIdentity identity = program.BindBurstImage(burst.Path, burst.Sha256);
            Console.WriteLine($"burst input: {identity.Path}, {identity.Bytes} bytes, SHA-256 {identity.Sha256}");
        }
        if (_unityInputOptions is { } unity)
        {
            NativeInputIdentity identity = program.BindUnityImage(unity.Path, unity.Sha256);
            Console.WriteLine($"unity input: {identity.Path}, {identity.Bytes} bytes, SHA-256 {identity.Sha256}");
        }
        return program;
    }
}
