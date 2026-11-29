using Rewind.Analysis;

namespace Rewind.Lab;

internal static partial class Program
{
    private static (string Path, string Sha256)? _burstInputOptions;

    // Lab commands retain their positional syntax. These two global options are explicit,
    // paired inputs and are removed before dispatch, never guessed from a neighbouring file.
    private static string[] ReadNativeInputOptions(string[] args)
    {
        string? path = null, sha256 = null;
        var positional = new List<string>();
        for (int i = 0; i < args.Length; i++)
        {
            string option = args[i];
            if (option is not ("--burst-image" or "--burst-sha256"))
            {
                positional.Add(option);
                continue;
            }
            if (++i >= args.Length || string.IsNullOrWhiteSpace(args[i]) || args[i].StartsWith("--", StringComparison.Ordinal))
                throw new ArgumentException(option + " requires a value.");
            if (option == "--burst-image")
            {
                if (path != null) throw new ArgumentException("--burst-image may be specified only once.");
                path = args[i];
            }
            else
            {
                if (sha256 != null) throw new ArgumentException("--burst-sha256 may be specified only once.");
                sha256 = args[i];
            }
        }
        if ((path == null) != (sha256 == null))
            throw new ArgumentException("--burst-image and --burst-sha256 must be supplied together.");
        if (sha256 != null && (sha256.Length != 64 || !sha256.All(char.IsAsciiHexDigit)))
            throw new ArgumentException("--burst-sha256 requires a complete SHA-256.");
        if (path != null && (positional.Count == 0 || positional[0] is not
            ("norm" or "ir" or "generic-try" or "pinvoke" or "marker-patterns" or "copy-check" or
             "inline-why" or "frame-dump" or "pdb-labels" or "hir" or "type-stats" or "hir-stats" or
             "inline-check" or "gap-cover" or "nearest" or "code")))
            throw new ArgumentException("Burst inputs apply only to lab commands that create a program analysis.");
        _burstInputOptions = path == null ? null : (path, sha256!);
        return positional.ToArray();
    }

    internal static ProgramAnalysis BindNativeInputs(ProgramAnalysis program)
    {
        if (_burstInputOptions is { } input)
        {
            NativeInputIdentity identity = program.BindBurstImage(input.Path, input.Sha256);
            Console.WriteLine($"burst input: {identity.Path}, {identity.Bytes} bytes, SHA-256 {identity.Sha256}");
        }
        return program;
    }
}
