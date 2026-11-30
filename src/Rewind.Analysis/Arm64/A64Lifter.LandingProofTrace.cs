using System.Runtime.CompilerServices;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // Optional observation only. No environment override, additional lift, or
    // changed acceptance rule. The driver may filter by original function RVA.
    public static Action<ulong, string>? LandingProofTrace;
    private readonly HashSet<string> _landingProofRejections = [];

    private bool LandingProofReject(string detail = "guard", [CallerFilePath] string file = "",
        [CallerLineNumber] int line = 0)
    {
        if (LandingProofTrace is { } trace && _landingProofRejections.Count < 16)
        {
            string message = $"{Path.GetFileName(file)}:{line} {detail}";
            if (_landingProofRejections.Add(message)) trace(_fn.Address, message);
        }
        return false;
    }

    private T? LandingProofMissing<T>(string detail = "guard", [CallerFilePath] string file = "",
        [CallerLineNumber] int line = 0) where T : class
    {
        LandingProofReject(detail, file, line);
        return null;
    }
}
