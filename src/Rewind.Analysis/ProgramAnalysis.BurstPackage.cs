using System.Collections.Frozen;
using System.IO.Compression;
using System.Security.Cryptography;

namespace Rewind.Analysis;

public sealed partial class ProgramAnalysis
{
    internal sealed record BurstPackageDependency(NativeInputIdentity Identity, FrozenSet<string> Arm64Libraries);
    private BurstPackageDependency? _burstPackage;

    /// <summary>
    /// Bind the complete original ARM64 native APK before requesting any native proof. Its complete
    /// ZIP directory establishes the available library set; the Burst and Unity entries must match
    /// the separately bound immutable images. This reads bytes only and does not extract or load code.
    /// </summary>
    public NativeInputIdentity BindBurstPackage(string path, string expectedSha256)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        ArgumentException.ThrowIfNullOrWhiteSpace(expectedSha256);
        if (expectedSha256.Length != 64 || !expectedSha256.All(char.IsAsciiHexDigit))
            throw new ArgumentException("A complete SHA-256 is required.", nameof(expectedSha256));
        string fullPath = System.IO.Path.GetFullPath(path), expected = expectedSha256.ToLowerInvariant();
        lock (_nativeInputLock)
        {
            if (_burstPackage != null)
            {
                if (_burstPackage.Identity.Path == fullPath && _burstPackage.Identity.Sha256 == expected)
                    return _burstPackage.Identity;
                throw new InvalidOperationException("This program already has a different frozen native package.");
            }
            if (_nativeInputsSealed)
                throw new InvalidOperationException("Bind all native inputs before creating forks or requesting native proofs.");
            if (_burstInput == null || _unityInput == null)
                throw new InvalidOperationException("Bind both Burst and Unity images before the native package.");
            var file = new FileInfo(fullPath);
            if (file.Length is < 64 or > 256 * 1024 * 1024)
                throw new InvalidDataException("The native APK has an unsupported size.");
            byte[] bytes = File.ReadAllBytes(fullPath);
            if (bytes.Length is < 64 or > 256 * 1024 * 1024)
                throw new InvalidDataException("The actual native APK has an unsupported size.");
            string actual = Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
            if (actual != expected) throw new InvalidDataException($"Native APK SHA-256 mismatch: {fullPath}; expected {expected}, actual {actual}.");
            using var memory = new MemoryStream(bytes, writable: false);
            using var archive = new ZipArchive(memory, ZipArchiveMode.Read);
            if (archive.Entries.Count > 100_000)
                throw new InvalidDataException("The native APK has an unsupported directory.");
            const string prefix = "lib/arm64-v8a/";
            ZipArchiveEntry[] entries = archive.Entries.Where(entry =>
                entry.FullName.StartsWith(prefix, StringComparison.Ordinal) &&
                entry.FullName.EndsWith(".so", StringComparison.Ordinal)).ToArray();
            if (entries.Length == 0 || entries.Any(entry => entry.FullName[prefix.Length..].Any(c => c is '/' or '\\') ||
                entry.Name is "." or ".." || entry.FullName.Contains('\0')) ||
                entries.Select(entry => entry.FullName).Distinct(StringComparer.Ordinal).Count() != entries.Length)
                throw new InvalidDataException("The native APK has ambiguous ARM64 library names.");
            void MatchImage(string name, NativeDependency dependency)
            {
                ZipArchiveEntry[] matches = entries.Where(entry => entry.FullName == prefix + name).ToArray();
                if (matches.Length != 1 || matches[0].Length != dependency.Identity.Bytes)
                    throw new InvalidDataException("The native APK entry does not match the bound image: " + name);
                using Stream stream = matches[0].Open();
                byte[] original = new byte[checked((int)dependency.Identity.Bytes)];
                stream.ReadExactly(original);
                if (stream.ReadByte() != -1 ||
                    Convert.ToHexString(SHA256.HashData(original)).ToLowerInvariant() != dependency.Identity.Sha256)
                    throw new InvalidDataException("The native APK entry SHA-256 does not match: " + name);
            }
            MatchImage("lib_burst_generated.so", _burstInput);
            MatchImage("libunity.so", _unityInput);
            var identity = new NativeInputIdentity(fullPath, bytes.LongLength, actual);
            _burstPackage = new(identity, entries.Select(entry => entry.FullName).ToFrozenSet(StringComparer.Ordinal));
            return identity;
        }
    }

    internal BurstPackageDependency? FrozenBurstPackage()
    {
        lock (_nativeInputLock)
        {
            _nativeInputsSealed = true;
            return _burstPackage;
        }
    }
}
