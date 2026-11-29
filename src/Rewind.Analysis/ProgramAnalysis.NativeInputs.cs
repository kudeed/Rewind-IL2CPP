using System.Security.Cryptography;
using Rewind.Binary;

namespace Rewind.Analysis;

/// <summary>The immutable identity of an explicitly supplied original native dependency.</summary>
public sealed record NativeInputIdentity(string Path, long Bytes, string Sha256);

public sealed partial class ProgramAnalysis
{
    internal sealed record BurstInput(NativeInputIdentity Identity, ElfImage Image);
    private readonly object _burstInputLock = new();
    private BurstInput? _burstInput;
    private bool _burstInputSealed;

    /// <summary>
    /// Bind an original Burst AOT image before creating pipelines or forks. This only reads bytes;
    /// it never loads a library or executes its code. A missing image never enables a memory proof.
    /// Rebinding the identical path/hash is idempotent; any different binding is rejected.
    /// </summary>
    public NativeInputIdentity BindBurstImage(string path, string expectedSha256)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        ArgumentException.ThrowIfNullOrWhiteSpace(expectedSha256);
        string fullPath = System.IO.Path.GetFullPath(path);
        if (expectedSha256.Length != 64 || !expectedSha256.All(char.IsAsciiHexDigit))
            throw new ArgumentException("A complete SHA-256 is required.", nameof(expectedSha256));
        string expected = expectedSha256.ToLowerInvariant();
        lock (_burstInputLock)
        {
            if (_burstInput != null)
            {
                if (_burstInput.Identity.Path == fullPath && _burstInput.Identity.Sha256 == expected)
                    return _burstInput.Identity;
                throw new InvalidOperationException("This program already has a different frozen Burst input.");
            }
            if (_burstInputSealed)
                throw new InvalidOperationException("Bind native inputs before creating forks or requesting native proofs.");
            if (Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 })
                throw new NotSupportedException("The Burst dependency proof currently supports ARM64 ELF programs.");
            var file = new FileInfo(fullPath);
            if (file.Length is < 64 or > 128 * 1024 * 1024)
                throw new InvalidDataException("The auxiliary native image has an unsupported size.");
            byte[] bytes = File.ReadAllBytes(fullPath);
            if (bytes.LongLength is < 64 or > 128 * 1024 * 1024)
                throw new InvalidDataException("The auxiliary native image has an unsupported size.");
            string actual = Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
            if (actual != expected) throw new InvalidDataException("The auxiliary native input SHA-256 does not match.");
            var image = new ElfImage(bytes, fullPath);
            if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8)
                throw new InvalidDataException("The auxiliary native input has a different ABI.");
            var identity = new NativeInputIdentity(fullPath, bytes.LongLength, actual);
            _burstInput = new(identity, image);
            return identity;
        }
    }

    internal BurstInput? FrozenBurstInput()
    {
        lock (_burstInputLock)
        {
            _burstInputSealed = true;
            return _burstInput;
        }
    }
}
