using System.Security.Cryptography;
using Rewind.Binary;

namespace Rewind.Analysis;

/// <summary>The immutable identity of an explicitly supplied original native dependency.</summary>
public sealed record NativeInputIdentity(string Path, long Bytes, string Sha256);

public sealed partial class ProgramAnalysis
{
    internal sealed record NativeDependency(NativeInputIdentity Identity, ElfImage Image);
    private readonly object _nativeInputLock = new();
    private NativeDependency? _burstInput, _unityInput;
    private bool _nativeInputsSealed;

    /// <summary>
    /// Bind an original Burst AOT image before creating pipelines or forks. This reads and verifies
    /// bytes without loading a library or executing code. Missing dependencies never enable a proof.
    /// </summary>
    public NativeInputIdentity BindBurstImage(string path, string expectedSha256) =>
        BindNativeImage(path, expectedSha256, ref _burstInput, "Burst AOT");

    /// <summary>
    /// Bind the original Unity runtime used to resolve the Burst request and registration protocol.
    /// This input is explicit and independently hashed; it is never inferred from a neighbouring file.
    /// </summary>
    public NativeInputIdentity BindUnityImage(string path, string expectedSha256) =>
        BindNativeImage(path, expectedSha256, ref _unityInput, "Unity runtime");

    private NativeInputIdentity BindNativeImage(string path, string expectedSha256,
        ref NativeDependency? dependency, string kind)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(path);
        ArgumentException.ThrowIfNullOrWhiteSpace(expectedSha256);
        string fullPath = System.IO.Path.GetFullPath(path);
        if (expectedSha256.Length != 64 || !expectedSha256.All(char.IsAsciiHexDigit))
            throw new ArgumentException("A complete SHA-256 is required.", nameof(expectedSha256));
        string expected = expectedSha256.ToLowerInvariant();
        lock (_nativeInputLock)
        {
            if (dependency != null)
            {
                if (dependency.Identity.Path == fullPath && dependency.Identity.Sha256 == expected)
                    return dependency.Identity;
                throw new InvalidOperationException($"This program already has a different frozen {kind} input.");
            }
            if (_nativeInputsSealed)
                throw new InvalidOperationException("Bind all native inputs before creating forks or requesting native proofs.");
            if (Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 })
                throw new NotSupportedException("The native dependency proof currently supports ARM64 ELF programs.");
            var file = new FileInfo(fullPath);
            if (file.Length is < 64 or > 128 * 1024 * 1024)
                throw new InvalidDataException("The auxiliary native image has an unsupported size.");
            byte[] bytes = File.ReadAllBytes(fullPath);
            if (bytes.Length is < 64 or > 128 * 1024 * 1024)
                throw new InvalidDataException("The actual auxiliary native image has an unsupported size.");
            string actual = Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
            if (actual != expected) throw new InvalidDataException($"{kind} input SHA-256 mismatch: {fullPath}; expected {expected}, actual {actual}.");
            var image = new ElfImage(bytes, fullPath);
            if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8)
                throw new InvalidDataException($"{kind} input ABI mismatch: {fullPath}; expected ARM64/8, actual {image.Arch}/{image.PointerSize}.");
            var identity = new NativeInputIdentity(fullPath, bytes.LongLength, actual);
            dependency = new(identity, image);
            return identity;
        }
    }

    internal NativeDependency? FrozenBurstInput()
    {
        lock (_nativeInputLock)
        {
            _nativeInputsSealed = true;
            return _burstInput;
        }
    }

    internal NativeDependency? FrozenUnityInput()
    {
        lock (_nativeInputLock)
        {
            _nativeInputsSealed = true;
            return _unityInput;
        }
    }
}
