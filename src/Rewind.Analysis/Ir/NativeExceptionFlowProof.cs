using System.Collections.Frozen;
using System.Security.Cryptography;
using Rewind.Binary;

namespace Rewind.Analysis.Ir;

/// <summary>
/// Evidence that particular native calls cannot be entered by native normal flow plus the lifter's modeled
/// managed exception edges. This is not a no-throw claim about those calls and makes no claim about foreign
/// C++ exception paths, including runtime catch/destructor scaffolding. The exact function, native bytes,
/// LSDA and import bindings
/// are checked before a later diagnostic pass may use it. Semantics-preserving IR transforms on the same
/// Function keep this native fact; copying the proof to another Function, including an inline clone, does not.
/// </summary>
public sealed class NativeExceptionFlowProof
{
    private readonly Function _owner;
    private readonly ElfImage _image;
    private readonly ulong _start, _end, _lsda;
    private readonly byte[] _nativeHash;
    private readonly CallSite[] _sites;
    private readonly FrozenDictionary<ulong, string> _unwindImports;

    public IReadOnlySet<ulong> UnreachableCalls { get; }
    public string NativeSha256 => Convert.ToHexStringLower(_nativeHash);

    private NativeExceptionFlowProof(Function owner, ElfImage image, ItaniumExceptionTable table,
        HashSet<ulong> calls, byte[] nativeHash, Dictionary<ulong, string> unwindImports)
    {
        _owner = owner;
        _image = image;
        _start = owner.Address;
        _end = owner.End;
        _lsda = table.Lsda;
        _nativeHash = nativeHash;
        _sites = table.CallSites.ToArray();
        _unwindImports = unwindImports.ToFrozenDictionary();
        UnreachableCalls = calls.ToFrozenSet();
    }

    internal static NativeExceptionFlowProof? Create(Function owner, ElfImage image, ItaniumExceptionTable table,
        HashSet<ulong> calls, IEnumerable<ulong> unwindTargets)
    {
        if (calls.Count == 0 || owner.End <= owner.Address || owner.End - owner.Address > 1_048_576 ||
            !image.TrySpan(owner.Address, (int)(owner.End - owner.Address), out ReadOnlySpan<byte> bytes)) return null;
        var imports = new Dictionary<ulong, string>();
        foreach (ulong target in unwindTargets.Where(t => t != 0).Distinct())
        {
            if (!image.ImportStubs.TryGetValue(target, out string? name)) return null;
            imports.Add(target, name);
        }
        return new NativeExceptionFlowProof(owner, image, table, calls, SHA256.HashData(bytes), imports);
    }

    public bool IsCurrentFor(Function owner, NativeImage image, ItaniumExceptionTable table)
    {
        if (!ReferenceEquals(owner, _owner) || !ReferenceEquals(image, _image) || owner.Address != _start ||
            owner.End != _end || table.Lsda != _lsda || !table.CallSites.SequenceEqual(_sites) ||
            !image.TrySpan(_start, (int)(_end - _start), out ReadOnlySpan<byte> bytes)) return false;
        foreach (var (target, name) in _unwindImports)
            if (!_image.ImportStubs.TryGetValue(target, out string? current) || current != name) return false;
        return SHA256.HashData(bytes).AsSpan().SequenceEqual(_nativeHash);
    }
}
