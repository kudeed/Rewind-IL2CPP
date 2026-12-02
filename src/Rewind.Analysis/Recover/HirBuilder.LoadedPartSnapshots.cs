using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly object _loadedPartSnapshotScope = new();
    private readonly Dictionary<HVar, LoadedPartSnapshot> _loadedPartSnapshots =
        new(ReferenceEqualityComparer.Instance);

    private void RecordLoadedPartSnapshots(Node load, SParts source, SParts captured,
        IReadOnlyList<(HAssign Assignment, HLocal Snapshot, int StatementIndex)> emissions)
    {
        // Provenance is created only at the original scheduled load, never by a later
        // read, a peek, an alias, an otherwise similar local or a copied semantic value.
        if (!_building || _peeking != 0 || !_materialize.Contains(load) || _pieceMembers.Contains(load) ||
            !ReferenceEquals(_node, load) || !ReferenceEquals(load.Block, _block) ||
            !_hblock.TryGetValue(_block, out HBlock? at) || !ReferenceEquals(at, _cur) ||
            !_position.TryGetValue(load, out int nativePosition) ||
            nativePosition < 0 || nativePosition >= _block.Nodes.Count ||
            !ReferenceEquals(_block.Nodes[nativePosition], load) ||
            emissions.Count != source.Parts.Count || captured.Parts.Count != source.Parts.Count ||
            load.In.Length != 1 || StackOffsetOf(load.In[0], 0) is not int wordAt) return;

        for (int i = 0; i < emissions.Count; i++)
        {
            var emission = emissions[i];
            LoadedPartSnapshot? snapshot = LoadedPartSnapshot.Capture(_loadedPartSnapshotScope,
                _sem, load, source, captured, i, _cur, emission.StatementIndex,
                emission.Assignment, emission.Snapshot);
            if (snapshot == null) continue;
            HLocal root = snapshot.SourceRoot;
            var owners = _frameVars.Where(p => ReferenceEquals(p.Value, root.Variable)).ToArray();
            if (owners.Length != 1 || owners[0].Key.Offset >= 0 ||
                !_frameTypes.TryGetValue(owners[0].Key.Offset, out var type) ||
                !ReferenceEquals(type, root.Type) || !ReferenceEquals(type, root.Variable.Type) ||
                owners[0].Key.TypeKey != type.Key || !IsStructType(type) || Open(type)) continue;
            var layout = _p.Layouts.Of(type);
            if (!layout.Known || wordAt < owners[0].Key.Offset ||
                (long)wordAt + source.Size > (long)owners[0].Key.Offset + layout.Size) continue;
            _loadedPartSnapshots.TryAdd(snapshot.SnapshotVariable, snapshot);
        }
    }

    private LoadedPartSnapshot? FindLoadedPartSnapshot(Node load, HExpr value)
    {
        if (value is not HLocal local || !_loadedPartSnapshots.TryGetValue(local.Variable, out LoadedPartSnapshot? snapshot) ||
            !ReferenceEquals(local.Type, snapshot.SnapshotType) ||
            !snapshot.IsExact(load, _cur, _loadedPartSnapshotScope)) return null;
        return snapshot;
    }
}
