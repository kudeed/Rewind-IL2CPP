using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The exact leaf read emitted by MaterializeParts for one original native load.
/// This is provenance for a value already captured, never permission to read its source again.
/// </summary>
internal sealed class LoadedPartSnapshot
{
    internal Node Load { get; }
    internal HBlock Block { get; }
    internal int StatementIndex { get; }
    internal HAssign Assignment { get; }
    internal HLocal Snapshot { get; }
    internal HExpr Read { get; }
    internal int Offset { get; }
    internal int Size { get; }
    internal object Scope { get; }
    internal SParts SourceParts { get; }
    internal SParts CapturedParts { get; }
    internal int PartIndex { get; }
    internal HExpr OriginalRead { get; }
    internal Node LoadAddress { get; }
    internal VT LoadType { get; }
    internal Block NativeBlock { get; }
    internal ulong NativePC { get; }
    internal int NativePosition { get; }
    internal HLocal SourceRoot => _readPath.Root;
    internal HVar SnapshotVariable { get; }
    internal TypeSig SnapshotType { get; }

    private readonly IReadOnlyDictionary<Node, Sem> _semantics;
    private readonly List<Part> _sourceList, _capturedList;
    private readonly Part[] _sourceParts, _capturedParts;
    private readonly Node[] _loadInputs;
    private readonly long _loadImmediate;
    private readonly int _nativeScope, _hirScope;
    private readonly FrozenFieldPath _originalPath, _readPath;
    private readonly IReadOnlyList<FrozenAddressNode> _addressNodes;

    private LoadedPartSnapshot(object scope, IReadOnlyDictionary<Node, Sem> semantics,
        Node load, SParts source, SParts captured, int partIndex, HBlock block,
        int statementIndex, HAssign assignment, HLocal snapshot,
        FrozenFieldPath originalPath, FrozenFieldPath readPath,
        IReadOnlyList<FrozenAddressNode> addressNodes)
    {
        Scope = scope; _semantics = semantics; Load = load;
        SourceParts = source; CapturedParts = captured; PartIndex = partIndex;
        _sourceList = source.Parts; _capturedList = captured.Parts;
        _sourceParts = source.Parts.ToArray(); _capturedParts = captured.Parts.ToArray();
        Part part = _sourceParts[partIndex];
        Offset = part.Offset; Size = part.Size; OriginalRead = part.Value;
        Block = block; StatementIndex = statementIndex; Assignment = assignment;
        Snapshot = snapshot; SnapshotVariable = snapshot.Variable; SnapshotType = snapshot.Variable.Type;
        Read = assignment.Value; _originalPath = originalPath; _readPath = readPath;
        _loadInputs = load.In; LoadAddress = load.In[0]; LoadType = load.Type;
        NativeBlock = load.Block!; NativePC = load.Addr; NativePosition = NativeBlock.Nodes.IndexOf(load);
        _loadImmediate = load.Imm; _nativeScope = NativeBlock.Scope; _hirScope = block.Scope;
        _addressNodes = addressNodes;
    }

    // Called only with the source/captured SParts and the assignment that was actually retained.
    // The semantic dictionary may receive captured only after MaterializeParts returns.
    internal static LoadedPartSnapshot? Capture(object scope, IReadOnlyDictionary<Node, Sem> semantics,
        Node load, SParts source, SParts captured, int partIndex, HBlock block,
        int statementIndex, HAssign assignment, HLocal snapshot)
    {
        if (scope == null || semantics == null ||
            load is not { Op: Op.Load, Dead: false, Aux: null, Type: VT.I64, In.Length: 1, Block: { } native, Addr: > 0 } ||
            native.Nodes.IndexOf(load) < 0 || native.Nodes.Count(n => ReferenceEquals(n, load)) != 1 ||
            source.Size != 8 || captured.Size != 8 || ReferenceEquals(source, captured) ||
            ReferenceEquals(source.Parts, captured.Parts) || source.Parts.Count is < 1 or > 8 ||
            captured.Parts.Count != source.Parts.Count || partIndex < 0 || partIndex >= source.Parts.Count ||
            statementIndex < 0 || statementIndex >= block.Statements.Count ||
            !ReferenceEquals(block.Statements[statementIndex], assignment) ||
            !ReferenceEquals(assignment.Target, snapshot) || assignment.Address != load.Addr ||
            snapshot.Type == null || !ReferenceEquals(snapshot.Type, snapshot.Variable.Type) ||
            snapshot.Variable.AddressTaken) return null;

        for (int i = 0; i < source.Parts.Count; i++)
        {
            Part original = source.Parts[i], saved = captured.Parts[i];
            if (original.Offset < 0 || original.Size <= 0 || original.Offset > 8 - original.Size ||
                saved.Offset != original.Offset || saved.Size != original.Size || saved.Value is not HLocal) return null;
            for (int j = 0; j < i; j++)
                if (original.Offset < source.Parts[j].Offset + source.Parts[j].Size &&
                    source.Parts[j].Offset < original.Offset + original.Size) return null;
        }
        Part part = source.Parts[partIndex], result = captured.Parts[partIndex];
        if (!ReferenceEquals(result.Value, snapshot) ||
            !ReferenceEquals(assignment.Value.Type, snapshot.Type) ||
            !ReferenceEquals(part.Value.Type, snapshot.Type)) return null;
        FrozenFieldPath? originalPath = FrozenFieldPath.Capture(part.Value);
        FrozenFieldPath? readPath = FrozenFieldPath.Capture(assignment.Value);
        IReadOnlyList<FrozenAddressNode>? address = FreezeAddress(load.In[0]);
        if (originalPath == null || readPath == null || address == null ||
            !originalPath.SamePlace(readPath) || ReferenceEquals(readPath.Root.Variable, snapshot.Variable)) return null;
        return new LoadedPartSnapshot(scope, semantics, load, source, captured, partIndex, block,
            statementIndex, assignment, snapshot, originalPath, readPath, address);
    }

    /// <summary>Rejects another builder, load, semantic copy, rewritten address, moved assignment or mutated path.</summary>
    internal bool IsExact(Node load, HBlock block, object scope)
    {
        if (!ReferenceEquals(scope, Scope) || !ReferenceEquals(load, Load) || !ReferenceEquals(block, Block) ||
            Load.Op != Op.Load || Load.Dead || Load.Aux != null || Load.Type != LoadType ||
            Load.Imm != _loadImmediate || Load.Addr != NativePC || !ReferenceEquals(Load.Block, NativeBlock) ||
            !ReferenceEquals(Load.In, _loadInputs) || Load.In.Length != 1 || !ReferenceEquals(Load.In[0], LoadAddress) ||
            NativeBlock.Scope != _nativeScope || Block.Scope != _hirScope ||
            NativePosition < 0 || NativePosition >= NativeBlock.Nodes.Count ||
            !ReferenceEquals(NativeBlock.Nodes[NativePosition], Load) ||
            NativeBlock.Nodes.Count(n => ReferenceEquals(n, Load)) != 1 ||
            !_semantics.TryGetValue(Load, out Sem? semantic) || !ReferenceEquals(semantic, CapturedParts) ||
            SourceParts.Size != 8 || CapturedParts.Size != 8 ||
            !ReferenceEquals(SourceParts.Parts, _sourceList) || !ReferenceEquals(CapturedParts.Parts, _capturedList) ||
            !SameParts(_sourceList, _sourceParts) || !SameParts(_capturedList, _capturedParts) ||
            StatementIndex < 0 || StatementIndex >= Block.Statements.Count ||
            !ReferenceEquals(Block.Statements[StatementIndex], Assignment) ||
            Block.Statements.Count(s => ReferenceEquals(s, Assignment)) != 1 ||
            Assignment.Address != NativePC || !ReferenceEquals(Assignment.Target, Snapshot) ||
            !ReferenceEquals(Assignment.Value, Read) || !ReferenceEquals(Snapshot.Variable, SnapshotVariable) ||
            SnapshotVariable.AddressTaken || !ReferenceEquals(SnapshotVariable.Type, SnapshotType) ||
            !ReferenceEquals(Snapshot.Type, SnapshotType) || !ReferenceEquals(Read.Type, SnapshotType) ||
            !ReferenceEquals(OriginalRead.Type, SnapshotType) ||
            !_originalPath.IsExact() || !_readPath.IsExact() || !_originalPath.SamePlace(_readPath)) return false;
        foreach (FrozenAddressNode node in _addressNodes)
            if (!node.IsExact()) return false;
        return true;
    }

    private static bool SameParts(IReadOnlyList<Part> current, IReadOnlyList<Part> expected)
    {
        if (current.Count != expected.Count) return false;
        for (int i = 0; i < current.Count; i++)
            if (current[i].Offset != expected[i].Offset || current[i].Size != expected[i].Size ||
                !ReferenceEquals(current[i].Value, expected[i].Value)) return false;
        return true;
    }

    private sealed record FrozenField(HField Expression, HExpr Owner, FieldDef Field,
        TypeSig? DeclaringType, TypeSig Type, TypeSig OwnerType,
        TypeDef DefinitionOwner, TypeSig DefinitionType, int DefinitionOffset)
    {
        internal bool IsExact() =>
            ReferenceEquals(Expression.Object, Owner) && ReferenceEquals(Expression.Field, Field) &&
            ReferenceEquals(Expression.DeclaringType, DeclaringType) && ReferenceEquals(Expression.Type, Type) &&
            ReferenceEquals(Owner.Type, OwnerType) && ReferenceEquals(Field.DeclaringType, DefinitionOwner) &&
            ReferenceEquals(Field.Type, DefinitionType) && Field.Offset == DefinitionOffset;
    }

    private sealed class FrozenFieldPath(HLocal root, IReadOnlyList<FrozenField> fields)
    {
        internal HLocal Root { get; } = root;
        private readonly HVar _variable = root.Variable;
        private readonly TypeSig _type = root.Variable.Type;
        private readonly IReadOnlyList<FrozenField> _fields = fields;

        internal static FrozenFieldPath? Capture(HExpr value)
        {
            var fields = new List<FrozenField>();
            HExpr current = value;
            for (int depth = 0; depth < 12 && current is HField { Object: { } owner } field; depth++)
            {
                if (field.Type == null || owner.Type == null || field.Field == null ||
                    owner.Type.Definition is not { IsValueType: true, IsEnum: false } definition ||
                    owner.Type is PrimitiveSig || !ReferenceEquals(field.Field.DeclaringType, definition) ||
                    field.DeclaringType != null && field.DeclaringType.Key != owner.Type.Key) return null;
                fields.Add(new FrozenField(field, owner, field.Field, field.DeclaringType,
                    field.Type, owner.Type, field.Field.DeclaringType, field.Field.Type, field.Field.Offset));
                current = owner;
            }
            if (fields.Count == 0 || current is not HLocal root || root.Type == null ||
                !ReferenceEquals(root.Type, root.Variable.Type) ||
                root.Type is PrimitiveSig || root.Type.Definition is not { IsValueType: true, IsEnum: false }) return null;
            return new FrozenFieldPath(root, fields.AsReadOnly());
        }

        internal bool IsExact()
        {
            if (!ReferenceEquals(Root.Variable, _variable) || !ReferenceEquals(Root.Type, _type) ||
                !ReferenceEquals(_variable.Type, _type)) return false;
            foreach (FrozenField field in _fields)
                if (!field.IsExact()) return false;
            return true;
        }

        internal bool SamePlace(FrozenFieldPath other)
        {
            if (!ReferenceEquals(Root, other.Root) || !ReferenceEquals(_variable, other._variable) ||
                !ReferenceEquals(_type, other._type) || _fields.Count != other._fields.Count) return false;
            for (int i = 0; i < _fields.Count; i++)
            {
                FrozenField a = _fields[i], b = other._fields[i];
                if (!ReferenceEquals(a.Field, b.Field) || !ReferenceEquals(a.DeclaringType, b.DeclaringType) ||
                    !ReferenceEquals(a.Type, b.Type) || !ReferenceEquals(a.OwnerType, b.OwnerType) ||
                    !ReferenceEquals(a.DefinitionOwner, b.DefinitionOwner) ||
                    !ReferenceEquals(a.DefinitionType, b.DefinitionType) || a.DefinitionOffset != b.DefinitionOffset) return false;
            }
            return true;
        }
    }

    private sealed class FrozenAddressNode(Node node)
    {
        private readonly Op _op = node.Op;
        private readonly VT _type = node.Type;
        private readonly long _immediate = node.Imm;
        private readonly ulong _address = node.Addr;
        private readonly Block? _block = node.Block;
        private readonly object? _aux = node.Aux;
        private readonly bool _dead = node.Dead;
        private readonly Node[] _inputArray = node.In;
        private readonly Node[] _inputs = node.In.ToArray();

        internal bool IsExact()
        {
            if (node.Op != _op || node.Type != _type || node.Imm != _immediate || node.Addr != _address ||
                !ReferenceEquals(node.Block, _block) || !ReferenceEquals(node.Aux, _aux) || node.Dead != _dead ||
                !ReferenceEquals(node.In, _inputArray) || node.In.Length != _inputs.Length) return false;
            for (int i = 0; i < _inputs.Length; i++)
                if (!ReferenceEquals(node.In[i], _inputs[i])) return false;
            return true;
        }
    }

    private static IReadOnlyList<FrozenAddressNode>? FreezeAddress(Node address)
    {
        var states = new List<FrozenAddressNode>();
        var active = new HashSet<Node>();
        var visited = new HashSet<Node>();
        bool Visit(Node node, int depth)
        {
            if (depth > 12 || active.Contains(node)) return false;
            if (visited.Contains(node)) return true;
            if (visited.Count >= 32 || node.Type != VT.I64 || node.Aux != null) return false;
            if (node.Op is Op.Param or Op.Const)
            {
                if (node.In.Length != 0) return false;
            }
            else if (node.Op is Op.Add or Op.Sub)
            {
                if (node.In.Length != 2 || node.Op == Op.Sub && node.In[1].Op != Op.Const ||
                    node.Op == Op.Add && node.In[0].Op != Op.Const && node.In[1].Op != Op.Const) return false;
            }
            else return false;
            active.Add(node);
            foreach (Node input in node.In)
                if (!Visit(input, depth + 1)) return false;
            active.Remove(node);
            visited.Add(node);
            states.Add(new FrozenAddressNode(node));
            return true;
        }
        return Visit(address, 0) ? states.AsReadOnly() : null;
    }
}
