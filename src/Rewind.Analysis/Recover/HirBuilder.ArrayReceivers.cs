using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private TypeDef? _managedArrayBase;
    private bool _lookedForManagedArrayBase;

    private TypeDef? ManagedArrayBase()
    {
        if (_lookedForManagedArrayBase) return _managedArrayBase;
        _lookedForManagedArrayBase = true;
        TypeDef? array = _m.FindType("System.Array");
        if (array is not { IsValueType: false, IsInterface: false, GenericParameters.Length: 0 } ||
            _object.Definition?.Assembly is not { } corlib || !ReferenceEquals(array.Assembly, corlib)) return null;
        return _managedArrayBase = array;
    }
}
