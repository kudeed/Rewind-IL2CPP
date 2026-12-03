using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static class ConstructorSharedTemplate
{
    internal static MethodInst? Select(IEnumerable<MethodInst> instances, TypeSig[] arguments)
    {
        if (!arguments.Any(a => a is GenericParamSig)) return null;
        bool Match(TypeSig requested, TypeSig original)
        {
            if (requested.Key == original.Key) return true;
            return requested is GenericParamSig p && HirBuilder.OwnParameters?.Contains(p.Parameter) == true &&
                HirBuilder.RuntimeSizedParameters?.Contains(p.Parameter) != true &&
                original is PrimitiveSig { Element: Il2CppTypeEnum.Object };
        }
        var candidates = instances.Where(i => i.Address != 0 && i.MethodArguments.Length == 0 &&
            i.ClassArguments.Length == arguments.Length &&
            arguments.Select((a, n) => Match(a, i.ClassArguments[n])).All(x => x)).ToArray();
        // One exact original native body only. Distinct implementations or ABI
        // modes are not interchangeable merely because the declaring type matches.
        return candidates.Length != 0 && candidates.Select(i => i.Address).Distinct().Count() == 1 ? candidates[0] : null;
    }
}
