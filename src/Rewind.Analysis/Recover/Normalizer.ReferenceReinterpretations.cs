using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // Keep the actual closed MethodRef, before the metadata initializer disappears. This is only a
    // nomination: a consumer must independently prove the inlined delegate protocol on the same SSA
    // object. An enum tag, an unreferenced model method or a similar native signature is not evidence.
    private void RememberReferenceReinterpretations()
    {
        TypeDef? utility = program.Model.FindType("Unity.Collections.LowLevel.Unsafe.UnsafeUtility");
        TypeDef? engineObject = program.Model.FindType("UnityEngine.Object");
        TypeDef? root = program.Model.FindType("System.Object");
        if (utility == null || engineObject == null || root == null ||
            !ReferenceEquals(utility.Assembly, engineObject.Assembly) ||
            utility.GenericParameters.Length != 0 || utility.Methods.Any(m => m.Name == ".cctor")) return;
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Nodes)
        {
            if (node.Dead || !IsMetadataInitializer(node) || IntArg(node, 0) is not { } argument ||
                !MetadataSlotAddress(argument, out ulong slot) ||
                program.Model.ResolveUsageSlot(slot) is not { MethodInst: { } inst, Method: { } method } ||
                !ReferenceEquals(inst.Method, method) || !ReferenceEquals(method.DeclaringType, utility) ||
                method.Name != "As" || !method.IsStatic || method.IsAbstract ||
                (method.Flags & MethodDef.PInvokeImpl) != 0 || method.GenericParameters.Length != 2 ||
                inst.ClassArguments.Length != 0 || inst.MethodArguments.Length != 2 ||
                method.Parameters is not [var parameter] ||
                parameter.Type is not ByRefSig { ElementType: GenericParamSig input } ||
                method.ReturnType is not ByRefSig { ElementType: GenericParamSig output } ||
                !ReferenceEquals(input.Parameter, method.GenericParameters[0]) ||
                !ReferenceEquals(output.Parameter, method.GenericParameters[1]) ||
                inst.MethodArguments[0].Key != root.Sig.Key ||
                inst.MethodArguments[1] is not { ContainsGenericParameter: false, Definition.IsDelegate: true } target ||
                target.IsValueType) continue;
            _result.ReferenceReinterpretations.Add(inst);
        }
    }
}
