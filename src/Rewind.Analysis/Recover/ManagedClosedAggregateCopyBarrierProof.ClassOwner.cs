using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedClosedAggregateCopyBarrierProof
{
    // The value-owner path remains unchanged. A reference-class destination must
    // come from the original instance method's x0 and has absolute object-field
    // offsets, not the value owner's unboxed offsets.
    internal sealed record ClassOwnerWitness(HArg Owner, HField Target, Node Receiver,
        Function Function, TypeSig Type, FieldDef Field, Func<bool> Current);

    internal static ClassOwnerWitness? CaptureClassOwner(Il2CppModel model,
        LayoutCalculator layouts, Function function, MethodDef caller, MethodAbi abi,
        HArg owner, HField target, Node receiver)
    {
        if (model.Image.Arch != CpuArch.Arm64 || model.Image.Os != TargetOs.Android ||
            model.Image.PointerSize != 8 || !ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            owner is not { Index: -1, Type: TypeDefSig type } ||
            type.Definition is not { IsValueType: false, IsInterface: false, IsEnum: false,
                GenericParameters.Length: 0 } definition ||
            caller.IsStatic || caller.GenericParameters.Length != 0 ||
            !ReferenceEquals(caller.DeclaringType, definition) || !ReferenceEquals(caller.DeclaringType.Sig, type) ||
            caller.Address == 0 || caller.Address != function.Address ||
            caller.Index < 0 || caller.Index >= model.Methods.Length ||
            !ReferenceEquals(model.Methods[caller.Index], caller) || !definition.Methods.Contains(caller) ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.Params.Count(p => p.Role == ParamRole.This) != 1 ||
            abi.This is not { Role: ParamRole.This, ArgumentIndex: -1, IsDouble: false,
                Pass: PassKind.Integer, Position: 0, Count: 1, Size: 8 } thisAbi ||
            !ReferenceEquals(thisAbi.Type, type) ||
            receiver is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: 0 } ||
            !function.Params.TryGetValue(0, out Node? parameter) || !ReferenceEquals(parameter, receiver) ||
            !ReferenceEquals(target.Object, owner) || target.Type is not { } aggregate ||
            !ValueDefinition(aggregate, out _) || aggregate.Definition!.IsByRefLike ||
            !ReferenceEquals(target.Field.DeclaringType, definition) ||
            !ManagedObjectAggregateStoreBarrierProof.ObjectField(target, type, layouts, model.Sigs,
                out int offset, out int size) || size is not (8 or 16) ||
            target.Field.Index < 0 || target.Field.Index >= model.Fields.Length ||
            !ReferenceEquals(model.Fields[target.Field.Index], target.Field))
            return null;

        var classes = new List<TypeDef>();
        var seen = new HashSet<TypeDef>();
        TypeSig? current = type;
        for (int depth = 0; current != null; depth++)
        {
            if (depth >= 16 || current.Definition is not { IsValueType: false,
                    IsInterface: false, IsEnum: false, GenericParameters.Length: 0 } original ||
                !OriginalClassSignature(model, current, original) ||
                original.Index < 0 || original.Index >= model.Types.Length ||
                !ReferenceEquals(model.Types[original.Index], original) ||
                !ReferenceEquals(original.Sig, current) || !seen.Add(original) ||
                !ParametricReferenceFieldLayout.CompleteLayout(current, layouts, model.Sigs))
                return null;
            classes.Add(original);
            current = original.BaseType;
        }
        TypeSig[] roots = classes.Select(c => c.Sig)
            .Concat(classes.SelectMany(c => c.Fields).Where(f => !f.IsStatic).Select(f => f.Type))
            .Concat(new[] { aggregate, caller.ReturnType }).Concat(caller.Parameters.Select(p => p.Type))
            .Where(t => !t.IsVoid).Distinct().ToArray();
        if (CaptureClassIdentities(model, layouts, roots) is not { } identities ||
            ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, roots) is not { } metadata ||
            ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, layouts, roots) is not { } extents)
            return null;
        var fresh = new LayoutCalculator(model) { ReuseBaseTailPadding = layouts.ReuseBaseTailPadding };
        MethodAbi freshAbi = new Aapcs64Abi(model, fresh).For(caller, [], []);
        if (!WholeAggregateCallArgumentProof.SameAbi(abi, freshAbi) ||
            !ManagedObjectAggregateStoreBarrierProof.ObjectField(target, type, fresh, model.Sigs,
                out int freshOffset, out int freshSize) || freshOffset != offset || freshSize != size)
            return null;
        static TypeLayout Copy(TypeLayout layout) => new()
        { Size = layout.Size, Align = layout.Align, Known = layout.Known,
            DataSize = layout.DataSize, Fields = layout.Fields.ToArray() };
        static bool SameLayout(TypeLayout first, TypeLayout second) =>
            first.Size == second.Size && first.Align == second.Align && first.Known == second.Known &&
            first.DataSize == second.DataSize && first.Fields.SequenceEqual(second.Fields);
        var fields = classes.Select(c => (Type: c, Signature: c.Sig, Fields: c.Fields.ToArray(),
            Parent: c.BaseType, Flags: c.Flags, Sizes: c.Sizes, Packing: c.PackingSize,
            Index: c.Index, Layout: Copy(layouts.Of(c.Sig)))).ToArray();
        if (fields.Any(saved => !SameLayout(saved.Layout, fresh.Of(saved.Signature)))) return null;
        var members = classes.SelectMany(c => c.Fields).Select(f =>
            (Field: f, f.Index, f.Token, f.Name, f.Offset, f.Attrs, f.Type, f.DeclaringType)).ToArray();
        FieldDef selected = target.Field;
        TypeSig? declaring = target.DeclaringType;
        int selectedIndex = selected.Index, callerIndex = caller.Index;
        Func<bool> callerCurrent = ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(caller);
        bool Valid() => identities() && callerCurrent() && metadata() && extents() &&
            model.Image.Arch == CpuArch.Arm64 && model.Image.Os == TargetOs.Android && model.Image.PointerSize == 8 &&
            ReferenceEquals(function.Regs, RegisterModel.Arm64) &&
            owner.Index == -1 && ReferenceEquals(owner.Type, type) &&
            ReferenceEquals(target.Object, owner) && ReferenceEquals(target.Field, selected) &&
            ReferenceEquals(target.Type, aggregate) && ReferenceEquals(target.DeclaringType, declaring) &&
            caller.Address == function.Address && ReferenceEquals(caller.DeclaringType, definition) &&
            caller.Index == callerIndex && callerIndex < model.Methods.Length &&
            ReferenceEquals(model.Methods[callerIndex], caller) && definition.Methods.Contains(caller) &&
            receiver is { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: 0 } &&
            function.Params.TryGetValue(0, out Node? originalThis) && ReferenceEquals(originalThis, receiver) &&
            selected.Index == selectedIndex && selectedIndex < model.Fields.Length &&
            ReferenceEquals(model.Fields[selectedIndex], selected) &&
            WholeAggregateCallArgumentProof.SameAbi(abi, freshAbi) &&
            fields.All(saved => saved.Type.Index == saved.Index && saved.Index < model.Types.Length &&
                ReferenceEquals(model.Types[saved.Index], saved.Type) &&
                ReferenceEquals(saved.Type.Sig, saved.Signature) &&
                OriginalClassSignature(model, saved.Signature, saved.Type) &&
                saved.Type.Fields.SequenceEqual(saved.Fields) &&
                ReferenceEquals(saved.Type.BaseType, saved.Parent) && saved.Type.Flags == saved.Flags &&
                saved.Type.Sizes.Equals(saved.Sizes) && saved.Type.PackingSize == saved.Packing &&
                SameLayout(layouts.Of(saved.Signature), saved.Layout)) &&
            members.All(saved => saved.Field.Index == saved.Index && saved.Field.Token == saved.Token &&
                saved.Field.Name == saved.Name && saved.Field.Offset == saved.Offset && saved.Field.Attrs == saved.Attrs &&
                ReferenceEquals(saved.Field.Type, saved.Type) &&
                ReferenceEquals(saved.Field.DeclaringType, saved.DeclaringType)) &&
            ManagedObjectAggregateStoreBarrierProof.ObjectField(target, type, layouts, model.Sigs,
                out int at, out int extent) && at == offset && extent == size;
        return Valid() ? new(owner, target, receiver, function, type, selected, Valid) : null;
    }

    // Il2CppModel resolves the canonical System.Object row as PrimitiveSig(Object).
    // Admit that one terminal root with its original definition and interned signature;
    // a primitive spelling alone cannot supply class identity or a replacement base.
    private static bool OriginalClassSignature(Il2CppModel model, TypeSig signature, TypeDef definition)
    {
        if (!ReferenceEquals(signature.Definition, definition) || !ReferenceEquals(definition.Sig, signature))
            return false;
        if (signature is TypeDefSig) return true;
        return signature is PrimitiveSig { Element: Il2CppTypeEnum.Object } &&
            definition is { Namespace: "System", Name: "Object", BaseType: null, DeclaringType: null,
                IsValueType: false, IsInterface: false, IsEnum: false, GenericParameters.Length: 0 } &&
            definition.Assembly?.Name is "mscorlib" or "System.Private.CoreLib" &&
            ReferenceEquals(model.FindType("System.Object"), definition) &&
            ReferenceEquals(model.Sigs.Primitive(Il2CppTypeEnum.Object, definition), signature);
    }

    // Layout equality does not freeze the identity emitted for a named type.
    // Keep this local to the class-owner witness: its existing signature roots
    // and finite declaring chains must still name the original metadata.
    private static Func<bool>? CaptureClassIdentities(Il2CppModel model, LayoutCalculator layouts, TypeSig[] roots)
    {
        var signatures = new HashSet<TypeSig>();
        var definitions = new HashSet<TypeDef>();
        bool Visit(TypeSig signature, int depth)
        {
            if (depth >= 16 || signatures.Count >= 128) return false;
            if (!signatures.Add(signature)) return true;
            if (signature is GenericInstSig generic && !generic.Arguments.All(a => Visit(a, depth + 1)))
                return false;
            if (signature.ElementType is { } element && !Visit(element, depth + 1)) return false;
            if (signature.Definition is not { } definition) return true;
            var chain = new HashSet<TypeDef>();
            for (TypeDef? named = definition; named != null; named = named.DeclaringType)
            {
                if (chain.Count >= 16 || !chain.Add(named) || definitions.Count >= 128 ||
                    named.Index < 0 || named.Index >= model.Types.Length ||
                    !ReferenceEquals(model.Types[named.Index], named) || named.Assembly == null ||
                    !model.Assemblies.Contains(named.Assembly)) return false;
                definitions.Add(named);
            }
            if (definition.BaseType is { } parent && !Visit(parent, depth + 1)) return false;
            return !definition.IsValueType || signature is PrimitiveSig ||
                layouts.Of(signature).Fields.All(field => Visit(field.Type, depth + 1));
        }
        if (!roots.All(root => Visit(root, 0))) return null;
        var types = definitions.Select(t => (Type: t, t.Index, t.Token, t.Name, t.Namespace,
            t.Flags, t.DeclaringType, t.Sig, t.Assembly)).ToArray();
        AssemblyModel[] originalAssemblies = types.Select(t => t.Assembly).Distinct().ToArray();
        if (originalAssemblies.Any(a => a.Version == null || a.PublicKey == null)) return null;
        var assemblies = originalAssemblies.Select(a => (Assembly: a,
            a.Index, a.Token, a.Name, a.ImageName, a.Version, a.Culture, a.Flags, a.HashAlg,
            a.PublicKeyToken, PublicKey: a.PublicKey.ToArray())).ToArray();
        return () => types.All(t => t.Type.Index == t.Index && t.Index >= 0 && t.Index < model.Types.Length &&
                ReferenceEquals(model.Types[t.Index], t.Type) && t.Type.Token == t.Token &&
                t.Type.Name == t.Name && t.Type.Namespace == t.Namespace && t.Type.Flags == t.Flags &&
                ReferenceEquals(t.Type.DeclaringType, t.DeclaringType) && ReferenceEquals(t.Type.Sig, t.Sig) &&
                ReferenceEquals(t.Type.Assembly, t.Assembly)) &&
            assemblies.All(a => model.Assemblies.Contains(a.Assembly) &&
                a.Assembly.Index == a.Index && a.Assembly.Token == a.Token &&
                a.Assembly.Name == a.Name && a.Assembly.ImageName == a.ImageName &&
                Equals(a.Assembly.Version, a.Version) && a.Assembly.Culture == a.Culture &&
                a.Assembly.Flags == a.Flags && a.Assembly.HashAlg == a.HashAlg &&
                a.Assembly.PublicKeyToken == a.PublicKeyToken &&
                a.Assembly.PublicKey is { } key && key.SequenceEqual(a.PublicKey));
    }

    private static bool ClassOwnerValid(Witness proof) => proof.ClassOwner is { } owner &&
        proof.DestinationFrameOffset == null && proof.DestinationVariable == null && proof.NativeFunction == null &&
        ReferenceEquals(proof.Owner, owner.Owner) && ReferenceEquals(proof.Target, owner.Target) &&
        ReferenceEquals(proof.Receiver, owner.Receiver) && ReferenceEquals(proof.OwnerType, owner.Type) &&
        ReferenceEquals(proof.NativeBlocks, owner.Function.Blocks) &&
        owner.Function.Params.TryGetValue(owner.Function.Regs.StackPointer, out Node? stack) &&
        ReferenceEquals(proof.Stack, stack) && stack.Aux == null && stack.Imm == owner.Function.Regs.StackPointer &&
        ReferenceEquals(proof.Target.Field, owner.Field) && owner.Current();

    private static bool CheckedOwnerLayout(TypeSig type, Witness proof, out TypeLayout? layout)
    {
        if (proof.ClassOwner == null) return CheckedLayout(type, proof, out layout);
        layout = null;
        if (!ClassOwnerValid(proof) || !ReferenceEquals(type, proof.OwnerType) ||
            !ParametricReferenceFieldLayout.CompleteLayout(type, proof.Layouts, proof.Sigs))
            return false;
        layout = proof.Layouts.Of(type);
        return layout.Known;
    }
}
