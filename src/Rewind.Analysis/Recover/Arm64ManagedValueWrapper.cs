using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A complete native 16-byte readonly value wrapper. The original public
/// constructor copies an in-byref value into its only field; the original
/// public instance factory copies this value to the same wrapper and returns
/// x0/x1. Every native instruction, complete layout, physical ABI and the
/// original mark-only GC helper are independently required.
/// </summary>
internal static class Arm64ManagedValueWrapper
{
    internal static bool ConstructorWords(uint[] words, ulong start, Func<ulong, bool> markOnly) =>
        words.Length == 4 && words[0] == 0x3DC00020 && // ldr q0,[x1]
        words[1] == 0xAA1F03E1 &&                    // mov x1,xzr
        words[2] == 0x3D800000 &&                    // str q0,[x0]
        A64Decoder.Decode(words[3], start + 12) is { Op: A64Op.B, Target: var target } &&
        markOnly(target);

    internal static bool FactoryWords(uint[] words, ulong start, Func<ulong, bool> markOnly) =>
        words.Length == 11 &&
        words[0] == 0xD10083FF && words[1] == 0xF9000BFE && // 32-byte frame; saved lr
        words[2] == 0x3DC00000 && words[3] == 0x910003E0 && // q0=*this; x0=sp
        words[4] == 0xAA1F03E1 && words[5] == 0x3D8003E0 && // x1=0; [sp]=q0
        A64Decoder.Decode(words[6], start + 24) is { Op: A64Op.Bl, Target: var target } &&
        markOnly(target) &&
        words[7] == 0xA94007E0 && words[8] == 0xF9400BFE && // whole result x0/x1; restore lr
        words[9] == 0x910083FF && words[10] == 0xD65F03C0;

    internal static bool LayoutContract(TypeDef wrapper, TypeDef value, FieldDef field,
        TypeLayout wrapperLayout, TypeLayout valueLayout)
    {
        bool Plain(TypeDef type) => type.IsValueType && !type.IsEnum && !type.IsByRefLike &&
            !type.IsGenericDefinition && (type.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout &&
            type.Sig is TypeDefSig exact && ReferenceEquals(exact.Definition, type);
        if (!Plain(wrapper) || !Plain(value) || ReferenceEquals(wrapper, value) ||
            wrapper.HasStaticConstructor || wrapper.Methods.Any(m => m.IsStatic && m.Name == ".cctor") ||
            (value.Flags & TypeDef.BeforeFieldInit) == 0 ||
            wrapper.Fields.Where(f => !f.IsStatic).ToArray() is not [var only] ||
            !ReferenceEquals(only, field) || !ReferenceEquals(field.DeclaringType, wrapper) ||
            field.IsStatic || (field.Attrs & FieldDef.InitOnly) == 0 ||
            !ReferenceEquals(field.Type, value.Sig) ||
            !wrapperLayout.Known || wrapperLayout.Size != 16 || wrapperLayout.Align != 8 ||
            wrapperLayout.Fields is not [{ Offset: 0, Size: 16 } slot] ||
            !ReferenceEquals(slot.Field, field) || !ReferenceEquals(slot.Type, value.Sig) ||
            !valueLayout.Known || valueLayout.Size != 16 || valueLayout.Align != 8 ||
            value.Fields.Count(f => !f.IsStatic) != 2 || valueLayout.Fields.Length != 2)
            return false;
        FieldSlot[] fields = valueLayout.Fields.OrderBy(f => f.Offset).ToArray();
        if (fields is not [{ Offset: 0, Size: 8 } reference, { Offset: 8, Size: 2 } token] ||
            reference.Type is not TypeDefSig { Definition.IsValueType: false } ||
            token.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I2 } ||
            fields.Any(f => f.Field.IsStatic || !ReferenceEquals(f.Field.DeclaringType, value) ||
                !ReferenceEquals(f.Type, f.Field.Type) || (f.Field.Attrs & FieldDef.InitOnly) == 0) ||
            fields.Select(f => f.Field).Distinct().Count() != 2 ||
            value.Fields.Where(f => !f.IsStatic).Any(f => !fields.Any(s => ReferenceEquals(s.Field, f))))
            return false;
        return true;
    }

    internal static bool AbiContract(MethodAbi abi, bool constructor, TypeSig wrapper,
        TypeSig value, RegisterModel regs)
    {
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null || abi.Params.Count != (constructor ? 3 : 2) ||
            (constructor ? abi.Return != ReturnKind.Void || !abi.ReturnType.IsVoid
                : abi.Return != ReturnKind.StructInRegisterPair || abi.ReturnSize != 16 ||
                  !ReferenceEquals(abi.ReturnType, wrapper))) return false;
        bool At(AbiParam p, ParamRole role, int index, int register, TypeSig? type) =>
            p.Role == role && p.ArgumentIndex == index && p.Pass == PassKind.Integer &&
            p.Size == 8 && p.Count == 1 && !p.IsDouble && !regs.IsStackPosition(p.Position) &&
            regs.IntRegisterOf(p.Position) == register && ReferenceEquals(p.Type, type);
        if (!At(abi.Params[0], ParamRole.This, -1, 0, constructor ? wrapper : value)) return false;
        if (constructor && (abi.Params[1].Type is not ByRefSig byref ||
            !ReferenceEquals(byref.ElementType, value) ||
            !At(abi.Params[1], ParamRole.Argument, 0, 1, byref))) return false;
        return At(abi.Params[^1], ParamRole.MethodInfo, -1, constructor ? 2 : 1, null);
    }

    private static bool PublicInstance(MethodDef method) =>
        !method.IsStatic && !method.IsVirtual && !method.IsAbstract && !method.IsGenericDefinition &&
        !method.DeclaringType.IsGenericDefinition && (method.Flags & MethodDef.AccessMask) == 6 &&
        method.Address != 0;

    private static bool Native(MethodDef method, ProgramAnalysis program, bool constructor)
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.Format != ImageFormat.Elf ||
            program.Model.Image.PointerSize != 8 || program.RangeOf(method.Address) is not { } range ||
            range.Start != method.Address || range.End - range.Start != (constructor ? 16UL : 44UL)) return false;
        uint[] words = Enumerable.Range(0, constructor ? 4 : 11)
            .Select(i => program.Model.Image.U32(range.Start + (ulong)i * 4)).ToArray();
        bool MarkOnly(ulong target) => program.Helpers.At(target) is
            { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true, NoReturn: false, ReturnsValue: false,
                Arm64Clobbers: { } clobbers } && clobbers == Arm64MarkOnlyWriteBarrierShape.Clobbers;
        return constructor ? ConstructorWords(words, range.Start, MarkOnly) : FactoryWords(words, range.Start, MarkOnly);
    }

    private static bool Types(TypeDef wrapper, TypeDef value, ProgramAnalysis program, out FieldDef field)
    {
        field = null!;
        if (wrapper.Fields.Where(f => !f.IsStatic).ToArray() is not [var only]) return false;
        if (!LayoutContract(wrapper, value, only, program.Layouts.Of(wrapper.Sig), program.Layouts.Of(value.Sig))) return false;
        field = only;
        return true;
    }

    private static bool Constructor(MethodDef method, ProgramAnalysis program, out FieldDef field)
    {
        field = null!;
        return PublicInstance(method) && method.IsConstructor && method.ReturnType.IsVoid &&
            method.Parameters is [{ IsIn: true, Type: ByRefSig { ElementType: TypeDefSig value } }] &&
            Types(method.DeclaringType, value.Definition, program, out field) &&
            AbiContract(program.Abi.For(method, [], []), true, method.DeclaringType.Sig, value, program.Abi.Regs) &&
            Native(method, program, true);
    }

    private static bool Factory(MethodDef method, ProgramAnalysis program, out FieldDef field, out MethodDef constructor)
    {
        field = null!; constructor = null!;
        if (!PublicInstance(method) || method.IsConstructor || method.Parameters.Length != 0 ||
            method.ReturnType is not TypeDefSig wrapper || !Types(wrapper.Definition, method.DeclaringType, program, out field) ||
            !AbiContract(program.Abi.For(method, [], []), false, wrapper, method.DeclaringType.Sig, program.Abi.Regs) ||
            !Native(method, program, false)) return false;
        FieldDef exactField = field;
        MethodDef[] matches = wrapper.Definition.Methods.Where(m => Constructor(m, program, out FieldDef f) &&
            ReferenceEquals(f, exactField)).ToArray();
        if (matches.Length != 1) return false;
        constructor = matches[0];
        return true;
    }

    internal static HMethod? Recover(LiftedMethod lifted, ProgramAnalysis program)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_MANAGED_VALUE_WRAPPER") != null ||
            lifted.ClassArguments.Length != 0 || lifted.MethodArguments.Length != 0) return null;
        MethodDef method = lifted.Method;
        HMethod result = new() { Method = method };
        HBlock block = new() { Id = 0 };
        if (Constructor(method, program, out FieldDef field))
        {
            HExpr source = new HDeref(new HArg(0) { Type = method.Parameters[0].Type }) { Type = field.Type };
            HExpr destination = new HField { Field = field, Object = new HArg(-1) { Type = method.DeclaringType.Sig }, Type = field.Type };
            block.Statements.Add(new HAssign(destination, source) { Address = method.Address + 8 });
            block.Statements.Add(new HReturn(null) { Address = method.Address + 12 });
            result.Notes.Add("restored original complete managed value-wrapper constructor: exact 16-byte in-byref copy and proven mark-only GC tail");
        }
        else if (Factory(method, program, out field, out MethodDef constructor))
        {
            // Keep the actual public in-byref constructor. A direct readonly
            // field write from its containing type would not be a legal substitute.
            HExpr source = new HAddressOf(new HArg(-1) { Type = method.DeclaringType.Sig })
                { Type = constructor.Parameters[0].Type };
            HExpr created = new HNewObject { Constructor = constructor, Arguments = [source], Type = method.ReturnType };
            block.Statements.Add(new HReturn(created) { Address = method.Address + 40 });
            result.FrameTypes[-32] = method.ReturnType;
            result.Notes.Add("restored original complete managed value-wrapper factory: exact stack copy, mark-only GC call and x0/x1 return; original public in-byref constructor retained");
        }
        else return null;
        result.Blocks.Add(block);
        return result;
    }

    internal static int Fold(HMethod method, ProgramAnalysis program)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_MANAGED_VALUE_WRAPPER") != null) return 0;
        int changed = 0;
        foreach (HBlock block in method.Blocks)
        for (int i = 0; i < block.Statements.Count; i++)
        {
            if (block.Statements[i] is not HAssign { Target: HField { Object: HLocal local } target, Value: var value } write ||
                AccessorFolding.IsAccessible(target.Field, method.Method) ||
                (local.Type != null && !ReferenceEquals(local.Type, local.Variable.Type)) ||
                local.Variable.Type is not TypeDefSig wrapper || !ReferenceEquals(wrapper.Definition, target.Field.DeclaringType) ||
                target.Field.Type is not TypeDefSig inner ||
                (value is HLocal sourceLocal && sourceLocal.Type != null && !ReferenceEquals(sourceLocal.Type, sourceLocal.Variable.Type)) ||
                !ReferenceEquals(value.Type ?? (value as HLocal)?.Variable.Type, inner)) continue;
            MethodDef[] matches = inner.Definition.Methods.Where(m => Factory(m, program, out FieldDef field, out _) &&
                ReferenceEquals(field, target.Field) && InlineFolding.IsAccessible(m, method.Method)).ToArray();
            if (matches.Length != 1) continue;
            MethodDef factory = matches[0];
            // One original complete field store becomes one whole local store.
            // Its producer is still evaluated exactly once at this same statement.
            var call = new HCall { Method = factory, This = value, Arguments = [], Type = wrapper };
            block.Statements[i] = new HAssign(new HLocal(local.Variable) { Type = wrapper }, call) { Address = write.Address };
            (method.PutBack ??= []).Add(factory);
            method.Notes.Add("restored original public value-wrapper boundary at 0x" + write.Address.ToString("X") + ": " + factory.FullName);
            changed++;
        }
        return changed;
    }

}
