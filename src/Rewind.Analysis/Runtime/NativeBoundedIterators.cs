using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// Complete memory contract for a checked eight-byte traversal stack in a value-type iterator.
/// Both the actual AOT branch and the actual managed fallback are required. Calls are retained;
/// this is only a bound/non-export fact for the supplied private buffer and its carrier.
/// </summary>
internal static partial class NativeBoundedIterators
{
    internal sealed record Contract(int ReceiverBytes, int PointerOffset, int LengthOffset, int ElementBytes);
    private sealed class Cache { internal readonly Dictionary<(ulong, string), Contract?> Results = []; }
    private static readonly ConditionalWeakTable<ProgramAnalysis, Cache> Caches = new();

    internal static Contract? At(ProgramAnalysis program, ulong address, TypeSig receiver)
    {
        if (program.FrozenBurstInput() == null) return null;
        var cache = Caches.GetValue(program, _ => new()).Results;
        lock (cache)
        {
            var key = (address, receiver.Key);
            if (cache.TryGetValue(key, out var found)) return found;
            cache[key] = null;
            try { return cache[key] = Prove(program, address, receiver); }
            catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException) { return null; }
        }
    }

    private static Contract? Prove(ProgramAnalysis program, ulong address, TypeSig receiver)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            receiver.ContainsGenericParameter || !receiver.IsValueType ||
            receiver.Definition is not { GenericParameters.Length: 0 } owner ||
            program.Layouts.SizeOf(receiver) is not { Known: true, Size: 192 }) return null;
        var original = program.Resolve(address);
        if (!original.Methods.Any(method => method.Address == address && !method.IsStatic &&
            !method.IsAbstract && method.Parameters.Length == 0 &&
            ReferenceEquals(method.DeclaringType, owner) &&
            method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean })) return null;
        A64Instruction[]? forward = BurstAotBindings.Body(image, address, InstanceThunk);
        if (forward == null) return null;
        ulong invokeAddress = forward[0].Target;
        MethodDef[] invokes = program.Resolve(invokeAddress).Methods.Where(method =>
            method.Address == invokeAddress && method.IsStatic && method.Name == "Invoke" &&
            ReferenceEquals(method.DeclaringType.DeclaringType, owner) &&
            method.Parameters is [{ Type: ByRefSig argument }] && argument.ElementType.Key == receiver.Key &&
            method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean }).ToArray();
        if (invokes.Length != 1) return null;
        A64Instruction[]? dispatch = BurstAotBindings.Body(image, invokeAddress, Dispatch);
        if (dispatch == null ||
            !BurstAotBindings.Helper(program, dispatch[11], HelperKind.MetadataInit, 1) ||
            !BurstAotBindings.Helper(program, dispatch[17], HelperKind.ClassInit, 1) ||
            !program.Resolve(dispatch[19].Target).Methods.Any(method => method.Address == dispatch[19].Target &&
                method.IsStatic && method.Parameters.Length == 0 &&
                method.FullName == "Unity.Burst.BurstCompiler::get_IsEnabled" &&
                method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean }) ||
            BurstAotBindings.Resolve(program, dispatch[23].Target, invokes[0]) is not { } binding) return null;
        A64Instruction[]? managed = BurstAotBindings.Body(image, dispatch[36].Target, ManagedIterator);
        A64Instruction[]? native = BurstAotBindings.Body(binding.Image, binding.Entry, Iterator);
        if (managed == null || native == null || !ManagedCallees(program, managed) ||
            !BurstCallees(binding.Image, native)) return null;

        // The complete 1,928/2,024-byte templates read the header pointer and count but never write
        // either. Every pop tests index < (uint)count before [ptr+index*8], including the +4 word;
        // every push tests its old index before the same two stores. The fresh carrier count is
        // separately required to equal the caller's actual allocation/8 and fit signed int.
        // Only stackSize/current/threshold scalar fields are written; no address or header escapes.
        // The dispatcher preserves r0 on both branches and returns only the one-byte bool result.
        return new(192, 0, 8, 8);
    }

    private static bool ManagedCallees(ProgramAnalysis program, A64Instruction[] code)
    {
        foreach (int i in new[] {15,18,21,24,27,30,33,36,39})
            if (!BurstAotBindings.Helper(program, code[i], HelperKind.MetadataInit, 1)) return false;
        foreach (int i in new[] {224,277})
            if (!BurstAotBindings.Helper(program, code[i], HelperKind.ClassInit, 1)) return false;
        ulong assume = code[76].Target;
        if (program.Model.Image is not ElfImage image ||
            BurstAotBindings.Body(image, assume, EmptyVoid) == null ||
            new[] {96,113,128,136,141,151,166,171,181,196,201,211,318,340,377,394}
                .Any(i => code[i].Target != assume)) return false;
        // These are the only normal subcalls receiving any interior address of the receiver.
        // The independent complete-callee proof includes their real Burst/fallback dispatch too.
        if (!NativeFixedVectorReads.Within(program, code[234].Target, 3, 56) ||
            !NativeFixedVectorReads.Within(program, code[234].Target, 4, 12) ||
            !NativeFixedVectorReads.Within(program, code[285].Target, 3, 12) ||
            code[330].Target != code[352].Target ||
            !NativeFixedVectorReads.Within(program, code[330].Target, 0, 56)) return false;
        // Error paths overwrite r19 with newly allocated exceptions; all real arguments are then
        // exception/string/metadata values, not the old carrier or its payload. Account for each
        // callee and its physical argument list, including the no-return throw.
        foreach (int i in new[] {437,442,449,461,471,476})
            if (!MetadataValue(program, code[i].Target)) return false;
        foreach (int i in new[] {438,462,472})
            if (!BurstAotBindings.Helper(program, code[i], HelperKind.ObjectNew, 1)) return false;
        foreach (int i in new[] {452,468})
            if (!BurstAotBindings.Helper(program, code[i], HelperKind.Throw, 2) ||
                program.Helpers.At(code[i].Target) is not { NoReturn: true }) return false;
        return VoidArguments(program, code[446].Target, 3) &&
            VoidArguments(program, code[465].Target, 2) && VoidArguments(program, code[480].Target, 3);
    }

    private static bool VoidArguments(ProgramAnalysis program, ulong address, int count)
    {
        if (!program.Context.IsManaged(address)) return false;
        var shape = program.ShapeOf(address);
        return shape is { Returns: CallReturn.Void, Slots: { } slots } && slots.Count == count &&
            slots.Select((slot, i) => slot == new ArgSlot(ArgSlotKind.IntReg, i)).All(equal => equal);
    }

    private static bool MetadataValue(ProgramAnalysis program, ulong address)
    {
        HashSet<ulong> cores = Arm64MetadataInitializerReturn.InputCores(program);
        if (!cores.Contains(address))
        {
            if (program.Model.Image is not ElfImage image ||
                BurstAotBindings.Body(image, address, InstanceThunk) is not { } thunk ||
                !cores.Contains(thunk[0].Target)) return false;
        }
        var shape = program.ShapeOf(address);
        return shape is { Returns: CallReturn.Integer, Slots: { Count: 1 } slots } &&
            slots[0] == new ArgSlot(ArgSlotKind.IntReg, 0);
    }

    private static bool BurstCallees(ElfImage image, A64Instruction[] code)
    {
        if (!BurstAotBindings.PltTarget(image, code[164].Target, out _, out ulong target)) return false;
        int[] bounds = [12,12,12,48,12,12,4,4];
        for (int i = 0; i < bounds.Length; i++)
            if (!NativeFixedVectorReads.WithinAuxiliary(image, target, i, bounds[i])) return false;
        // The sole normal call receives three private Int3 values, receiver+104 projection,
        // receiver+92 point and private out cells. Its independent complete native contract
        // proves fixed widths, no export and no call through a pointer loaded from these values.
        // Three failure calls only receive readonly diagnostic string addresses and end in BRK.
        // They receive neither this nor stack.ptr; no normal edge resumes after the callback.
        return new[] {486,495,504}.All(i => code[i].Op == A64Op.Blr &&
            code[i + 1].Word == 0xD43E0000u);
    }
}
