using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private static readonly ConditionalWeakTable<ProgramAnalysis,
        Dictionary<(ulong Compiler, TypeDef Delegate, int MaximumStringBytes), bool>> UnityRouteCaches = new();

    private static bool TryUnityRegistration(ProgramAnalysis program, MethodDef requested,
        TypeDef delegateType, ulong compilerEntry, out string requestId)
    {
        requestId = "";
        if (program.FrozenUnityInput() is not { } input ||
            NativeRequestSignature(program, requested) is not { } signature ||
            !UnityRequestAllocationBound(signature, out int maximumStringBytes))
            return false;
        var results = UnityRouteCaches.GetValue(program, _ => []);
        lock (results)
        {
            var key = (compilerEntry, delegateType, maximumStringBytes);
            if (!results.TryGetValue(key, out bool valid))
                results[key] = valid = UnityRequestRoute(program, input.Image, delegateType, compilerEntry, maximumStringBytes);
            if (!valid) return false;
        }
        requestId = NativeRequestHash(signature);
        return true;
    }

    private static bool UnityRequestRoute(ProgramAnalysis program, ElfImage unity, TypeDef delegateType,
        ulong compilerEntry, int maximumStringBytes)
    {
        if (program.Model.Image is not ElfImage primary ||
            !ManagedName(program, compilerEntry, "Unity.Burst.BurstCompiler::Compile", 3, true, "Unity.Burst") ||
            Body(primary, compilerEntry, ManagedCompileEntry) is not { } entry ||
            !ManagedName(program, entry[33].Target, "System.Delegate::get_Method", 0, false) ||
            !MetadataType(program, entry[16], entry[17], "System", "Delegate") ||
            !ManagedName(program, entry[47].Target, "Unity.Burst.BurstCompiler::Compile", 5, true, "Unity.Burst") ||
            Body(primary, entry[47].Target, ManagedCompileRequest) is not { } request ||
            !MetadataType(program, request[74], request[75], "System", "Delegate") ||
            Usage(program, request[199], request[201]) is not { Kind: UsageKind.StringLiteral, String: "$BurstManaged" } ||
            !ManagedName(program, request[203].Target, "System.String::EndsWith", 1, false) ||
            !ManagedName(program, request[247].Target,
                "Unity.Burst.LowLevel.BurstCompilerService::CompileAsyncDelegateMethod", 2, true, "UnityEngine.CoreModule") ||
            !ManagedName(program, request[249].Target,
                "Unity.Burst.LowLevel.BurstCompilerService::GetAsyncCompiledAsyncDelegateMethod", 1, true, "UnityEngine.CoreModule") ||
            !NativeManagedExceptionContract.OnlyRethrow(program, request[247].Target) ||
            ExactExceptionBody(primary, request[247].Target, ManagedCompileAsync) is not { } beginManaged ||
            Body(primary, request[249].Target, ManagedReadCompiled) is not { } readManaged ||
            !ProtectedBridgeOperations(program, beginManaged) ||
            !Helper(program, beginManaged[65], HelperKind.ResolveICall, 1) ||
            !Helper(program, readManaged[8], HelperKind.ResolveICall, 1)) return false;

        const string compileIcall = "Unity.Burst.LowLevel.BurstCompilerService::CompileAsyncDelegateMethod_Injected";
        const string readIcall = "Unity.Burst.LowLevel.BurstCompilerService::GetAsyncCompiledAsyncDelegateMethod";
        if (!Literal(primary, beginManaged[63], beginManaged[64], compileIcall) ||
            !Literal(primary, readManaged[6], readManaged[7], readIcall) ||
            UnityInternalCall(unity, compileIcall) is not { } compileNative ||
            UnityInternalCall(unity, readIcall) is not { } readNative ||
            Body(unity, compileNative, UnityCompileAsync) is not { } engine ||
            Body(unity, readNative, UnityReadCompiled) is not { } readThunk ||
            PageOffset(engine[11], engine[12]) is not { } objectSlot ||
            !UnityManagedObjectSlot(program, unity, objectSlot) ||
            Body(unity, engine[34].Target, UnityBeginRequest) is not { } begin ||
            Body(unity, readThunk[0].Target, UnityReadResult) is not { } read ||
            begin[21].Op != A64Op.Adr ||
            Body(unity, begin[21].Target, UnityPublishResult) is not { } publish ||
            !UnityResultChannel(unity, begin, publish, read) ||
            Body(unity, begin[30].Target, UnityDescribeDelegate) is not { } describe ||
            !UnityDelegateDescription(program, unity, describe, delegateType) ||
            Body(unity, describe[65].Target, UnityDispatchRequest) is not { } dispatch ||
            Body(unity, dispatch[29].Target, UnityAotRequest) is not { } aot ||
            !UnityAotEnvironment(program, unity, dispatch, aot) ||
            !UnityRequestFormatting(unity, aot, maximumStringBytes) ||
            Body(unity, aot[131].Target, UnityLookupAot) is not { } lookup ||
            !UnityDlsymTail(unity, lookup[14].Target)) return false;
        // The unchanged generated entry calls Compile(delegate,true,false), whose exact forwarding
        // body passes delegate.Method and (true,false,false). The sole delegate-replacement arm
        // requires the proved "$BurstManaged" suffix, excluded for NativeRequestSignature. Thus
        // the service hashes precisely the MethodInfo stored by the matched generated constructor.
        // All native/managed failure paths remain in the original program; this is target identity
        // information for the bounded-callee proof, not a replacement of compilation or dispatch.
        return true;
    }

    private static bool UnityResultChannel(ElfImage image, A64Instruction[] begin,
        A64Instruction[] publish, A64Instruction[] read)
    {
        ulong? map = PageOffset(begin[14], begin[15]);
        ulong? mutex = PageOffset(begin[9], begin[10]);
        if (!map.HasValue || !mutex.HasValue ||
            PageOffset(publish[11], publish[12]) != map || PageOffset(read[6], read[7]) != map ||
            PageOffset(publish[5], publish[6]) != mutex || PageOffset(read[3], read[4]) != mutex ||
            PageOffset(read[23], read[24]) != mutex ||
            publish[16].Target != read[11].Target || begin[13].Target != publish[10].Target ||
            begin[13].Target != read[5].Target ||
            Body(image, read[11].Target, UnityFindResultIterator) is not { } find ||
            Body(image, find[5].Target, UnityFindResultCell) == null ||
            Body(image, begin[17].Target, UnityInsertResultCell) == null) return false;
        // The complete callback accepts mode32, writes the same map's request cell at +16, and
        // readback returns that exact cell. Both lookups use the same ID from the managed request;
        // the complete lookup compares the real 32-bit key in every candidate before returning
        // the corresponding cell. The insertion clears that value before invoking the compiler.
        // The native mutex preserves the publication/read order and the original zero result.
        return true;
    }

    private static bool UnityDlsymTail(ElfImage image, ulong address)
    {
        if (!image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) || range.Chained ||
            range.Start != address || range.End - address != 4 || !image.TrySpan(address, 4, out _)) return false;
        A64Instruction tail = A64Decoder.Decode(image.U32(address), address);
        return tail.Op == A64Op.B && Imported(image, tail.Target, "dlsym");
    }

    private static bool MetadataType(ProgramAnalysis program, A64Instruction page, A64Instruction load,
        string ns, string name) => Usage(program, page, load)?.Type?.Definition is { } type &&
        type.Namespace == ns && type.Name == name &&
        type.Assembly.Name is "mscorlib" or "System.Private.CoreLib";

    private static bool ManagedName(ProgramAnalysis program, ulong address, string fullName,
        int parameters, bool isStatic, string? assembly = null)
    {
        if (!program.Model.MethodsByAddress.TryGetValue(address, out List<MethodDef>? methods)) return false;
        MethodDef[] exact = methods.Where(m => m.Address == address && m.FullName == fullName &&
            m.Parameters.Length == parameters && m.IsStatic == isStatic && m.GenericParameters.Length == 0 &&
            !m.IsAbstract && (m.Flags & MethodDef.PInvokeImpl) == 0 &&
            (assembly == null ? m.DeclaringType.Assembly.Name is "mscorlib" or "System.Private.CoreLib"
                : m.DeclaringType.Assembly.Name == assembly)).Distinct().ToArray();
        return exact.Length == 1;
    }

    private static bool ProtectedBridgeOperations(ProgramAnalysis program, A64Instruction[] bridge)
    {
        if (new[] { 10, 13, 26 }.Any(i => !Helper(program, bridge[i], HelperKind.MetadataInit, 1))) return false;
        // All protected direct operations before the actual engine call are generated string/span
        // marshalling in the original core libraries. The fresh delegate is held in x19 and is not
        // an argument to any of these operations. Foreign native targets cannot borrow the managed
        // exception-wrapper non-null contract.
        foreach (int index in new[] { 31, 38, 43, 49, 51, 57 })
        {
            ulong address = bridge[index].Target;
            var methods = new List<MethodDef>();
            if (program.Model.MethodsByAddress.TryGetValue(address, out var definitions))
                methods.AddRange(definitions.Where(m => m.Address == address));
            if (program.Model.InstsByAddress.TryGetValue(address, out var instances))
                methods.AddRange(instances.Where(i => i.Address == address).Select(i => i.Method));
            if (methods.Count == 0 || methods.Any(m => m.DeclaringType.Assembly.Name is not
                    ("mscorlib" or "System.Private.CoreLib" or "UnityEngine.CoreModule") ||
                    (m.Flags & MethodDef.PInvokeImpl) != 0)) return false;
        }
        return true;
    }

    // Used only after NativeManagedExceptionContract has authenticated this bridge's complete
    // original LSDA/RTTI and rethrow protocol. General Body continues to require an LSDA-free body.
    private static A64Instruction[]? ExactExceptionBody(ElfImage image, ulong address, Pattern pattern)
    {
        FunctionRange[] matches = image.FunctionTable.Where(r => r.Start == address).ToArray();
        if (matches.Length != 1 || matches[0].Chained || matches[0].End <= address ||
            matches[0].End - address != (ulong)pattern.Words.Length * 4 ||
            image.SectionAt(address) is not { IsExecutable: true } section || matches[0].End > section.End ||
            !image.TrySpan(address, pattern.Words.Length * 4, out _)) return null;
        var result = new A64Instruction[pattern.Words.Length];
        for (int i = 0; i < result.Length; i++)
        {
            uint word = image.U32(address + (uint)i * 4);
            uint mask = pattern.Links.Contains(i) ? 0xFC000000u : pattern.Pages.Contains(i) ? 0x9F00001Fu
                : pattern.Offsets.Contains(i) ? 0xFFC003FFu : uint.MaxValue;
            if ((word & mask) != (pattern.Words[i] & mask)) return null;
            result[i] = A64Decoder.Decode(word, address + (uint)i * 4);
            if (pattern.Links.Contains(i))
            {
                if (result[i].Op is not (A64Op.B or A64Op.Bl) || !image.IsCodeAddress(result[i].Target)) return null;
            }
            else if (result[i].Op is A64Op.B or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz &&
                (result[i].Target < address || result[i].Target >= matches[0].End)) return null;
        }
        return result;
    }
}
