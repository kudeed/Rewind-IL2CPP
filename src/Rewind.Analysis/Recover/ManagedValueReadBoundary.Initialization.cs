using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal sealed partial class ManagedValueReadBoundary
{
    private Func<bool>? InitializationMetadata(MethodDef method, TypeSig target)
    {
        if (!ReferenceEquals(FrameworkClassConstructor.MethodFor(program.Model), method) ||
            method.Parameters is not [var parameter] || parameter.Type.Definition is not { } handle ||
            target.Definition is not { } initialized) return null;
        bool referenceOnly = FrameworkClassConstructor.IsReferenceOnly(program.Model, method);
        if (MetadataEpoch(referenceOnly ? [] : [method], [method.DeclaringType, handle, initialized]) is not { } metadata)
            return null;
        // The declaration-only object deliberately has no original method-table
        // entry. Bind that exact per-model object, not a same-named substitute.
        int index = method.Index, pindex = parameter.Index, position = parameter.Position;
        uint token = method.Token, ptoken = parameter.Token;
        ulong address = method.Address, adjustor = method.AdjustorThunk;
        ushort flags = method.Flags, impl = method.ImplFlags, slot = method.Slot, attrs = parameter.Attrs;
        TypeDef owner = method.DeclaringType; TypeSig returned = method.ReturnType, parameterType = parameter.Type;
        string name = method.Name;
        ParamDef[] parameters = method.Parameters; GenericParam[] generic = method.GenericParameters;
        return () => metadata() && ReferenceEquals(FrameworkClassConstructor.MethodFor(program.Model), method) &&
            FrameworkClassConstructor.IsReferenceOnly(program.Model, method) == referenceOnly &&
            method.Index == index && method.Token == token && method.Address == address && method.AdjustorThunk == adjustor &&
            method.Flags == flags && method.ImplFlags == impl && method.Slot == slot && method.Name == name &&
            ReferenceEquals(method.DeclaringType, owner) && ReferenceEquals(method.ReturnType, returned) &&
            ReferenceEquals(method.Parameters, parameters) && parameters is [var actual] && ReferenceEquals(actual, parameter) &&
            parameter.Index == pindex && parameter.Token == ptoken && parameter.Position == position && parameter.Attrs == attrs &&
            ReferenceEquals(parameter.Type, parameterType) && ReferenceEquals(method.GenericParameters, generic) && generic.Length == 0;
    }

    private ManagedValueReadInitialization? CalleeInitialization(HMethod core,
        UnusedMethodInfoInput.ReadBoundaryInitializationEdge edge)
    {
        HEval[] candidates = core.Blocks.SelectMany(b => b.Statements).OfType<HEval>()
            .Where(s => s.Address == edge.Address).ToArray();
        return candidates is [var statement] ? ManagedValueReadInitialization.Capture(program.Model, core,
            statement, edge, InitializationMetadata) : null;
    }

    // Consumed only with a complete original public reader. No instruction is
    // moved past another effect: the same-block, immediately preceding runtime
    // operation and the source read become one call at that operation's address.
    private bool CallerInitialization(HMethod body, HBlock guard, HAssign source, BodyProof reader,
        out ManagedValueReadInitialization? prefix)
    {
        prefix = null;
        if (reader.Initialization == null) return true;
        int at = guard.Statements.IndexOf(source);
        if (at < 1 || guard.Statements[at - 1] is not HEval effect ||
            guard.Statements.Take(at).Any(s => s is HJump or HBranch or HSwitch or HReturn or HThrow) ||
            UnusedMethodInfoInput.CaptureReadBoundaryInitialization(program, body.Method, effect.Address) is not { } native ||
            ManagedValueReadInitialization.Capture(program.Model, body, effect, native, InitializationMetadata) is not { } found ||
            !ManagedValueReadInitialization.Same(found, reader.Initialization)) return false;
        prefix = found;
        return prefix.Current() && guard.Statements.IndexOf(source) == at &&
            ReferenceEquals(guard.Statements[at - 1], prefix.Statement);
    }

    private static ulong RemoveReadPrefix(HBlock guard, HAssign source, ManagedValueReadInitialization? initialization)
    {
        // All proofs are current immediately before this existing transaction.
        // An absent initialization preserves the old source/null rewrite exactly.
        ulong address = initialization?.Statement.Address ?? source.Address;
        guard.Statements.RemoveRange(guard.Statements.Count - 2, 2);
        if (initialization != null) guard.Statements.RemoveAt(guard.Statements.Count - 1);
        return address;
    }
}
