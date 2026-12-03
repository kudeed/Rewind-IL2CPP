using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A closed derived receiver states the actual arguments of its generic base, including after
    // a successful class test. Reference-sharing getters often need no runtime context and are
    // handed null MethodInfo; that weak convention must not outweigh this exact receiver contract.
    // Refine only a registered direct reference-shared candidate and retain every physical slot.
    private bool RefineCandidateReceiver(Node call, MethodDef method, TypeSig[] classes,
        TypeSig[] methods, MethodInst? inst, MethodAbi original, out MethodAbi refined)
    {
        refined = original;
        if (inst == null || inst.Address == 0 || method.IsStatic || method.DeclaringType.IsValueType ||
            method.DeclaringType.IsInterface || classes.Length == 0 ||
            classes.Length != method.DeclaringType.GenericParameters.Length ||
            classes.Any(type => !IsReference(type) || !UnusedReceiverProof.ClosedSignature(type)) ||
            method.GenericParameters.Length != 0 || methods.Length != 0 || !original.Known ||
            original.UsesFullySharedRuntime ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || info.Target != inst.Address ||
            !ReferenceEquals(inst.Method, method) ||
            original.This is not { Pass: PassKind.Integer, Size: 8, Count: 1, Position: var position } ||
            IntAt(call, position) is not { } node) return false;
        TypeSig? receiver = Peek(node) switch
        {
            SVal value => value.Type,
            SNewObject made => made.Type,
            _ => null,
        };
        if (receiver == null || !IsReference(receiver)) return false;
        receiver = VirtualReceiverType(node, receiver, call);
        TypeSig[]? exact = DeclaringArguments(receiver, method.DeclaringType);
        if (exact == null || exact.Length != classes.Length ||
            exact.Any(type => !IsReference(type) || !UnusedReceiverProof.ClosedSignature(type))) return false;
        MethodAbi candidate = _p.Abi.ForBody(method, exact, methods, inst.BodyInstantiation ?? inst);
        if (!candidate.Known || candidate.UsesFullySharedRuntime ||
            candidate.Return != original.Return || candidate.ReturnSize != original.ReturnSize ||
            candidate.ReturnCount != original.ReturnCount || candidate.ReturnIsDouble != original.ReturnIsDouble ||
            candidate.UsesFullySharedReturnBuffer != original.UsesFullySharedReturnBuffer ||
            (candidate.ReturnBuffer == null) != (original.ReturnBuffer == null) ||
            candidate.Params.Count != original.Params.Count ||
            candidate.Params.Zip(original.Params).Any(pair =>
                pair.First.Role != pair.Second.Role || pair.First.ArgumentIndex != pair.Second.ArgumentIndex ||
                pair.First.Position != pair.Second.Position || pair.First.Pass != pair.Second.Pass ||
                pair.First.Count != pair.Second.Count || pair.First.Size != pair.Second.Size ||
                pair.First.IsDouble != pair.Second.IsDouble)) return false;
        refined = candidate;
        return true;
    }
}
