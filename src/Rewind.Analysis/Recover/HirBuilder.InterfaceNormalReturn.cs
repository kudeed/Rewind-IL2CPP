using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Normal completion of a retained, already selected callvirt proves its exact
/// incoming receiver non-null. The invocation itself is never moved or removed.
/// </summary>
internal sealed class TypedInterfaceNormalReturnWitness(Function function, Node call,
    Node receiver, Func<bool> stillBound)
{
    internal bool Proves(Function current, RetainedInterfaceSearchProof.Match search,
        Block join, HashSet<Block> removed, Cfg cfg)
    {
        if (!ReferenceEquals(current, function) || !ReferenceEquals(receiver, search.Receiver) ||
            !stillBound() || function.Problems.Count != 0 || search.Start.Scope != -1 ||
            call is not { Dead: false, Op: Op.Call, Type: VT.None, Block: { Scope: -1 } block,
                Aux: CallInfo { Indirect: true, NoReturn: false } } ||
            !function.Blocks.Contains(block) || !cfg.IsReachable(block) || !cfg.IsReachable(search.Start) ||
            removed.Contains(block) || ReferenceEquals(block, join) ||
            block.Nodes.Count(n => ReferenceEquals(n, call)) != 1 ||
            function.Blocks.Any(b => b.Phis.Contains(call) ||
                !ReferenceEquals(b, block) && b.Nodes.Contains(call))) return false;
        var gates = function.TryGates().ToArray();
        if (gates.Any(g => ReferenceEquals(g.Gate, block) || g.Gate.Succs.Contains(block) ||
                ReferenceEquals(g.Gate, search.Start) || g.Gate.Succs.Contains(search.Start))) return false;
        int at = block.Nodes.IndexOf(call);
        if (block.Terminator is not { } terminator || at >= block.Nodes.IndexOf(terminator) ||
            block.Nodes.Take(at).Any(n => n.IsTerminator)) return false;
        // A surviving block's normal continuation crosses every earlier instruction.
        // Do not infer this from PC ordering or from a non-dominating branch arm.
        return ReferenceEquals(block, search.Start)
            ? at < block.Nodes.IndexOf(search.Klass)
            : cfg.Dominates(block, search.Start);
    }
}

public sealed partial class HirBuilder
{
    private readonly List<TypedInterfaceNormalReturnWitness> _typedInterfaceNormalReturns = [];

    private void RecordTypedInterfaceNormalReturn(Node call, Node receiver,
        TypeSig searched, MethodDef method)
    {
        // This entry is reached only after an existing InterfaceEntry invocation was
        // emitted successfully. A raw lookup helper, direct call, tail transfer or
        // deferred result is not a normal-return witness. Start with an exact incoming
        // interface argument; equal field text or a reload is never receiver identity.
        if (!_building || _peeking != 0 || !ReferenceEquals(_node, call) ||
            call is not { Op: Op.Call, Dead: false, Block: { Scope: -1 } block } ||
            !ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 ||
            !ReferenceEquals(chosen.Method, method) ||
            !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, receiver) ||
            !_sem.TryGetValue(receiver, out Sem? semantic) || semantic is not SVal { Expr: HArg argument } ||
            DispatchOperandType(argument) is not { } declared ||
            !ClosedInterfaceDispatchContract.IsClosedInterface(_m, declared) ||
            !ReferenceEquals(argument.Type, declared) || !IncomingInterfaceArgument(receiver, argument, declared) ||
            !UnwrittenInterfaceArgument(argument) ||
            ClosedInterfaceDispatchContract.Select(_m, searched, declared, method.Slot) is not { } binding ||
            !ReferenceEquals(binding.Method, method) || !binding.MatchesAbi(method, chosen.Abi)) return;
        MethodAbi abi = chosen.Abi;
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
            abi.Return != ReturnKind.Void || abi.ReturnType is not PrimitiveSig { Element: Il2CppTypeEnum.Void } ||
            abi.This is not { Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 } ||
            abi.Params.Any(p => p.Pass != PassKind.Integer || p.Count != 1 || p.Position is < 0 or > 7) ||
            abi.Params.Count(p => p.Role == ParamRole.MethodInfo) != 1 ||
            !OriginalInterfaceEntry(call, receiver, searched, method.Slot, abi) ||
            !_hblock.TryGetValue(block, out HBlock? emitted)) return;
        HEval[] statements = emitted.Statements.OfType<HEval>()
            .Where(s => s.Address == call.Addr && s.Expression is HCall c && ReferenceEquals(c.Method, method)).ToArray();
        if (statements.Length != 1 || statements[0].Expression is not HCall invocation ||
            !invocation.Virtual || !ReferenceEquals(invocation.This, argument) ||
            invocation.Constrained != null || invocation.ReceiverIndependentTarget != null ||
            invocation.Alternatives.Count != 0 || invocation.MethodArguments.Length != 0 ||
            !ReferenceEquals(invocation.DeclaringType ?? method.DeclaringType.Sig, searched) ||
            !ReferenceEquals(invocation.Type, abi.ReturnType) ||
            invocation.Arguments.Length != binding.ParameterTypes.Length) return;

        HEval statement = statements[0]; ulong address = call.Addr;
        int argumentIndex = argument.Index, returnSize = abi.ReturnSize, returnCount = abi.ReturnCount;
        AbiParam[] parameters = [.. abi.Params]; TypeSig resultType = abi.ReturnType;
        HExpr[] argumentArray = invocation.Arguments, arguments = [.. invocation.Arguments];
        TypeSig?[] argumentTypes = arguments.Select(a => a.Type).ToArray();
        TypeSig? declaringType = invocation.DeclaringType;
        bool StillBound()
        {
            if (!binding.Unchanged() || !binding.MatchesAbi(method, abi) || !abi.Known ||
                abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
                abi.Return != ReturnKind.Void || abi.ReturnSize != returnSize || abi.ReturnCount != returnCount ||
                !ReferenceEquals(abi.ReturnType, resultType) || !abi.Params.SequenceEqual(parameters) ||
                !ChosenCalls.TryGetValue(call, out var current) || current.Shift != 0 ||
                !ReferenceEquals(current.Method, method) || !ReferenceEquals(current.Abi, abi) ||
                call.Addr != address || !ReferenceEquals(call.Block, block) ||
                !OriginalInterfaceEntry(call, receiver, searched, method.Slot, abi) ||
                !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, receiver) ||
                !_sem.TryGetValue(receiver, out Sem? now) || now is not SVal value ||
                !ReferenceEquals(value.Expr, argument) || argument.Index != argumentIndex ||
                !ReferenceEquals(argument.Type, declared) || !ReferenceEquals(DispatchOperandType(argument), declared) ||
                !IncomingInterfaceArgument(receiver, argument, declared) || !UnwrittenInterfaceArgument(argument) ||
                !_hblock.TryGetValue(block, out HBlock? currentBlock) || !ReferenceEquals(currentBlock, emitted) ||
                !_h.Blocks.Contains(emitted) || statement.Address != address ||
                !ReferenceEquals(statement.Expression, invocation) ||
                _hblock.Values.Sum(b => b.Statements.Count(s => ReferenceEquals(s, statement))) != 1 ||
                !emitted.Statements.Contains(statement) || !invocation.Virtual ||
                !ReferenceEquals(invocation.Method, method) || !ReferenceEquals(invocation.This, argument) ||
                !ReferenceEquals(invocation.DeclaringType, declaringType) || !ReferenceEquals(invocation.Type, resultType) ||
                invocation.Constrained != null || invocation.ReceiverIndependentTarget != null ||
                invocation.Alternatives.Count != 0 || invocation.MethodArguments.Length != 0 ||
                !ReferenceEquals(invocation.Arguments, argumentArray) || !invocation.Arguments.SequenceEqual(arguments) ||
                !arguments.Select(a => a.Type).SequenceEqual(argumentTypes)) return false;
            int occurrences = 0;
            foreach (HStmt s in _hblock.Values.SelectMany(b => b.Statements))
                FinallyFolding.Visit(s, e => { if (ReferenceEquals(e, invocation)) occurrences++; });
            return occurrences == 1;
        }
        if (StillBound()) _typedInterfaceNormalReturns.Add(new(_fn, call, receiver, StillBound));
    }

    private bool OriginalInterfaceEntry(Node call, Node receiver, TypeSig searched, int slot, MethodAbi abi)
    {
        if (call is not { Dead: false, Op: Op.Call, Type: VT.None, Block: { } block,
                Aux: CallInfo { Target: 0, Indirect: true, NoReturn: false, Intrinsic: null } info } ||
            info.SpeculativeStackInputs is { Count: > 0 } || info.Slots.Count != call.In.Length ||
            info.Slots.Count != abi.Params.Count + 1 || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.Target, 0) ||
            abi.Params.Any(p => !info.Slots.Contains(new ArgSlot(ArgSlotKind.IntReg, p.Position))) ||
            !ReferenceEquals(RetainedInterfaceSearchProof.Argument(call, 0), receiver) ||
            call.In[0] is not { Dead: false, Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 } pointer ||
            pointer.In[0] is not { Dead: false, Op: Op.Idiom, Type: VT.I64, Aux: null, In.Length: 3 } entry ||
            entry.Imm != (long)IdiomKind.InterfaceEntry || !ReferenceEquals(entry.In[0], receiver) ||
            entry.In[2] is not { Dead: false, Op: Op.Const, Type: VT.I64, Aux: null, In.Length: 0 } nativeSlot ||
            nativeSlot.Imm != slot || !_sem.TryGetValue(entry.In[1], out Sem? iface) ||
            iface is not SKlass { Type: { } interfaceType } || !ReferenceEquals(interfaceType, searched)) return false;
        AbiParam[] descriptors = abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        if (descriptors.Length != 1 || RetainedInterfaceSearchProof.Argument(call, descriptors[0].Position) is not { } descriptor ||
            !RetainedInterfaceSearchProof.MethodInfo(descriptor, entry)) return false;
        bool Before(Node value, Node after) => ReferenceEquals(value.Block, block) && !value.Dead &&
            block.Nodes.Count(n => ReferenceEquals(n, value)) == 1 && block.Nodes.IndexOf(value) < block.Nodes.IndexOf(after) &&
            !_fn.Blocks.Any(b => b.Phis.Contains(value) || !ReferenceEquals(b, block) && b.Nodes.Contains(value));
        return Before(entry, pointer) && Before(pointer, call) && Before(entry, descriptor) && Before(descriptor, call);
    }
}
