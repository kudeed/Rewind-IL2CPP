using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// One provisional raw local is the primary result of an independently proved
/// original interface declaration. This witness authorizes only proving the
/// downstream MethodInfo edge unused. It never changes the local's IL type,
/// selects the interface call, or discards a primary result or native effect.
/// </summary>
internal sealed class DeclaredInterfacePrimaryInput
{
    private readonly HExpr _argument;
    private readonly TypeSig _expected;
    private readonly Func<bool> _current;
    internal DeclaredInterfacePrimaryInput(HExpr argument, TypeSig expected, Func<bool> current)
    { _argument = argument; _expected = expected; _current = current; }

    internal bool Accept(HExpr argument, TypeSig expected, List<Func<bool>> checks)
    {
        if (!ReferenceEquals(argument, _argument) || !ReferenceEquals(expected, _expected) || !_current())
            return false;
        checks.Add(_current);
        return true;
    }
}

public sealed partial class HirBuilder
{
    private sealed record PendingDeclaredInterfacePrimary(Node Call, TypeSig Returned, Func<bool> Current);
    private readonly Dictionary<Node, PendingDeclaredInterfacePrimary> _declaredInterfacePrimaries = [];

    // Invoked only after TryBindDeclaredInterfaceInvocation has proved the
    // actual immutable managed receiver. RetainedInterfacePhysicalAbi supplies
    // supplementary TypeInfo/slot freshness; it is never the receiver evidence.
    private void RememberDeclaredInterfacePrimary(Node call, RetainedInterfaceSearchProof.Match search,
        TypeSig searched, MethodDef method, MethodAbi abi, ClosedInterfaceDispatchContract binding, Node info)
    {
        bool Refused(string stage)
        { TraceDeclaredInterfacePrimary(call, method, abi, "remember/" + stage); return false; }
        if (!_building) { Refused("not-building"); return; }
        if (_peeking != 0) { Refused("peeking"); return; }
        if (!ReferenceEquals(_node, call)) { Refused("current-node"); return; }
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8) { Refused("architecture"); return; }
        if (binding.ReturnType is not TypeDefSig returned ||
            !ClosedInterfaceDispatchContract.IsLocalOutReferenceElement(_m, returned))
        { Refused("original-return-reference"); return; }
        if (method.Parameters.Length != 0 || binding.ParameterTypes.Length != 0 ||
            !ReferenceEquals(binding.Method, method) || !ReferenceEquals(binding.Owner, searched))
        { Refused("original-method-owner"); return; }
        if (!StableDeclaredInterfaceReceiverWithSources(search, out TypeSig declared, out _, out _, out _))
        { Refused("declared-receiver"); return; }
        if (RetainedInterfacePhysicalAbi.Bind(_m, _fn, call, search, _p.Klass, _p.Helpers.KindAt, _p.Abi)
            is not { } physical)
        { Refused("physical-bind"); return; }
        if (!ReferenceEquals(physical.Method, method) ||
            !ReferenceEquals(physical.Binding.ReturnType, returned) ||
            !ReferenceEquals(physical.Binding.Owner, searched))
        { Refused("physical-original-identity"); return; }
        if (BooleanInvokerSignatureEpoch.Capture(_m, [searched, declared, returned]) is not { } signatures)
        { Refused("signature-epoch"); return; }
        if (!ExactRetainedInterfaceContext(binding, info))
        { Refused("method-info-context"); return; }
        if (call.Block is not { } block || !_position.TryGetValue(call, out int callAt))
        { Refused("producer-position"); return; }
        if (!_sem.TryGetValue(search.Receiver, out Sem? receiverMeaning) ||
            receiverMeaning is not SVal { Expr: HArg or HLocal } receiver)
        { Refused("materialized-receiver"); return; }
        if (A64Decoder.Decode(_m.Image.U32(call.Addr), call.Addr).Op != A64Op.Blr)
        { Refused("native-blr"); return; }

        // Identical input contract: observation never accepts an extra value or
        // materializes a deferred producer to make a refusal disappear.
        bool Inputs(out string stage)
        {
            if (!_position.TryGetValue(call, out int at) || at != callAt)
            { stage = "producer-position"; return false; }
            foreach (Node node in block.Nodes.Take(at))
                if (!node.Dead && node.Op == Op.Load &&
                    !ReferenceEquals(node, search.FunctionPointer) && !ReferenceEquals(node, info) &&
                    !UntakenSpeculativeStackInput(call, node, abi))
                { stage = "join-load:" + node.Id; return false; }
            foreach (Node value in call.In)
                if (!ReferenceEquals(value, search.FunctionPointer) &&
                    !ReferenceEquals(value, search.Receiver) && !ReferenceEquals(value, info) &&
                    !RetainedSnapshot(value, []) && !UntakenSpeculativeStackInput(call, value, abi))
                { stage = "unretained-input:" + value.Id; return false; }
            stage = "accepted"; return true;
        }
        bool Abi(MethodAbi value) =>
            binding.MatchesAbi(method, value) &&
            TypedInterfaceFloatingSnapshot.IntegerInterfaceAbi(method, value, binding) &&
            value.Return == ReturnKind.Integer && value.ReturnSize == 8 &&
            value.ReturnCount == 1 && !value.ReturnIsDouble &&
            ReferenceEquals(value.ReturnType, returned) && value.Params.Count == 2 &&
            value.Params[0].Role == ParamRole.This && value.Params[0].Position == 0 &&
            value.Params[1].Role == ParamRole.MethodInfo && value.Params[1].Position == 1;
        bool IndependentAbi()
        {
            var layouts = new LayoutCalculator(_m);
            CallingConvention convention = CallingConvention.Of(_m, layouts);
            return Abi(convention.For(method, binding.ClassArguments, []));
        }
        if (!Abi(abi)) { Refused("original-abi"); return; }
        if (!IndependentAbi()) { Refused("independent-abi"); return; }
        if (!Inputs(out string inputStage)) { Refused(inputStage); return; }

        var image = _m.Image;
        ulong address = call.Addr;
        uint word = image.U32(address);
        HExpr receiverExpression = receiver.Expr;
        TypeSig? receiverAnnotation = receiverExpression.Type;
        HVar? receiverVariable = (receiverExpression as HLocal)?.Variable;
        TypeSig? receiverVariableType = receiverVariable?.Type;
        int receiverIndex = (receiverExpression as HArg)?.Index ?? int.MinValue;
        AbiParam[] parameters = [.. abi.Params];
        bool Current()
        {
            if (!ReferenceEquals(_m.Image, image) || call.Addr != address || image.U32(address) != word ||
                A64Decoder.Decode(word, address).Op != A64Op.Blr)
                return Refused("current/native");
            if (!ReferenceEquals(call.Block, block) || !_cfg.Dominates(search.Start, block))
                return Refused("current/producer-block");
            if (!physical.Current(_fn)) return Refused("current/physical");
            if (!binding.Unchanged() || !signatures.Unchanged()) return Refused("current/metadata");
            if (!Abi(abi) || !abi.Params.SequenceEqual(parameters) || !IndependentAbi())
                return Refused("current/abi");
            if (!StableDeclaredInterfaceReceiverWithSources(search, out TypeSig now, out _, out _, out _) ||
                !ReferenceEquals(now, declared)) return Refused("current/declared-receiver");
            if (!_sem.TryGetValue(search.Receiver, out Sem? currentMeaning) ||
                !ReferenceEquals(currentMeaning, receiverMeaning) ||
                !ReferenceEquals(receiver.Expr, receiverExpression) ||
                !ReferenceEquals(receiverExpression.Type, receiverAnnotation))
                return Refused("current/receiver-expression");
            if (receiverVariable == null
                ? receiverExpression is not HArg argument || argument.Index != receiverIndex
                : receiverExpression is not HLocal local || !ReferenceEquals(local.Variable, receiverVariable) ||
                  !ReferenceEquals(receiverVariable.Type, receiverVariableType) || receiverVariable.AddressTaken)
                return Refused("current/receiver-declaration");
            if (!ExactRetainedInterfaceContext(binding, info)) return Refused("current/method-info-context");
            return Inputs(out string stage) || Refused("current/" + stage);
        }
        if (Current())
        {
            _declaredInterfacePrimaries[call] = new(call, returned, Current);
            TraceDeclaredInterfacePrimary(call, method, abi, "remember/accepted");
        }
    }

    private DeclaredInterfacePrimaryInput? PlanDeclaredInterfacePrimaryInput(Node call, MethodDef method,
        MethodAbi abi, HCall invocation)
    {
        DeclaredInterfacePrimaryInput? Refused(string stage)
        { TraceDeclaredInterfacePrimary(call, method, abi, "plan/" + stage, invocation); return null; }
        // Same exact reference x0 / hidden x1 contract; no new type inference.
        if (method.IsStatic == false || method.Parameters is not [var parameter])
            return Refused("static-one-parameter");
        if (call.In is not [var primary, var secondary] ||
            call.Aux is not CallInfo { Indirect: false, Slots.Count: 2 } info ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            info.Slots[1] != new ArgSlot(ArgSlotKind.IntReg, 1))
            return Refused("exact-call-inputs");
        if (abi.Params.Count != 2 || abi.Params[0] is not { Role: ParamRole.Argument,
                ArgumentIndex: 0, Pass: PassKind.Integer, Position: 0, Size: 8, Count: 1, IsDouble: false } ||
            abi.Params[1] is not { Role: ParamRole.MethodInfo, Pass: PassKind.Integer,
                Position: 1, Size: 8, Count: 1, IsDouble: false } ||
            !ReferenceEquals(abi.Params[0].Type, parameter.Type))
            return Refused("original-consumer-abi");
        if (invocation.This != null || invocation.Arguments is not [HLocal argument])
            return Refused("materialized-consumer-argument");
        if (primary is not { Dead: false, Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn,
                In.Length: 1, Block: { } producerBlock } ||
            secondary is not { Dead: false, Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn2,
                In.Length: 1 } || !ReferenceEquals(primary.In[0], secondary.In[0]))
            return Refused("same-producer-lanes");
        if (!_declaredInterfacePrimaries.TryGetValue(primary.In[0], out var pending))
            return Refused("producer-not-remembered:" + primary.In[0].Id);
        if (!ReferenceEquals(parameter.Type, pending.Returned)) return Refused("original-return-identity");
        if (!pending.Current()) return Refused("producer-proof-stale");
        if (!_sem.TryGetValue(primary, out Sem? meaning) || meaning is not SVal { Expr: HLocal captured } ||
            !ReferenceEquals(captured.Variable, argument.Variable))
            return Refused("primary-semantic-local");
        if (argument.Variable.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I8 } rawType ||
            argument.Type != null && !ReferenceEquals(argument.Type, rawType) ||
            captured.Type != null && !ReferenceEquals(captured.Type, rawType))
            return Refused("raw-authoritative-type");
        if (argument.Variable.AddressTaken || !_h.Locals.Contains(argument.Variable) ||
            _phiVar.Values.Contains(argument.Variable) || _lookedAt.ContainsKey(primary))
            return Refused("raw-storage");
        if (call.Block is not { } consumerBlock || !_cfg.Dominates(producerBlock, consumerBlock))
            return Refused("producer-dominance");
        Node producer = pending.Call;
        if (!ReferenceEquals(primary.Block, producer.Block) || !ReferenceEquals(secondary.Block, producer.Block) ||
            primary.Addr != producer.Addr || secondary.Addr != producer.Addr)
            return Refused("projection-position");

        bool DirectLanes()
        {
            Node[] projected = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
                .Where(n => !n.Dead && n.Op == Op.Proj && n.In.Length == 1 &&
                    ReferenceEquals(n.In[0], producer)).ToArray();
            if (projected.Length != 2 || !projected.Contains(primary) || !projected.Contains(secondary))
                return false;
            int at = producerBlock.Nodes.IndexOf(producer);
            if (at < 0) return false;
            Node[] window = producerBlock.Nodes.Skip(at + 1).TakeWhile(n => n.Op == Op.Proj).ToArray();
            if (!window.Contains(primary) || !window.Contains(secondary)) return false;
            int uses = 0;
            foreach (Node node in _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead))
            for (int i = 0; i < node.In.Length; i++)
                if (ReferenceEquals(node.In[i], secondary))
                {
                    if (!ReferenceEquals(node, call) || i != 1) return false;
                    uses++;
                }
            return uses == 1;
        }
        HVar variable = argument.Variable;
        bool UniqueRawWrite()
        {
            int writes = 0; bool escaped = false;
            foreach (HBlock block in _h.Blocks)
            foreach (HStmt statement in block.Statements)
            {
                if (statement is HAssign { Target: HLocal target } assign &&
                    ReferenceEquals(target.Variable, variable))
                {
                    if (assign.Address != producer.Addr || target.Type != null && !ReferenceEquals(target.Type, rawType) ||
                        assign.Value.Type != null && !ReferenceEquals(assign.Value.Type, rawType)) return false;
                    writes++;
                }
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HAddressOf { Target: HLocal local } && ReferenceEquals(local.Variable, variable))
                        escaped = true;
                });
            }
            return writes == 1 && !escaped;
        }
        if (!DirectLanes()) return Refused("live-lane-uses");
        if (!UniqueRawWrite()) return Refused("unique-raw-write");
        TypeSig? annotation = argument.Type, capturedAnnotation = captured.Type;
        string hir = HirPrinter.Canonical(_h);
        bool Current() => pending.Current() && DirectLanes() && UniqueRawWrite() &&
            ReferenceEquals(parameter.Type, pending.Returned) &&
            ReferenceEquals(argument.Variable, variable) && ReferenceEquals(captured.Variable, variable) &&
            ReferenceEquals(variable.Type, rawType) && !variable.AddressTaken && _h.Locals.Contains(variable) &&
            ReferenceEquals(argument.Type, annotation) && ReferenceEquals(captured.Type, capturedAnnotation) &&
            _sem.TryGetValue(primary, out Sem? current) && ReferenceEquals(current, meaning) &&
            ReferenceEquals(((SVal)current!).Expr, captured) &&
            HirPrinter.Canonical(_h) == hir;
        if (!Current()) return Refused("captured-evidence-stale");
        TraceDeclaredInterfacePrimary(call, method, abi, "plan/accepted", invocation);
        return new(argument, pending.Returned, Current);
    }
}
