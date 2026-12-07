using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, AggregateTailWordProof.Evidence> _aggregateTailWords = [];
    private readonly Dictionary<Node, Sem> _aggregateTailValues = [];
    private readonly HashSet<Node> _aggregateTailLows = [];

    private void PlanAggregateTailWords()
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64)) return;
        foreach (Node word in _fn.Blocks.SelectMany(block => block.Nodes))
        {
            if (!AggregateTailWordProof.Shape(word, out Node mask, out _) ||
                !_uses.TryGetValue(mask, out var users) || users.Count != 1 ||
                !ReferenceEquals(users[0], word)) continue;
            if (AggregateTailWordProof.Prove(_fn, word, ExactAggregateTailArgument) is { } proof)
            {
                _aggregateTailWords[word] = proof;
                _materialize.Add(word); // capture at the native OR, even with one caller use
                if (proof.Low.Op is Op.Load or Op.Proj)
                {
                    _aggregateTailLows.Add(proof.Low);
                    _materialize.Add(proof.Low);
                }
            }
        }
    }

    // Exactly the second GPR of a unique, ordinary managed method's closed 12-byte
    // value argument. All three four-byte fields are real data; bytes 12..15 are
    // outside the argument, rather than padding inside a 16-byte managed value.
    private bool ExactAggregateTailArgument(Node call, int input)
    {
        if (call is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false, Target: > 0 } info } ||
            input < 0 || input >= call.In.Length || info.Slots.Count != call.In.Length ||
            info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots[input] is not { Kind: ArgSlotKind.IntReg, Index: >= 1 and < 8 } slot) return false;
        CallTarget target = _p.Resolve(info.Target);
        if (target.Forwarded || target.Helper != null || target.Insts.Count != 0 ||
            target.Methods.Count != 1) return false;
        MethodDef method = target.Methods[0];
        if (method.Address != info.Target || method.GenericParameters.Length != 0 ||
            method.DeclaringType.IsGenericDefinition) return false;
        MethodAbi abi = _p.Abi.For(method, [], []);
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer) return false;
        AbiParam[] matches = abi.Params.Where(parameter => parameter.Role == ParamRole.Argument &&
            parameter.Pass == PassKind.IntegerPair && parameter.Count == 2 && !parameter.IsDouble &&
            parameter.Size == 12 && parameter.Position == slot.Index - 1).ToArray();
        if (matches.Length != 1) return false;
        AbiParam argument = matches[0];
        if (argument.ArgumentIndex < 0 || argument.ArgumentIndex >= method.Parameters.Length ||
            argument.Type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false,
                IsGenericDefinition: false } definition } type ||
            type.ContainsGenericParameter || !ReferenceEquals(type, definition.Sig) ||
            method.Parameters[argument.ArgumentIndex].Type.Key != type.Key ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size != 12 || layout.DataSize != 12 || layout.Align != 4 ||
            layout.Fields.Length != 3 || definition.Fields.Count(field => !field.IsStatic) != 3) return false;
        FieldSlot[] fields = layout.Fields.OrderBy(field => field.Offset).ToArray();
        for (int i = 0; i < fields.Length; i++)
        {
            FieldSlot field = fields[i];
            if (field.Offset != 4 * i || field.Size != 4 || field.Field.IsStatic ||
                !ReferenceEquals(field.Field.DeclaringType, definition) ||
                !definition.Fields.Contains(field.Field) || field.Offset != field.Field.Offset - 16 ||
                field.Type.Key != field.Field.Type.Key || !AggregateTailScalar(field.Type) ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true, Size: 4 }) return false;
        }
        return fields.Select(field => field.Field).Distinct().Count() == 3;
    }

    private static bool AggregateTailScalar(TypeSig? type) => type switch
    {
        PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } => true,
        TypeDefSig { Definition: { IsEnum: true, IsGenericDefinition: false,
            EnumUnderlyingType: PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } } } => true,
        _ => false,
    };

    private bool TryCaptureAggregateTailLow(Node node)
    {
        if (!_building || _peeking != 0 || !ReferenceEquals(_node, node) ||
            !ReferenceEquals(_block, node.Block) || !_aggregateTailLows.Contains(node) ||
            node is not { Op: Op.Load, Type: VT.I32, Dead: false, Aux: null, Addr: > 0, In.Length: 1 } ||
            !_hblock.TryGetValue(_block, out HBlock? current) || !ReferenceEquals(current, _cur) ||
            !_sem.TryGetValue(node, out Sem? cached) ||
            cached is not SVal { Expr: HField read } || !AggregateTailScalar(read.Type))
            return false;
        // A signature peek can cache a field expression before the ordinary
        // Materialize cache gate. Capture only this planned I32 load, at its actual
        // native node, so the later OR never performs a delayed memory read.
        HVar snapshot = Temp(read.Type, VT.I32);
        var local = new HLocal(snapshot) { Type = snapshot.Type };
        Emit(new HAssign(local, read), node.Addr);
        _fieldTemps[snapshot] = read;
        _sem[node] = new SVal(local);
        Release(node);
        return true;
    }

    private bool TryAggregateTailWord(Node word, out Sem result)
    {
        result = SJunk.Instance;
        if (!_building || _peeking != 0) return false;
        if (_aggregateTailValues.TryGetValue(word, out Sem? captured))
        {
            result = captured;
            return true;
        }
        // The first capture belongs to the original OR node, never an arbitrary
        // later Eval caller with only its Address property set to the old PC.
        if (!ReferenceEquals(_node, word) || !ReferenceEquals(_block, word.Block) ||
            !_hblock.TryGetValue(_block, out HBlock? currentBlock) || !ReferenceEquals(currentBlock, _cur) ||
            !_aggregateTailWords.TryGetValue(word, out var proof) || _materialize.Contains(proof.HighMask) ||
            AggregateTailWordProof.Prove(_fn, word, ExactAggregateTailArgument) is not { } current ||
            !ReferenceEquals(current.Low, proof.Low) || !ReferenceEquals(current.HighMask, proof.HighMask) ||
            !current.CapturedSources.ToHashSet().SetEquals(proof.CapturedSources) ||
            !current.TailCalls.ToHashSet().SetEquals(proof.TailCalls) ||
            proof.CapturedSources.Any(source => !RetainedAggregateTailSource(source))) return false;

        HLocal? loaded = null;
        if (proof.Low.Op is Op.Load or Op.Proj)
        {
            loaded = AggregateTailSnapshot(proof.Low);
            if (loaded == null) return false;
        }
        else if (proof.Low.Op is not (Op.Const or Op.Param))
            return false;
        // Release actual low-input diagnostics even if the whole word was only
        // peeked before. No field, pointer dereference or call is evaluated here.
        HExpr low = Value(proof.Low);
        if (!AggregateTailScalar(low.Type) || low is not (HConst or HArg or HLocal) ||
            loaded != null && (low is not HLocal held || !ReferenceEquals(held.Variable, loaded.Variable)))
            return false;
        HVar snapshot = Temp(low.Type, VT.I32);
        HExpr saved = new HLocal(snapshot) { Type = snapshot.Type };
        Emit(new HAssign(saved, low), word.Addr);
        result = new SParts([new Part(0, 4, saved)], 8);
        _aggregateTailValues[word] = result;
        _sem[word] = result;
        // Earlier signature/frame peeks may have looked at the old whole word.
        // Its high-bit dependencies are obsolete; Value(low) above releases the
        // actual low producers, and independent source effects remain retained.
        _heldProblems.Remove(word);
        _heldUnder.Remove(word);
        _heldPhiReads.Remove(word);
        return true;
    }

    private HLocal? AggregateTailSnapshot(Node source)
    {
        if (source is not { Op: Op.Load or Op.Proj, Dead: false, Aux: null, Addr: > 0,
                In.Length: 1, Block: { } nativeSource } ||
            !nativeSource.Nodes.Contains(source) || !_cfg.IsReachable(nativeSource) ||
            !_hblock.TryGetValue(nativeSource, out HBlock? sourceBlock) ||
            !_sem.TryGetValue(source, out Sem? semantic)) return null;
        if (semantic is SNewObject fresh)
            return AggregateTailAllocationSnapshot(source, nativeSource, sourceBlock, fresh);
        if (semantic is not SVal { Expr: HLocal local } ||
            local.Variable.AddressTaken || local.Type?.Key != local.Variable.Type.Key) return null;
        HExpr? originalRead = null;
        if (source.Op == Op.Load)
        {
            if (!_fieldTemps.TryGetValue(local.Variable, out HField? field)) return null;
            originalRead = field;
        }
        else if (source.In[0] is not { Op: Op.Call, Dead: false, Block: { } producerBlock } producer ||
            !ReferenceEquals(producerBlock, nativeSource) || !nativeSource.Nodes.Contains(producer) ||
            producer.Addr != source.Addr)
            return null;

        int definitions = 0;
        bool exactDefinition = false;
        foreach (HBlock block in _h.Blocks)
        foreach (HStmt statement in block.Statements)
            if (statement is HAssign { Target: HLocal target } assignment &&
                ReferenceEquals(target.Variable, local.Variable))
            {
                definitions++;
                exactDefinition |= ReferenceEquals(block, sourceBlock) && assignment.Address == source.Addr &&
                    (originalRead != null ? ReferenceEquals(assignment.Value, originalRead) :
                        assignment.Value is HCall invocation && invocation.Type?.Key == local.Variable.Type.Key);
            }
        return definitions == 1 && exactDefinition ? local : null;
    }

    private bool RetainedAggregateTailSource(Node source)
    {
        if (AggregateTailSnapshot(source) is not { } local) return false;
        foreach (HBlock block in _h.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            Block? native = _hblock.FirstOrDefault(pair => ReferenceEquals(pair.Value, block)).Key;
            if (native == null || !_cfg.IsReachable(native)) continue;
            // A bare branch is not an effect root: later control-flow cleanup can
            // merge its successors. A real non-pure managed call keeps this exact
            // producer and its possible exception/effect alive.
            bool nativeCallUsesSource = native.Nodes.Any(node =>
                node is { Op: Op.Call or Op.TailCall, Dead: false } &&
                node.Addr == statement.Address && node.In.Any(input => ReferenceEquals(input, source)));
            if (!nativeCallUsesSource) continue;
            bool independentlyRead = false;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HCall call && !IsPure(call) &&
                    (SameLocal(call.This) || call.Arguments.Any(SameLocal)))
                    independentlyRead = true;
            });
            if (independentlyRead) return true;
        }
        return false;

        bool SameLocal(HExpr? expression) => expression is HLocal held &&
            ReferenceEquals(held.Variable, local.Variable) &&
            held.Type?.Key == local.Variable.Type.Key;
    }
}
