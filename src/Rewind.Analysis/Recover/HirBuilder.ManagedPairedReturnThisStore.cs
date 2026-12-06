using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using PairProof = Rewind.Analysis.Recover.ManagedPairedReturnStoreBarrierProof;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private PairProof.ThisFieldWitness? _managedPairedReturnThisField;

    private bool CanElideManagedPairedReturnThisStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        _managedPairedReturnThisField = null;
        if (_ptr != 8 || _header != 16 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
            !_building || _peeking != 0 || address == null || !ReferenceEquals(_node, call) ||
            call.Block is not { } native || !ReferenceEquals(_block, native) ||
            !_hblock.TryGetValue(native, out HBlock? hir) || !ReferenceEquals(hir, _cur) ||
            _cur.Statements.LastOrDefault() is not HAssign last) return false;
        if (last.Target is not HField { Object: HField { Object: HArg { Index: -1, Type.IsValueType: true } owner } target } ||
            target.Type is not { } aggregate ||
            !PairedAggregateLayout(aggregate, out FieldSlot reference, out FieldSlot payload)) return false;
        bool Refuse(string gate)
        { ObserveManagedJoinReferenceStore("paired-this-" + gate, call, last); return false; }
        ObserveManagedJoinReferenceStore("paired-this-candidate", call, last);
        if (call.Aux is not CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false } marker ||
            _p.Helpers.At(marker.Target) is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true,
                IntArgs: 1, FloatArgs: 0, NoReturn: false, ReturnsValue: false } markerHelper)
            return Refuse("helper-contract");
        ulong markerTarget = marker.Target;
        bool MarkerBound() => ReferenceEquals(call.Aux, marker) && marker.Target == markerTarget &&
            ReferenceEquals(_p.Helpers.At(markerTarget), markerHelper) &&
            markerHelper is { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true,
                IntArgs: 1, FloatArgs: 0, NoReturn: false, ReturnsValue: false };
        if (!PairProof.FindStores(call, out Node? lowStore, out Node? highStore) || lowStore == null || highStore == null)
            return Refuse("native-stores");
        Node low = lowStore.In[1], high = highStore.In[1];
        if (!_pairedAggregateResults.TryGetValue((low, high), out PairedAggregateResult? result) ||
            !ReferenceEquals(result.Block, hir) || result.Type != aggregate ||
            result.Assignment.Value is not HCall invocation ||
            !_h.Locals.Contains(result.Value) || _frameVars.Values.Contains(result.Value) ||
            !ChosenCalls.TryGetValue(result.Call, out var chosen) || chosen.Shift != 0 ||
            !ReferenceEquals(chosen.Method, invocation.Method)) return Refuse("paired-source");
        if (!_fn.Params.TryGetValue(0, out Node? receiver) ||
            !_sem.TryGetValue(receiver, out Sem? receiverSemantic) ||
            receiverSemantic is not SRef { Location: HArg { Index: -1 } original } byref ||
            !ReferenceEquals(original, owner) || !ReferenceEquals(byref.Type, owner.Type))
            return Refuse("byref-receiver");
        if (!_sem.TryGetValue(low, out Sem? lowSemantic) || lowSemantic is not SParts lowParts ||
            !_sem.TryGetValue(high, out Sem? highSemantic) || highSemantic is not SParts highParts ||
            !Parts(lowParts, reference, false) || !Parts(highParts, payload, true)) return Refuse("paired-semantics");
        bool Parts(SParts parts, FieldSlot slot, bool token) => parts.Size == 8 && parts.Parts.Count == 1 &&
            parts.Parts[0].Offset == 0 && parts.Parts[0].Size == slot.Size &&
            PairedFieldRead(parts.Parts[0].Value, token)?.Object is HLocal local &&
            ReferenceEquals(local.Variable, result.Value) && local.Type == aggregate &&
            PairFieldCopy(parts.Parts[0].Value, slot, local, token);
        Part lowPart = lowParts.Parts[0], highPart = highParts.Parts[0];
        if (!ObjectAggregateSourceMethod(result.Call, invocation, chosen.Abi, out Func<bool> methodBound))
            return Refuse("selected-method");
        if (_cur.Statements.Count < 3 || _cur.Statements[^2] is not HAssign first) return Refuse("retained-writes");
        HAssign[] writes = [first, last];
        PairProof.ThisAddressSnapshot? addressSnapshot = null;
        Func<bool> addressBound = () => true;
        int beforeWrites = _cur.Statements.Count - 3;
        if (!ReferenceEquals(_cur.Statements[beforeWrites], result.Assignment))
        {
            if (beforeWrites == 0 || !ReferenceEquals(_cur.Statements[beforeWrites - 1], result.Assignment) ||
                _cur.Statements[beforeWrites] is not HAssign { Target: HLocal targetLocal } addressAssignment ||
                !_materialize.Contains(address) || !_sem.TryGetValue(address, out Sem? addressMeaning) ||
                addressMeaning is not SVal { Expr: HLocal addressLocal } addressValue ||
                !ReferenceEquals(targetLocal.Variable, addressLocal.Variable)) return Refuse("address-materialization-binding");
            HVar variable = addressLocal.Variable;
            addressSnapshot = new(address, addressAssignment, variable);
            addressBound = () => _materialize.Contains(address) &&
                _sem.TryGetValue(address, out Sem? currentMeaning) && ReferenceEquals(currentMeaning, addressMeaning) &&
                ReferenceEquals(addressValue.Expr, addressLocal) && ReferenceEquals(addressLocal.Variable, variable) &&
                ReferenceEquals(addressLocal.Type, variable.Type) && _h.Locals.Contains(variable) &&
                !_phiVar.Values.Contains(variable) && !_frameVars.Values.Contains(variable);
        }
        bool Bound() =>
            MarkerBound() && addressBound() &&
            _hblock.TryGetValue(native, out HBlock? current) && ReferenceEquals(current, hir) && ReferenceEquals(_cur, hir) &&
            _pairedAggregateResults.TryGetValue((low, high), out var retained) && ReferenceEquals(retained, result) &&
            _h.Locals.Contains(result.Value) && !_frameVars.Values.Contains(result.Value) &&
            _sem.TryGetValue(receiver, out Sem? boundReceiver) && ReferenceEquals(boundReceiver, receiverSemantic) &&
            ReferenceEquals(byref.Location, original) && ReferenceEquals(original, owner) &&
            ReferenceEquals(byref.Type, owner.Type) &&
            _sem.TryGetValue(low, out Sem? lo) && ReferenceEquals(lo, lowSemantic) &&
            _sem.TryGetValue(high, out Sem? hi) && ReferenceEquals(hi, highSemantic) &&
            Parts(lowParts, reference, false) && Parts(highParts, payload, true) &&
            lowParts.Parts[0] == lowPart && highParts.Parts[0] == highPart &&
            ChosenCalls.TryGetValue(result.Call, out var selected) &&
            ReferenceEquals(selected.Method, chosen.Method) && ReferenceEquals(selected.Abi, chosen.Abi) &&
            selected.Shift == 0 && methodBound();
        var evidence = new PairProof.ThisFieldEvidence(result.Call, result.Assignment, invocation, result.Value,
            result.Type, chosen.Abi, lowStore, highStore, writes, target, owner, receiver, _method, _abi,
            _fn, _h, hir, _m, _p.Layouts, addressSnapshot, Bound);
        var proof = PairProof.RecordThisField(evidence, call, address, managedVoid, IsUsed, out string refusal);
        if (proof == null) return Refuse(refusal);
        _managedPairedReturnThisField = proof;
        ObserveManagedJoinReferenceStore("paired-this-captured", call, last);
        if (!proof.Current()) return Refuse("current");
        ObserveManagedJoinReferenceStore("paired-this-accepted", call, last);
        _h.Notes.Add($"paired result store into original value-this field: 0x{call.Addr:X}");
        return true;
    }
}
