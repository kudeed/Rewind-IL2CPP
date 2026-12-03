using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<(ulong Address, int Register), bool> _unusedNativeReceivers = [];
    private readonly HashSet<(ulong Address, int Register)> _provingUnusedNativeReceivers = [];

    private bool NativeReceiverUnused(MethodDef method, MethodAbi abi)
    {
        // This recovery is confined to the ABI/image form for which the raw-read proof is exercised.
        if (_m.Image.Arch != CpuArch.Arm64 || _m.Image.Format != ImageFormat.Elf ||
            !abi.Known || abi.This is not { Pass: PassKind.Integer, Position: var position }) return false;
        int slot = _fn.Regs.IntRegisterOf(position);
        if (slot < 0 || slot >= _fn.Regs.IntArgs.Length) return false;
        int register = _fn.Regs.IntArgs[slot];
        return NativeEntryRegisterUnused(method, abi, register);
    }

    private bool NativeEntryRegisterUnused(MethodDef method, MethodAbi abi, int register)
    {
        if (_m.Image is not ElfImage { Arch: CpuArch.Arm64 } || !abi.Known ||
            register is < 0 or > 7) return false;
        var key = (method.Address, register);
        if (_unusedNativeReceivers.TryGetValue(key, out bool unused)) return unused;
        // A cycle is not evidence of an unused receiver. Bound the direct-call proof chain as well as
        // each complete raw body, and cache only a result after its dependencies have been resolved.
        if (_provingUnusedNativeReceivers.Count >= 8 || !_provingUnusedNativeReceivers.Add(key)) return false;
        try
        {
            FunctionRange? range = _p.RangeOf(method.Address);
            ItaniumExceptionTable? table = _m.Image is ElfImage elf ? elf.ExceptionTableOf(method.Address) : null;
            // The raw managed lift may omit cleanup-only pads. An EH body therefore needs a separate
            // complete native proof, with every pad and both selector branches still present. This
            // changes no callee statements or exception scopes; only the unused incoming value is proved.
            unused = range.HasValue && (table is { HasLandingPads: true }
                ? NativeUnusedEntry.Accepts(_p, method.Address, register, abi, range.Value, table)
                : _m.Image is ElfImage plain && plain.TryGetLsdaFreeUnwindRange(method.Address, out FunctionRange native) &&
                  !native.Chained && native.Start == range.Value.Start && native.End == range.Value.End &&
                  UnusedReceiverProof.Accepts(_p.NewLifter().Lift(method.Address),
                    method.Address, register, abi, false, range, _m.Image, ForwardedReceiverUnused));
        }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
        {
            throw new InvalidDataException($"Native entry proof failed: method={method.FullName}; address=0x{method.Address:X}; register=x{register}", e);
        }
        finally
        {
            _provingUnusedNativeReceivers.Remove(key);
        }
        return _unusedNativeReceivers[key] = unused;
    }

    private bool ForwardedReceiverUnused(Node call, int input)
    {
        if (call.Op != Op.Call || call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Slots.Count != call.In.Length || (uint)input >= (uint)info.Slots.Count ||
            info.Slots[input] is not { Kind: ArgSlotKind.IntReg } slot || call.In[input].Type != VT.I64)
            return false;
        CallTarget target = _p.Resolve(info.Target);
        if (target.Methods.Count != 1) return false;
        MethodDef method = target.Methods[0];
        if (info.Target != method.Address) return false;
        if (method.IsStatic)
        {
            // A no-argument static call can still capture stale x0 in the raw lift.
            // Its signature alone proves nothing about the original bytes: require the
            // same complete native entry/use graph, exact FDE and bounded recursion.
            if (slot.Index != 0 || info.Slots.Count(s => s.Kind == ArgSlotKind.IntReg && s.Index == 0) != 1 ||
                target.Helper != null || target.Forwarded || target.Insts.Count != 0 ||
                method.IsVirtual || method.IsAbstract || method.IsConstructor || method.Name == ".cctor" ||
                method.GenericParameters.Length != 0 || method.DeclaringType.GenericParameters.Length != 0 ||
                method.Parameters.Length != 0 || !UnusedReceiverProof.ClosedSignature(method.ReturnType))
                return false;
            MethodAbi staticAbi = _p.Abi.For(method, [], []);
            return NativeEntryRegisterUnused(method, staticAbi, 0);
        }
        if (!UnusedReceiverProof.ClosedTarget(target, method)) return false;
        MethodAbi abi = _p.Abi.For(method, [], []);
        if (!abi.Known || abi.This is not { Pass: PassKind.Integer, Size: 8, Count: 1, Position: var position, Type: { } type } ||
            !ReferenceEquals(type, method.DeclaringType.Sig)) return false;
        int register = _fn.Regs.IntRegisterOf(position);
        if (register < 0 || register >= _fn.Regs.IntArgs.Length || slot.Index != _fn.Regs.IntArgs[register] ||
            info.Slots.Count(s => s.Kind == ArgSlotKind.IntReg && s.Index == slot.Index) != 1) return false;
        // For instance forwarding, never exempt another argument, a hidden context, an unknown helper, an indirect target, or
        // a memory use. The callee's stores, control uses, EH and incomplete lifts retain the same vetoes.
        return NativeReceiverUnused(method, abi);
    }

    // Only a completed managed void call establishes this fact. An unbound projection can also
    // mean that its producer was not processed yet, or that a real native result was not recovered.
    private readonly HashSet<Node> _completedVoidCalls = [];

    private bool VoidCallScratchReceiver(Node value, Node consumer, Sem? meaning)
    {
        if (meaning is not SJunk || value is not { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In: [var producer] } ||
            !_completedVoidCalls.Contains(producer) || producer.Block == null || consumer.Block == null ||
            !_cfg.IsReachable(producer.Block) || !_cfg.IsReachable(consumer.Block)) return false;
        if (!ReferenceEquals(producer.Block, consumer.Block)) return _cfg.Dominates(producer.Block, consumer.Block);
        return _position.TryGetValue(producer, out int made) && _position.TryGetValue(consumer, out int used) && made < used;
    }

    /// <summary>
    /// A stale non-object in the this register is not the receiver of an instance method. For an exact,
    /// closed direct target, an unused entry register permits a receiver of that class or a closed subclass to
    /// stand in its place. The current managed this is such a value even when null, because the resulting
    /// HCall explicitly retains the native direct-call semantics. Existing checked receivers take priority.
    /// </summary>
    private bool RecoverUnusedReceiver(Node call, MethodDef method, MethodAbi abi, TypeSig[] classArgs,
        TypeSig[] methodArgs, out HExpr? receiver, out bool direct)
    {
        receiver = null;
        direct = false;
        if (classArgs.Length != 0 || methodArgs.Length != 0 ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || info.Target != method.Address ||
            info.Slots.Count != call.In.Length || info.Slots.Any(s => s.Kind == ArgSlotKind.CheckedReceiver) ||
            abi.This is not { Pass: PassKind.Integer, Type: { IsValueType: false } expected, Position: var position } ||
            !ReferenceEquals(expected, method.DeclaringType.Sig) ||
            !UnusedReceiverProof.ClosedTarget(_p.Resolve(info.Target), method)) return false;

        Node? old = IntAt(call, position);
        Sem? meaning = old == null ? null : Peek(old);
        HExpr? oldValue = meaning switch { SVal v => v.Expr, SHalf h => h.Whole, _ => null };
        TypeSig? actual = oldValue?.Type;
        // The compiler can leave a statics-initialization class pointer in the unused this register.
        // Accept only a normalized, exactly resolved metadata slot: a runtime header/heap load may throw
        // or have other observations and cannot be discarded merely because it also denotes a class.
        bool metadata = old is { Op: Op.SlotValue, Type: VT.I64 } && meaning is SKlass klass &&
            UnusedReceiverProof.ClosedSignature(klass.Type) &&
            _m.ResolveUsageSlot(old.UImm) is { Kind: UsageKind.TypeInfo, Type: { } slotType } &&
            ReferenceEquals(klass.Type, slotType);
        // Independently checked receivers and dominating type facts retain their original policy.
        if (old != null && CheckedClassHere(old) is { } checkedType && IsAssignable(checkedType, expected)) return false;
        // A successful type-test fact is distinct from a throwing cast guard. Keep the real object
        // when that fact dominates this exact call, even if its stored expression is still base-typed.
        if (old != null && ReferenceEquals(_node, call) && _block != null && ReferenceEquals(call.Block, _block) &&
            _position.TryGetValue(call, out int at) && (uint)at < (uint)_block.Nodes.Count &&
            ReferenceEquals(_block.Nodes[at], call) &&
            TestedType(old) is { Definition: { IsInterface: false, IsValueType: false } } tested &&
            UnusedReceiverProof.ClosedSignature(tested) && IsAssignable(tested, expected)) return false;
        // An unused physical receiver may carry a loop's scratch values, even when its chosen
        // phi local happened to be declared as this class. Check the complete receiver-only graph
        // before that apparent type makes it look like an ordinary managed object read.
        if (old != null && OwnReceiverHasClosedBase(expected) &&
            UnusedReceiverPhiCycle(old, call, method, abi) && NativeReceiverUnused(method, abi))
        {
            receiver = new HArg(-1) { Type = expected };
            direct = true;
            return true;
        }
        if (actual != null && (IsAssignable(actual, expected) || IsReferenceWrapper(actual)))
        {
            // A proved forwarding chain must keep its native direct calls internally as well. Only the
            // exact current this is eligible here, after checked-receiver precedence. Keep that original
            // expression; arbitrary typed objects, locals, wrappers and derived casts still use the old path.
            if (oldValue is HArg { Index: -1 } && ReferenceEquals(actual, expected) &&
                ReferenceEquals(_abi.This?.Type, expected) && OwnReceiverHasClosedBase(expected) &&
                NativeReceiverUnused(method, abi))
            {
                _ = Eval(old!);
                receiver = oldValue;
                direct = true;
                return true;
            }
            return false;
        }
        bool voidScratch = old != null && VoidCallScratchReceiver(old, call, meaning);
        if (actual == null && old is not null && old.Op != Op.Undef && !old.IsConstValue(0) && !metadata && !voidScratch) return false;

        bool unused = NativeReceiverUnused(method, abi);
        bool ownClass = OwnReceiverHasClosedBase(expected);
        // Atoms were already evaluated. A pending ordinary call/allocation can be retained explicitly.
        // Other deferred expressions (notably nullable field/pointer reads) are not silently discarded;
        // existing generic "pure" folding is too broad to guarantee their exceptional effects here.
        bool atom = oldValue is HConst or HArg or HLocal;
        bool effect = meaning is SVal && (oldValue is HCall or HIndirectCall or HNewObject or HNewArray) && !IsPure(oldValue);
        bool noValue = old == null || old.Op == Op.Undef || old.IsConstValue(0) || metadata || voidScratch;
        if (!unused || !ownClass || !(atom || effect || noValue))
        {
            // Failure to prove an unread native register cannot erase a statically incompatible reference.
            // Keep its typed expression for the ordinary receiver checks and their explicit gap witness.
            if (actual is TypeDefSig { Definition: { IsValueType: false, IsInterface: false, IsGenericDefinition: false } } &&
                expected is TypeDefSig { Definition: { IsValueType: false, IsInterface: false, IsGenericDefinition: false } } &&
                !IsAssignable(actual, expected) && !IsAssignable(expected, actual)) return false;
            Problem(UnkeptReceiver);
            receiver = new HConst(null, expected);
            return true;
        }

        // Even an HLocal can still hold deferred phi bookkeeping. Commit that read before replacing it;
        // Eval avoids manufacturing integer bits from a SHalf whose already-materialized whole is a struct.
        // A metadata/empty merge captured only as this by this already-proved call has no managed data
        // read to commit. Leave any earlier real phi reads intact; SettlePhis decides whether its copies stay.
        bool unreadMetadataPhi = old != null && atom && UnusedMetadataReceiverPhi(old, call, position);
        if (old != null && (atom || effect) && !unreadMetadataPhi) _ = Eval(old);
        // Keep a pending call/allocation before the managed arguments, exactly where evaluating the old
        // receiver would have executed it. Already materialized atoms need no extra evaluation statement.
        if (effect) Emit(new HEval(Value(old!)), call.Addr);
        // Widen the existing this to its proved base class. This needs no runtime cast or allocation,
        // and keeps the exact declaring type required by the direct-call proof's output contract.
        receiver = new HArg(-1) { Type = expected };
        direct = true;
        return true;
    }

    private bool UnusedMetadataReceiverPhi(Node phi, Node call, int position)
    {
        if (phi.Op != Op.Phi || phi.Type != VT.I64 || call.Aux is not CallInfo info ||
            info.Slots.Count != call.In.Length || !_uses.TryGetValue(phi, out List<Node>? uses) ||
            uses.Count == 0 || uses.Any(user => !ReferenceEquals(user, call))) return false;
        int register = _fn.Regs.IntRegisterOf(position);
        if (register < 0 || register >= _fn.Regs.IntArgs.Length) return false;
        int occurrences = 0;
        for (int i = 0; i < call.In.Length; i++)
            if (ReferenceEquals(call.In[i], phi))
            {
                if (info.Slots[i] is not { Kind: ArgSlotKind.IntReg } slot || slot.Index != _fn.Regs.IntArgs[register]) return false;
                occurrences++;
            }
        if (occurrences != 1) return false;

        bool metadata = false;
        int budget = 32;
        var open = new HashSet<Node>();
        bool EmptyOrMetadata(Node value)
        {
            if (--budget < 0 || value.Type != VT.I64) return false;
            if (value.Op == Op.Undef || value.IsConstValue(0)) return true;
            if (value.Op == Op.SlotValue && Peek(value) is SKlass klass &&
                UnusedReceiverProof.ClosedSignature(klass.Type) &&
                _m.ResolveUsageSlot(value.UImm) is { Kind: UsageKind.TypeInfo, Type: { } type } && ReferenceEquals(type, klass.Type))
            {
                metadata = true;
                return true;
            }
            if (value.Op != Op.Phi || value.Block == null || value.In.Length < 2 ||
                value.In.Length != value.Block.Preds.Count || !open.Add(value)) return false;
            bool result = value.In.All(EmptyOrMetadata);
            open.Remove(value);
            return result;
        }
        return EmptyOrMetadata(phi) && metadata;
    }

    private bool OwnReceiverHasClosedBase(TypeSig expected)
    {
        if (_method.IsStatic || _method.Name == ".ctor" || _method.GenericParameters.Length != 0 ||
            _l.ClassArguments.Length != 0 || _l.MethodArguments.Length != 0 ||
            !ReferenceEquals(_abi.This?.Type, _method.DeclaringType.Sig)) return false;
        if (ReferenceEquals(_abi.This?.Type, expected)) return true; // keep the existing exact-class case
        // Only nongeneric class definitions along the actual base chain establish this widening.
        // Interface compatibility, open substitutions and malformed cyclic chains do not suffice.
        var seen = new HashSet<TypeDef>();
        for (TypeSig? type = _abi.This?.Type; type is TypeDefSig named && seen.Count < 32; type = named.Definition.BaseType)
        {
            TypeDef definition = named.Definition;
            if (!seen.Add(definition) || definition.IsValueType || definition.IsInterface || definition.GenericParameters.Length != 0) return false;
            if (ReferenceEquals(type, expected)) return true;
        }
        return false;
    }
}
