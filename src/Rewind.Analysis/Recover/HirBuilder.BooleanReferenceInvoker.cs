using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record BooleanInvokerCandidate(BooleanReferenceInvokerCellProof.Input Input, SMethod Method,
        Node Receiver, HExpr Argument, TypeSig Declaring, TypeSig ArgumentType, Func<bool> Current);
    private sealed record BooleanInvokerPlan(BooleanInvokerCandidate Candidate, BooleanReferenceInvokerCellProof Proof,
        HVar Word, int Shift, Func<bool> CallerCurrent);
    private readonly Dictionary<Node, BooleanInvokerPlan> _booleanReferenceInvokers = [];

    private void PlanBooleanReferenceInvokers()
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_BOOLEAN_REFERENCE_INVOKERS") != null ||
            _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Version < MetaVersion.V29_0 ||
            !_abi.Known || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer || _abi.ReturnBuffer != null || _fn.TryRegions.Count != 0) return;
        var candidates = new List<BooleanInvokerCandidate>();
        foreach (Node call in _cfg.ReversePostOrder.SelectMany(b => b.Nodes))
        {
            // Structural prefilter first. No Eval/Peek/Decompose of a rejected
            // candidate or future node is permitted in this planning pass.
            if (call is not { Dead: false, Op: Op.Call, Type: VT.None, In.Length: 30, Addr: > 0, Block: { } block,
                    Aux: CallInfo { Target: 0, Indirect: true, NoReturn: false, Intrinsic: null } info } ||
                info.Slots.Count != 30 || IntAt(call, 3) is not { } table || IntAt(call, 4) is not { } result ||
                !BooleanInvokerStackOffset(table, out int tableAt) || tableAt is > -8 || (tableAt & 7) != 0 ||
                !BooleanInvokerStackOffset(result, out int resultAt) || resultAt >= 0 ||
                IntAt(call, 1) is not { } record || IntAt(call, 0) is not { } code ||
                !BooleanInvokerField(code, record, 0) || !BooleanInvokerField(call.In[0], record, 16) ||
                !_uses.TryGetValue(call.In[0], out List<Node>? targetUses) || targetUses.Any(user => !ReferenceEquals(user, call)) ||
                Enumerable.Range(0, call.In.Length).Any(i => ReferenceEquals(call.In[i], call.In[0]) && i is not (0 or 9)) ||
                ReferenceInvokerMethod(record) is not { } method ||
                !BooleanInvokerSignature(method, out TypeSig declaring, out TypeSig argumentType) ||
                IntAt(call, 2) is not { } receiver ||
                !BooleanInvokerReceiver(receiver, declaring, out Func<bool> receiverCurrent, out TypeSig[] receiverSignatures) ||
                BooleanInvokerArgumentStore(call, tableAt) is not { } store ||
                !BooleanInvokerParameter(store.In[1], argumentType, out HExpr argument, out Func<bool> argumentCurrent) ||
                ReferenceInvokerSnapshots(call, info) is not { } snapshots ||
                !BooleanInvokerNativeCall(call, code, call.In[0], out Func<bool> nativeCurrent)) continue;
            MethodDef definition = method.Method;
            int methodIndex = definition.Index; string name = definition.Name; uint token = definition.Token;
            ushort flags = definition.Flags, impl = definition.ImplFlags;
            TypeDef owner = definition.DeclaringType; TypeSig returned = definition.ReturnType;
            ParamDef[] parameters = definition.Parameters; ParamDef parameter = parameters[0];
            TypeSig parameterType = parameter.Type; int parameterPosition = parameter.Position;
            GenericParam[] ownerParameters = owner.GenericParameters;
            GenericParam[] ownerParameterValues = [.. ownerParameters];
            TypeSig[] classArguments = method.Inst?.ClassArguments ?? [];
            TypeSig[] classValues = [.. classArguments];
            TypeSig[] signatureRoots = new[] { parameterType, returned, owner.Sig, declaring, argumentType, _method.DeclaringType.Sig }
                .Concat(classArguments).Concat(receiverSignatures).Concat(_method.Parameters.Select(p => p.Type))
                .Concat(_abi.Params.Select(p => p.Type).OfType<TypeSig>()).ToArray();
            if (BooleanInvokerSignatureEpoch.Capture(_m, signatureRoots) is not { } signatureEpoch) continue;
            bool Current()
            {
                return signatureEpoch.Unchanged() && definition.Index == methodIndex && methodIndex >= 0 && methodIndex < _m.Methods.Length &&
                    ReferenceEquals(_m.Methods[methodIndex], definition) && definition.Name == name && definition.Token == token &&
                    definition.Flags == flags && definition.ImplFlags == impl && ReferenceEquals(definition.DeclaringType, owner) &&
                    ReferenceEquals(definition.ReturnType, returned) && ReferenceEquals(definition.Parameters, parameters) &&
                    parameters.Length == 1 && ReferenceEquals(parameters[0], parameter) &&
                    ReferenceEquals(parameter.Type, parameterType) && parameter.Position == parameterPosition &&
                    ReferenceEquals(owner.GenericParameters, ownerParameters) && ownerParameters.SequenceEqual(ownerParameterValues) &&
                    (method.Inst == null || ReferenceEquals(method.Inst.ClassArguments, classArguments) && classArguments.SequenceEqual(classValues)) &&
                    ReferenceInvokerMethod(record) is { } currentMethod && ReferenceEquals(currentMethod.Method, definition) &&
                    SameRuntimeMethod(currentMethod, definition, method.Inst) &&
                    BooleanInvokerSignature(method, out TypeSig currentOwner, out TypeSig currentArgument) &&
                    currentOwner.Key == declaring.Key && currentArgument.Key == argumentType.Key &&
                    receiverCurrent() && argumentCurrent() && nativeCurrent();
            }
            if (!Current()) continue;
            candidates.Add(new(new(call, table, result, store, store.In[1], snapshots), method,
                receiver, argument, declaring, argumentType, Current));
        }
        if (candidates.Count == 0 || BooleanReferenceInvokerCellProof.Capture(_fn,
                candidates.Select(c => c.Input).ToArray()) is not { } proof ||
            BooleanInvokerCallerBytes() is not { } callerCurrent) return;
        // No result-byte hint may replace an existing scalar word or typed object.
        // PlanRawCells already represents the original mixed-width accesses by one
        // I64 local, including the two disjoint bytes in RemoveLink's shared word.
        foreach (BooleanReferenceInvokerCellProof.Cell cell in proof.Cells)
            if (!_rawCells.TryGetValue(cell.WordOffset, out int width) || width != 8 ||
                _frameTypes.Any(p => !_p.Layouts.SizeOf(p.Value).Known || p.Key < cell.WordOffset + 8 &&
                    cell.WordOffset < p.Key + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size)) ||
                _frameVars.Any(p => p.Key.Offset == cell.WordOffset &&
                    (!ReferenceEquals(p.Value.Type, _long) || p.Value.AddressTaken))) return;
        if (!proof.Unchanged(_fn) || candidates.Any(c => !c.Current())) return;
        foreach (BooleanReferenceInvokerCellProof.Cell cell in proof.Cells)
        {
            BooleanInvokerCandidate candidate = candidates.Single(c => ReferenceEquals(c.Input, cell.Input));
            HVar word = FrameVar(cell.WordOffset, _long);
            _booleanReferenceInvokers.Add(candidate.Input.Call, new(candidate, proof, word,
                (cell.ResultOffset - cell.WordOffset) * 8, callerCurrent));
            // This target has no use outside this call's target/r8 captures. A
            // successful typed invocation does not need to read its native code
            // pointer. If emission later refuses, the ordinary fallback still
            // evaluates the original, unwhitelisted Load and retains diagnostics.
            _materialize.Remove(candidate.Input.Call.In[0]);
            if (candidate.Receiver.Op == Op.Load) _materialize.Add(candidate.Receiver);
            // Keep the original table store. Ordinary cleanup may remove its dead
            // managed temporary only after this call was emitted successfully.
            foreach (Node snapshot in candidate.Input.Snapshots) _materialize.Remove(snapshot);
        }
    }

    private bool BooleanInvokerSignature(SMethod info, out TypeSig declaring, out TypeSig argument)
    {
        declaring = argument = _void;
        MethodDef method = info.Method; TypeDef owner = method.DeclaringType;
        if (method.Index < 0 || method.Index >= _m.Methods.Length || !ReferenceEquals(_m.Methods[method.Index], method) ||
            owner.Index < 0 || owner.Index >= _m.Types.Length || !ReferenceEquals(_m.Types[owner.Index], owner) ||
            !owner.Methods.Contains(method) || owner.IsValueType || owner.IsInterface || owner.IsByRefLike ||
            method.IsStatic || method.IsConstructor || method.IsAbstract || method.IsGenericDefinition ||
            method.IsVirtual && (method.Flags & MethodDef.Final) == 0 ||
            (method.Flags & 7) != 6 || (method.Flags & MethodDef.PInvokeImpl) != 0 || method.ImplFlags != 0 || method.AdjustorThunk != 0 ||
            method.Parameters.Length != 1 || method.Parameters[0].Position != 0 ||
            !ReferenceEquals(method.ReturnType, _bool) || info.Inst is { MethodArguments.Length: > 0 } ||
            info.Inst != null && !ReferenceEquals(info.Inst.Method, method) ||
            !Owned(method.Parameters[0].Type, 0)) return false;
        TypeSig[] arguments = info.Inst?.ClassArguments ?? [];
        if (arguments.Length != owner.GenericParameters.Length || arguments.Any(a => !MetadataFieldType(a))) return false;
        declaring = arguments.Length == 0 ? owner.Sig : _m.Sigs.GenericInst(owner, arguments);
        argument = _m.Sigs.Substitute(method.Parameters[0].Type, arguments, []);
        return DefiniteInvokerReference(declaring) && DefiniteInvokerReference(argument) &&
            Nameable(declaring) && Nameable(argument) && _p.Layouts.SizeOf(argument) is { Known: true, Size: 8 } &&
            _p.Layouts.SizeOf(_bool) is { Known: true, Size: 1 };
        bool Owned(TypeSig type, int depth) => depth <= 16 && (type switch
        {
            GenericParamSig variable => !variable.Parameter.IsMethodParameter && variable.Parameter.OwnerMethod == null &&
                ReferenceEquals(variable.Parameter.OwnerType, owner) && variable.Parameter.Position >= 0 &&
                variable.Parameter.Position < owner.GenericParameters.Length &&
                ReferenceEquals(owner.GenericParameters[variable.Parameter.Position], variable.Parameter),
            GenericInstSig generic => generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
                generic.Arguments.All(a => Owned(a, depth + 1)),
            SzArraySig array => Owned(array.ElementType, depth + 1),
            ArraySig array => Owned(array.ElementType, depth + 1),
            _ => !type.ContainsGenericParameter && type is not (ByRefSig or PointerSig),
        });
    }

    private bool BooleanInvokerField(Node load, Node record, int offset) =>
        load is { Dead: false, Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null, Addr: > 0, Block: { } block } &&
        _fn.Blocks.Contains(block) && block.Nodes.Contains(load) &&
        ReferenceInvokerOffset(load.In[0], out Node basis, out long found) && found == offset && ReferenceEquals(basis, record);

    private bool BooleanInvokerStackOffset(Node node, out int offset)
    {
        offset = 0;
        if (!ReferenceInvokerOffset(node, out Node basis, out long at) || at is < -1048576 or > -1 ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) || !ReferenceEquals(basis, sp)) return false;
        offset = (int)at; return true;
    }

    private Node? BooleanInvokerArgumentStore(Node call, int tableAt)
    {
        List<Node> nodes = call.Block!.Nodes;
        for (int i = nodes.IndexOf(call) - 1; i >= 0; i--)
        {
            Node node = nodes[i];
            if (node.Dead) continue;
            if (node.Op is Op.Call or Op.TailCall || node.IsTerminator) return null;
            if (node.Op != Op.Store) continue;
            if (node.In.Length != 2 || !BooleanInvokerStackOffset(node.In[0], out int at)) return null;
            int size = node.In[1].Type.Bytes();
            if (at < tableAt + 8 && tableAt < at + size)
                return at == tableAt && size == 8 && node.Aux == null ? node : null;
        }
        return null;
    }

    private bool BooleanInvokerParameter(Node node, TypeSig expected, out HExpr expression, out Func<bool> current)
    {
        expression = null!; current = () => false;
        if (node is not { Dead: false, Op: Op.Param, Type: VT.I64, In.Length: 0, Aux: null } ||
            node.Imm is < 0 or > 7 || !_fn.Params.TryGetValue((int)node.Imm, out Node? original) || !ReferenceEquals(original, node) ||
            !_sem.TryGetValue(node, out Sem? cached) || cached is not SVal { Expr: HArg argument } ||
            MetadataDeclaredType(argument) is not { } actual || !DefiniteInvokerReference(actual) || actual.Key != expected.Key ||
            _abi.Params.SingleOrDefault(p => p.Position == node.Imm && p.Role is ParamRole.This or ParamRole.Argument) is not
                { Pass: PassKind.Integer, Count: 1, Size: 8 } abiParameter) return false;
        int index = argument.Index; TypeSig? annotation = argument.Type;
        expression = argument;
        current = () => _sem.TryGetValue(node, out Sem? value) && ReferenceEquals(value, cached) &&
            ReferenceEquals(((SVal)cached).Expr, argument) && argument.Index == index && ReferenceEquals(argument.Type, annotation) &&
            _abi.Params.Contains(abiParameter) && MetadataDeclaredType(argument)?.Key == expected.Key;
        return current();
    }

    private bool BooleanInvokerReceiver(Node receiver, TypeSig expected, out Func<bool> current, out TypeSig[] signatures)
    {
        current = () => false; signatures = [expected];
        if (BooleanInvokerParameter(receiver, expected, out HExpr parameterExpression, out current))
        { signatures = [expected, parameterExpression.Type!]; return true; }
        // The original Graph receiver is an immediate load from the exact field
        // address helper. Prove its metadata type without prematurely evaluating
        // that helper, the object, or its load; normal block emission preserves it.
        if (_m.Image.Format != ImageFormat.Elf || receiver is not { Dead: false, Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null, Addr: > 0 } ||
            receiver.In[0] is not { Dead: false, Op: Op.Proj, Type: VT.I64, In.Length: 1, Aux: null,
                Imm: CallResult.IntReturn } projection ||
            projection.In[0] is not { Dead: false, Op: Op.Call, In.Length: 2, Addr: > 0, Block: { } block,
                Aux: CallInfo { Indirect: false, NoReturn: false, Intrinsic: null } info } helperCall ||
            !ReferenceEquals(projection.Block, block) || !ReferenceEquals(receiver.Block, block) ||
            projection.Addr != helperCall.Addr || info.Slots.Count != 2 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || info.Slots[1] != new ArgSlot(ArgSlotKind.IntReg, 1) ||
            _p.Helpers.At(info.Target) is not { Kind: HelperKind.GetInstanceFieldDataPointer, IntArgs: 2, NoReturn: false,
                ReturnsValue: true, MetadataFieldCallerProof: true, MetadataFieldStoreWidth: 0 } helper ||
            helper.Arm64Clobbers != Arm64MetadataFieldHelperShape.AddressClobbers ||
            !Arm64ReceiverProof.ExactDirectTransfer(_m.Image, helperCall.Addr, info.Target, false) ||
            !DispatchReturnLanes(helperCall, ReturnKind.Integer) ||
            !_uses.TryGetValue(projection, out List<Node>? projectionUses) || projectionUses.Any(n => !ReferenceEquals(n, receiver)) ||
            _uses.TryGetValue(helperCall, out List<Node>? callUses) && callUses.Any(n => !ReferenceEquals(n, projection)) ||
            !MetadataFieldMemoryConsumer(helperCall, projection, expected) ||
            MetadataFieldInfo(helperCall.In[1]) is not { } fieldInfo) return false;
        FieldDef field = fieldInfo.Field;
        TypeSig owner = MetadataSelfType(fieldInfo.DeclaringType ?? field.DeclaringType.Sig);
        if (field.IsStatic || field.IsLiteral || owner.IsValueType ||
            owner.Definition is not { IsInterface: false, IsEnum: false, IsByRefLike: false } declaring ||
            !ReferenceEquals(declaring, field.DeclaringType) || !declaring.Fields.Contains(field) ||
            (declaring.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout || (declaring.Flags & 0x5000) != 0 ||
            !MetadataFieldType(owner) || !MetadataFieldNameable(owner) || !AccessorFolding.IsAccessible(field, _method) ||
            owner is not GenericInstSig && field.Offset < Arm64MetadataFieldHelperShape.HeaderSize ||
            !MetadataFieldContextType(field.Type, declaring.GenericParameters, []) ||
            _m.Sigs.Substitute(field.Type, (owner as GenericInstSig)?.Arguments ?? [], []).Key != expected.Key ||
            !BooleanInvokerParameter(helperCall.In[0], owner, out HExpr objectValue, out Func<bool> objectCurrent) ||
            !ProtectedFieldReceiver.Allows(field, _method, objectValue) ||
            BooleanInvokerNativeRegion(info.Target) is not { } codeCurrent) return false;
        FieldDef[] fields = declaring.Fields; TypeSig fieldType = field.Type; ushort attributes = field.Attrs;
        int fieldOffset = field.Offset, fieldIndex = field.Index; uint ownerFlags = declaring.Flags, fieldToken = field.Token;
        string fieldName = field.Name;
        signatures = [owner, fieldType, expected, objectValue.Type!];
        current = () => objectCurrent() && codeCurrent() && ReferenceEquals(_p.Helpers.At(info.Target), helper) &&
            ReferenceEquals(declaring.Fields, fields) && fields.Contains(field) && field.Offset == fieldOffset && field.Attrs == attributes &&
            field.Index == fieldIndex && field.Token == fieldToken && field.Name == fieldName && ReferenceEquals(field.DeclaringType, declaring) &&
            ReferenceEquals(field.Type, fieldType) && declaring.Flags == ownerFlags &&
            MetadataFieldInfo(helperCall.In[1]) is { } now && ReferenceEquals(now.Field, field) &&
            MetadataSelfType(now.DeclaringType ?? field.DeclaringType.Sig).Key == owner.Key &&
            _m.Sigs.Substitute(field.Type, (owner as GenericInstSig)?.Arguments ?? [], []).Key == expected.Key;
        return current();
    }

    private bool BooleanInvokerNativeCall(Node call, Node code, Node target, out Func<bool> current)
    {
        current = () => false;
        if (!_m.Image.IsMapped(call.Addr, 4) || !_m.Image.IsMapped(code.Addr, 4) || !_m.Image.IsMapped(target.Addr, 4) ||
            _m.Image.SectionAt(call.Addr) is not { IsExecutable: true } || target.Addr + 4 != call.Addr) return false;
        uint callWord = _m.Image.U32(call.Addr), codeWord = _m.Image.U32(code.Addr), targetWord = _m.Image.U32(target.Addr);
        // Exact ARM64 encoding used by the fixed invoker ABI: code in x0,
        // descriptor in x1, invoker pointer in x8, and BLR x8.
        if (callWord != 0xD63F0100u || codeWord != 0xF9400020u || targetWord != 0xF9400828u) return false;
        current = () => _m.Image.U32(call.Addr) == callWord && _m.Image.U32(code.Addr) == codeWord &&
            _m.Image.U32(target.Addr) == targetWord;
        return true;
    }

    private Func<bool>? BooleanInvokerNativeRegion(ulong address)
    {
        NativeImage image = _m.Image;
        if (_p.RangeOf(address) is not { } range || range.Start != address || range.Chained || range.End <= address ||
            range.End - address > 65536 || image.FunctionTable.Count(r => r.Start == address) != 1 ||
            !image.FunctionTable.Contains(range) || !_p.Context.IsFunctionStart(address) || image.SectionAt(address) is not { IsExecutable: true } section ||
            range.End > section.End || !image.TrySpan(address, (int)(range.End - address), out var bytes)) return null;
        byte[] copy = bytes.ToArray();
        return () => ReferenceEquals(_m.Image, image) && _p.RangeOf(address) == range &&
            image.FunctionTable.Count(r => r.Start == address) == 1 && image.FunctionTable.Contains(range) &&
            _p.Context.IsFunctionStart(address) && ReferenceEquals(image.SectionAt(address), section) && section.IsExecutable &&
            image.TrySpan(address, copy.Length, out var now) && now.SequenceEqual(copy);
    }

    private Func<bool>? BooleanInvokerCallerBytes()
    {
        NativeImage image = _m.Image; ulong start = _fn.Address, end = _fn.End;
        if (end <= start || end - start > 65536 || image.SectionAt(start) is not { IsExecutable: true } section ||
            end > section.End || !image.TrySpan(start, (int)(end - start), out var bytes)) return null;
        byte[] copy = bytes.ToArray();
        return () => ReferenceEquals(_m.Image, image) && _fn.Address == start && _fn.End == end &&
            ReferenceEquals(image.SectionAt(start), section) && section.IsExecutable &&
            image.TrySpan(start, copy.Length, out var current) && current.SequenceEqual(copy);
    }

    private bool TryEmitBooleanReferenceInvoker(Node call)
    {
        if (!_booleanReferenceInvokers.TryGetValue(call, out BooleanInvokerPlan? plan)) return false;
        BooleanInvokerCandidate candidate = plan.Candidate;
        if (!plan.Proof.Unchanged(_fn) || !candidate.Current() || !plan.CallerCurrent() ||
            !_sem.TryGetValue(candidate.Receiver, out Sem? value) || value is not SVal receiver ||
            MetadataDeclaredType(receiver.Expr)?.Key != candidate.Declaring.Key) return false;
        var invoke = new HCall { Method = candidate.Method.Method, DeclaringType = candidate.Declaring,
            MethodArguments = [], This = receiver.Expr, Arguments = [candidate.Argument], Type = _bool,
            // Final virtual methods have one exact target; callvirt also retains
            // the original null receiver check. Non-final virtual targets refuse.
            Virtual = candidate.Method.Method.IsVirtual };
        // Evaluate the original call exactly once. A throwing invocation performs
        // no write. Updating one byte preserves the other seven bytes of the original word.
        HVar returned = Temp(_bool, VT.I8);
        Emit(new HAssign(new HLocal(returned) { Type = _bool }, invoke), call.Addr);
        HExpr result = new HConv(HConvKind.I8, new HLocal(returned) { Type = _bool }) { Type = _long };
        result = new HBinary(HBinaryOp.And, result, new HConst(255L, _long)) { Type = _long };
        if (plan.Shift != 0) result = new HBinary(HBinaryOp.Shl, result, new HConst(plan.Shift, _int)) { Type = _long };
        long keepMask = unchecked((long)~(255UL << plan.Shift));
        HExpr kept = new HBinary(HBinaryOp.And, new HLocal(plan.Word) { Type = _long }, new HConst(keepMask, _long)) { Type = _long };
        Emit(new HAssign(new HLocal(plan.Word) { Type = _long },
            new HBinary(HBinaryOp.Or, kept, result) { Type = _long }), call.Addr);
        _h.Notes.Add($"proven Boolean reference-argument invoker at 0x{call.Addr:X}: {candidate.Method.Method.Name}");
        return true;
    }
}
