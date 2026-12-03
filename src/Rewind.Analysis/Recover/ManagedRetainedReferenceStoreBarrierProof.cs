using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A native store already retained as one exact managed reference-field or typed
/// frame-local assignment. Its original source is observed in place, never evaluated,
/// captured again, moved, or replaced. The rule consumes only the following mark-only
/// barrier, with no intervening native or managed effect.
/// </summary>
internal static partial class ManagedRetainedReferenceStoreBarrierProof
{
    internal sealed record FieldLink(HField Expression, HExpr Owner, FieldDef Field,
        TypeSig OwnerType, TypeSig FieldType, TypeSig? Annotation, int Offset, int Size);
    internal sealed record ExpressionLink(HExpr Expression, TypeSig Type, HExpr? Owner,
        FieldDef? Field, TypeSig? DeclaringType, HVar? Variable, int Argument,
        MethodDef? Method, string MethodArguments, HExpr[]? Arguments, bool Virtual,
        TypeSig? Constrained, object? Constant)
    {
        internal MethodDef? ReceiverIndependentTarget { get; init; }
    }
    internal sealed record ReceiverLoad(Block Block, ulong Pc, Node[] Inputs, Node Address);
    internal sealed record Witness(Node Store, Node Address, Node StoredValue, HAssign Assignment,
        HField Target, HExpr Value, HExpr ValueBinding, HExpr Root, HExpr RootBinding,
        Node NativeRoot, long RootOffset, long FieldOffset, LayoutCalculator Layouts,
        SigFactory Sigs, IReadOnlyList<Block> Blocks, MethodAbi? SourceCallAbi, FieldLink[] Fields,
        ExpressionLink[] RootShape, ExpressionLink[] ValueShape, Op NativeRootOperation, ReceiverLoad? RootLoad)
    {
        internal CastSourceRead? CastSource { get; init; }
        internal SelectStringSourceRead? SelectStringSource { get; init; }
    }
    internal sealed record FrameLocalWitness(Node Store, Node Address, Node StoredValue, HAssign Assignment,
        HLocal Target, HExpr Value, HExpr ValueBinding, Node Stack, int Offset, TypeSig Type,
        HVar Variable, Function Function, LayoutCalculator Layouts, SigFactory Sigs,
        IReadOnlyList<Block> Blocks, MethodAbi? SourceCallAbi, ExpressionLink[] ValueShape)
    {
        internal ManagedAggregateReferenceLaneProof.Witness? SourceLane { get; init; }
    }

    internal static Witness? Record(Node store, HAssign assignment, HExpr valueBinding,
        HExpr root, HExpr rootBinding, Node nativeRoot, long rootOffset,
        LayoutCalculator layouts, SigFactory sigs, IReadOnlyList<Block> blocks, MethodAbi? sourceCallAbi,
        Func<Node, HExpr?>? semanticSource = null, Il2CppModel? model = null)
    {
        if (store.In.Length != 2 || assignment.Target is not HField target ||
            !ReferenceType(target.Type) || !SameExpression(root, rootBinding) ||
            !SameExpression(assignment.Value, valueBinding) ||
            !Path(target, root, layouts, sigs, out FieldLink[] fields, out long offset) ||
            !Shape(root, layouts, sigs, allowCall: false, out ExpressionLink[] rootShape)) return null;
        CastSourceRead? castSource = null;
        SelectStringSourceRead? selectString = null;
        if (!Shape(assignment.Value, layouts, sigs, allowCall: true, out ExpressionLink[] valueShape))
        {
            castSource = CaptureCastSource(store, assignment.Value, layouts, sigs, semanticSource);
            if (castSource == null)
            {
                selectString = CaptureSelectStringSource(store, assignment.Value, layouts, sigs, model, semanticSource);
                if (selectString == null) return null;
            }
        }
        ReceiverLoad? load = nativeRoot is { Op: Op.Load, In.Length: 1, Block: { } receiverBlock }
            ? new(receiverBlock, nativeRoot.Addr, nativeRoot.In, nativeRoot.In[0]) : null;
        var proof = new Witness(store, store.In[0], store.In[1], assignment, target,
            assignment.Value, valueBinding, root, rootBinding, nativeRoot, rootOffset,
            offset, layouts, sigs, blocks, sourceCallAbi, fields, rootShape, valueShape, nativeRoot.Op, load)
            { CastSource = castSource, SelectStringSource = selectString };
        return Validate(proof, out _) ? proof : null;
    }

    internal static FrameLocalWitness? RecordFrameLocal(Node store, HAssign assignment,
        HExpr valueBinding, Node stack, int offset, HVar variable, Function function,
        LayoutCalculator layouts, SigFactory sigs, IReadOnlyList<Block> blocks, MethodAbi? sourceCallAbi,
        ManagedAggregateReferenceLaneProof.Witness? sourceLane = null)
    {
        if (store.In.Length != 2 || assignment.Target is not HLocal target ||
            !ReferenceType(target.Type) || !Same(target.Type, target.Variable.Type) ||
            !ReferenceEquals(target.Variable, variable) || !variable.AddressTaken ||
            !SameExpression(assignment.Value, valueBinding) ||
            !(assignment.Value is HConst { Value: null } && ReferenceType(assignment.Value.Type) ||
                Same(assignment.Value.Type, target.Type)) ||
            !Shape(assignment.Value, layouts, sigs, allowCall: true, out ExpressionLink[] valueShape))
            return null;
        var proof = new FrameLocalWitness(store, store.In[0], store.In[1], assignment, target,
            assignment.Value, valueBinding, stack, offset, target.Variable.Type, variable,
            function, layouts, sigs, blocks, sourceCallAbi, valueShape) { SourceLane = sourceLane };
        return ValidateFrameLocal(proof, out _) ? proof : null;
    }

    internal static bool CanElide(FrameLocalWitness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!ValidateFrameLocal(p, out Block? block) || address == null ||
            current.Statements.Count == 0 || !ReferenceEquals(current.Statements[^1], p.Assignment) ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.Stack, out long marked) || marked != p.Offset) return false;
        foreach (Node node in p.Blocks.SelectMany(b => b.Nodes))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;
        int before = block!.Nodes.IndexOf(p.Store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool ValidateFrameLocal(FrameLocalWitness p, out Block? block)
    {
        block = null;
        if (!ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) || p.Offset >= 0 || (p.Offset & 7) != 0 ||
            p.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            !p.Function.Params.TryGetValue(p.Function.Regs.StackPointer, out Node? stack) ||
            !ReferenceEquals(stack, p.Stack) ||
            p.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2, Block: { } native } ||
            !p.Function.Blocks.Contains(native) || !p.Blocks.Contains(native) || !native.Nodes.Contains(p.Store) ||
            p.Store.Addr == 0 || !ReferenceEquals(p.Store.In[0], p.Address) ||
            !ReferenceEquals(p.Store.In[1], p.StoredValue) ||
            p.Address.Type != VT.I64 || p.StoredValue is not { Type: VT.I64, Dead: false, Op: not Op.Undef } ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Value) ||
            p.Assignment.Address != p.Store.Addr ||
            !ReferenceEquals(p.Target.Variable, p.Variable) || !p.Variable.AddressTaken ||
            !Same(p.Target.Type, p.Type) || !Same(p.Variable.Type, p.Type) ||
            !ReferenceType(p.Type) || !Closed(p.Type) ||
            p.Layouts.SizeOf(p.Type) is not { Known: true, Size: 8 } ||
            !SameExpression(p.Value, p.ValueBinding) ||
            !(p.Value is HConst { Value: null } && ReferenceType(p.Value.Type) || Same(p.Value.Type, p.Type)) ||
            !(p.SourceLane is { } lane
                ? p.SourceCallAbi == null && ReferenceEquals(lane.Store, p.Store) &&
                  ReferenceEquals(lane.Projection, p.StoredValue) && ReferenceEquals(lane.Value, p.Value) &&
                  ManagedAggregateReferenceLaneProof.Valid(lane, p.Assignment)
                : SourceProducer(p.Value, p.StoredValue, p.SourceCallAbi, p.Store, native)) ||
            !Shape(p.Value, p.Layouts, p.Sigs, allowCall: true, out ExpressionLink[] valueShape) ||
            !SameShape(p.ValueShape, valueShape) ||
            !At(p.Address, p.Stack, out long storedAt) || storedAt != p.Offset) return false;
        block = native;
        return true;
    }

    internal static bool CanElide(Witness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(p, out Block? block) || address == null ||
            current.Statements.Count == 0 || !ReferenceEquals(current.Statements[^1], p.Assignment) ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.NativeRoot, out long marked) || marked != p.RootOffset + p.FieldOffset) return false;
        foreach (Node node in p.Blocks.SelectMany(b => b.Nodes))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;
        int before = block!.Nodes.IndexOf(p.Store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block)
    {
        block = null;
        if (p.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2, Block: { } native } ||
            !p.Blocks.Contains(native) || !native.Nodes.Contains(p.Store) ||
            !ReferenceEquals(p.Store.In[0], p.Address) || !ReferenceEquals(p.Store.In[1], p.StoredValue) ||
            p.Address.Type != VT.I64 || p.StoredValue.Type != VT.I64 || p.StoredValue.Dead ||
            p.StoredValue.Op == Op.Undef || p.NativeRoot.Dead || p.NativeRoot.Type != VT.I64 ||
            p.NativeRoot.Op != p.NativeRootOperation || !RetainedReceiver(p, native) ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Value) ||
            p.Assignment.Address != p.Store.Addr || !ReferenceType(p.Target.Type) ||
            !ReferenceType(p.Value.Type) || !SourceProducer(p, native) ||
            !(p.Value is HConst { Value: null } ? p.StoredValue is { Op: Op.Const, In.Length: 0, UImm: 0 } :
                Same(p.Value.Type, p.Target.Type)) ||
            !SameExpression(p.Root, p.RootBinding) || !SameExpression(p.Value, p.ValueBinding) ||
            !Path(p.Target, p.Root, p.Layouts, p.Sigs, out FieldLink[] fields, out long offset) ||
            offset != p.FieldOffset || !p.Fields.SequenceEqual(fields) ||
            !Shape(p.Root, p.Layouts, p.Sigs, false, out ExpressionLink[] rootShape) ||
            !SameShape(p.RootShape, rootShape) ||
            !(p.CastSource is { } castSource
                ? ValidCastSource(castSource, p.Store, p.Value, p.Layouts, p.Sigs)
                : p.SelectStringSource is { } selected
                    ? p.SourceCallAbi == null && ValidSelectStringSource(selected, p.Store, p.Value)
                    : Shape(p.Value, p.Layouts, p.Sigs, true, out ExpressionLink[] valueShape) &&
                    SameShape(p.ValueShape, valueShape)) ||
            (p.RootOffset + offset) % 8 != 0 ||
            !At(p.Address, p.NativeRoot, out long storedAt) || storedAt != p.RootOffset + offset) return false;
        if (p.Root.Type is { IsValueType: true })
        {
            if (p.NativeRoot is not { Op: Op.Param, In.Length: 0 } ||
                p.Root is not (HArg { Index: -1 } or HLocal)) return false;
            if (p.Root is HArg && p.RootOffset != 0) return false;
            if (p.Root is HLocal local && (!local.Variable.AddressTaken || p.RootOffset >= 0 ||
                p.Layouts.Of(p.Root.Type) is not { Known: true } layout || p.RootOffset + layout.Size > 0)) return false;
        }
        else if (p.RootOffset != 0 || !ReferenceType(p.Root.Type)) return false;
        block = native; return true;
    }

    private static bool RetainedReceiver(Witness p, Block block)
    {
        if (p.RootLoad is not { } load) return p.NativeRoot.Op != Op.Load;
        // This is the same already evaluated reference field receiver, not a load
        // to reinterpret as an address. Its native read remains before the store.
        bool arrayReceiver = p.Root is HElement element && ArrayReceiver(element);
        if (p.Root is not HField && !arrayReceiver || !ReferenceType(p.Root.Type) || p.RootOffset != 0 ||
            p.NativeRoot is not { Op: Op.Load, In.Length: 1, Aux: null } ||
            !ReferenceEquals(p.NativeRoot.Block, load.Block) || !ReferenceEquals(load.Block, block) ||
            p.NativeRoot.Addr == 0 || p.NativeRoot.Addr != load.Pc || !ReferenceEquals(p.NativeRoot.In, load.Inputs) ||
            !ReferenceEquals(p.NativeRoot.In[0], load.Address) ||
            load.Address is not { Type: VT.I64, Dead: false }) return false;
        int loaded = block.Nodes.IndexOf(p.NativeRoot), stored = block.Nodes.IndexOf(p.Store);
        if (loaded < 0 || stored <= loaded) return false;
        // The retained array/index expression must still read the same receiver as the
        // native SSA load. A store, read or call between them keeps the barrier open;
        // do not permit an array element to be re-read after a possible mutation.
        if (arrayReceiver)
            for (int i = loaded + 1; i < stored; i++)
                if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool SourceProducer(Witness p, Block block) =>
        p.SelectStringSource is { } selected
            ? p.SourceCallAbi == null && ValidSelectStringSource(selected, p.Store, p.Value)
            : SourceProducer(p.Value, p.StoredValue, p.SourceCallAbi, p.Store, block);

    private static bool SourceProducer(HExpr value, Node storedValue, MethodAbi? sourceCallAbi,
        Node store, Block block)
    {
        if (value is HCall)
        {
            if (storedValue is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } projection ||
                projection.In[0] is not { Op: Op.Call, Type: VT.None, Dead: false } producer ||
                !ReferenceEquals(projection.Block, block) || !ReferenceEquals(producer.Block, block) ||
                producer.Aux is not CallInfo { Intrinsic: null, NoReturn: false } ||
                sourceCallAbi is not { Known: true, Return: ReturnKind.Integer, ReturnSize: 8,
                    UsesFullySharedRuntime: false, UsesFullySharedReturnBuffer: false } abi ||
                !Same(abi.ReturnType, value.Type)) return false;
            int called = block.Nodes.IndexOf(producer), stored = block.Nodes.IndexOf(store);
            return called >= 0 && stored > called;
        }
        return sourceCallAbi == null && (value switch
        {
            HField => storedValue is { Op: Op.Load, In.Length: 1, Aux: null },
            HConst { Value: string } => storedValue is { Op: Op.SlotValue, In.Length: 0 },
            HConst { Value: null } => storedValue is { Op: Op.Const, In.Length: 0, UImm: 0 },
            HArg or HLocal => true,
            _ => false,
        });
    }

    private static bool Path(HField target, HExpr root, LayoutCalculator layouts, SigFactory sigs,
        out FieldLink[] links, out long offset)
    {
        var path = new List<FieldLink>(); HExpr current = target; offset = 0;
        for (int depth = 0; depth < 12; depth++)
        {
            if (ReferenceEquals(current, root)) { links = path.ToArray(); return path.Count != 0; }
            if (current is not HField { Object: { } owner } field ||
                !Field(field, layouts, sigs, out FieldSlot slot) ||
                !ReferenceEquals(owner, root) && owner.Type is not { IsValueType: true }) break;
            offset += slot.Offset;
            path.Add(new(field, owner, field.Field, owner.Type!, field.Type!, field.DeclaringType, slot.Offset, slot.Size));
            current = owner;
        }
        links = []; offset = 0; return false;
    }

    private static bool Field(HField field, LayoutCalculator layouts, SigFactory sigs, out FieldSlot result)
    {
        result = default;
        if (field.Object is not { Type: { } owner } || field.Type is not { } type ||
            !Closed(owner) || !Closed(type) || owner.Definition is not { } definition ||
            definition.IsEnum || (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout ||
            field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, definition) ||
            !definition.Fields.Contains(field.Field) ||
            field.DeclaringType != null && !Same(field.DeclaringType, owner) ||
            owner is GenericInstSig && !Same(field.DeclaringType, owner) ||
            !Same(sigs.Substitute(field.Field.Type, owner is GenericInstSig g ? g.Arguments : [], []), type)) return false;
        TypeLayout layout = layouts.Of(owner);
        if (!layout.Known || layout.Size <= 0 || layout.Size > 65536 ||
            layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
        FieldSlot[] slots = layout.Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
        if (slots.Length != 1 || !Same(slots[0].Type, type)) return false;
        FieldSlot selected = slots[0];
        var size = layouts.SizeOf(type);
        if (!size.Known || size.Size != selected.Size || selected.Size <= 0 || selected.Offset < 0 ||
            selected.Offset > layout.Size - selected.Size ||
            owner is TypeDefSig && selected.Offset != field.Field.Offset - (definition.IsValueType ? 16 : 0)) return false;
        foreach (FieldSlot other in layout.Fields)
            if (!ReferenceEquals(other.Field, field.Field) &&
                (!layouts.SizeOf(other.Type).Known || other.Size <= 0 ||
                 other.Offset < selected.Offset + selected.Size && selected.Offset < other.Offset + other.Size)) return false;
        result = selected; return true;
    }

    // Snapshot only expressions already retained by EmitStore. Calls are allowed solely
    // as the exact original source binding, with a closed metadata reference return.
    // No source expression is evaluated here and no store can be crossed using this witness.
    private static bool Shape(HExpr value, LayoutCalculator layouts, SigFactory sigs,
        bool allowCall, out ExpressionLink[] result)
    {
        var links = new List<ExpressionLink>();
        bool Add(HExpr e, int depth)
        {
            if (depth >= 12 || e.Type is not { } type || !Closed(type)) return false;
            switch (e)
            {
                case HArg argument:
                    links.Add(new(e, type, null, null, null, null, argument.Index, null, "", null, false, null, null));
                    return true;
                case HLocal local when Same(type, local.Variable.Type):
                    links.Add(new(e, type, null, null, null, local.Variable, 0, null, "", null, false, null, null));
                    return true;
                case HConst constant when constant.Value == null && ReferenceType(type) ||
                    constant.Value is string && type is PrimitiveSig { Element: Il2CppTypeEnum.String }:
                    links.Add(new(e, type, null, null, null, null, 0, null, "", null, false, null, constant.Value));
                    return true;
                case HElement element when !allowCall && depth == 0 && ArrayReceiver(element):
                    links.Add(new(e, type, element.Array, null, null, null, 0, null, "",
                        [element.Index], false, null, null));
                    if (!Add(element.Array, depth + 1)) return false;
                    // BindPhis can know the local's I4 storage before its expression view
                    // receives an annotation. Snapshot that declared index identity only.
                    if (element.Index is HLocal localIndex && LocalArrayIndex(localIndex))
                    {
                        links.Add(new(localIndex, localIndex.Variable.Type, null, null, null, localIndex.Variable,
                            0, null, "", null, false, null, null));
                        return true;
                    }
                    if (element.Index is HConst { Value: int number } constantIndex)
                    {
                        links.Add(new(constantIndex, constantIndex.Type!, null, null, null, null,
                            0, null, "", null, false, null, number));
                        return true;
                    }
                    return Add(element.Index, depth + 1);
                case HField field when Field(field, layouts, sigs, out _):
                    links.Add(new(e, type, field.Object, field.Field, field.DeclaringType, null, 0, null, "", null, false, null, null));
                    return Add(field.Object!, depth + 1);
                case HField field when StaticField(field, layouts, sigs):
                    links.Add(new(e, type, null, field.Field, field.DeclaringType, null, 0, null, "", null, false, null, null));
                    return true;
                case HCall call when allowCall && depth == 0 && call.Method != null &&
                    call.Alternatives.Count == 0 && ReferenceType(type):
                {
                    TypeSig owner = call.DeclaringType ?? call.Method.DeclaringType.Sig;
                    if (!Closed(owner) || !ReferenceEquals(owner.Definition, call.Method.DeclaringType) ||
                        call.Arguments.Length != call.Method.Parameters.Length ||
                        call.MethodArguments.Length != call.Method.GenericParameters.Length ||
                        call.MethodArguments.Any(a => !Closed(a)) ||
                        !Same(sigs.Substitute(call.Method.ReturnType, owner is GenericInstSig g ? g.Arguments : [], call.MethodArguments), type)) return false;
                    links.Add(new(e, type, call.This, null, call.DeclaringType, null, 0, call.Method,
                        string.Join(";", call.MethodArguments.Select(a => a.Key)), call.Arguments.ToArray(), call.Virtual, call.Constrained, null)
                        { ReceiverIndependentTarget = call.ReceiverIndependentTarget });
                    return true;
                }
                default: return false;
            }
        }
        bool valid = Add(value, 0); result = valid ? links.ToArray() : []; return valid;
    }

    private static bool SameShape(ExpressionLink[] saved, ExpressionLink[] current)
    {
        if (saved.Length != current.Length) return false;
        for (int i = 0; i < saved.Length; i++)
        {
            ExpressionLink a = saved[i], b = current[i];
            if ((a with { Arguments = null }) != (b with { Arguments = null })) return false;
            if (a.Arguments == null || b.Arguments == null)
            {
                if (a.Arguments != b.Arguments) return false;
                continue;
            }
            if (a.Arguments.Length != b.Arguments.Length) return false;
            for (int j = 0; j < a.Arguments.Length; j++)
                if (!ReferenceEquals(a.Arguments[j], b.Arguments[j])) return false;
        }
        return true;
    }

    private static bool StaticField(HField field, LayoutCalculator layouts, SigFactory sigs)
    {
        if (field.Object != null || !field.Field.IsStatic || field.Field.IsLiteral || field.Field.IsThreadStatic ||
            field.Type is not { } type || !Closed(type)) return false;
        TypeSig owner = field.DeclaringType ?? field.Field.DeclaringType.Sig;
        if (!Closed(owner) || !ReferenceEquals(owner.Definition, field.Field.DeclaringType) ||
            !field.Field.DeclaringType.Fields.Contains(field.Field) ||
            !Same(sigs.Substitute(field.Field.Type, owner is GenericInstSig g ? g.Arguments : [], []), type)) return false;
        FieldSlot[] matches = layouts.Statics(owner).Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
        return matches.Length == 1 && matches[0].Size == 8 && ReferenceType(type) &&
            Same(matches[0].Type, type) && layouts.SizeOf(type) is { Known: true, Size: 8 };
    }

    internal static bool SameExpression(HExpr first, HExpr second) =>
        ReferenceEquals(first, second) || ((first, second) switch
        {
            (HArg a, HArg b) => a.Index == b.Index && Same(a.Type, b.Type),
            (HLocal a, HLocal b) => ReferenceEquals(a.Variable, b.Variable) &&
                Same(a.Type, a.Variable.Type) && Same(b.Type, b.Variable.Type),
            (HConst { Value: null }, HConst { Value: null }) => ReferenceType(first.Type) && Same(first.Type, second.Type),
            (HElement a, HElement b) => ArrayReceiver(a) && ArrayReceiver(b) && Same(a.Type, b.Type) &&
                SameExpression(a.Array, b.Array) && SameArrayIndex(a.Index, b.Index),
            _ => false,
        });
    private static bool SameArrayIndex(HExpr first, HExpr second) =>
        SameExpression(first, second) || first is HLocal aLocal && second is HLocal bLocal &&
        ReferenceEquals(aLocal.Variable, bLocal.Variable) && LocalArrayIndex(aLocal) && LocalArrayIndex(bLocal) ||
        first is HConst { Value: int a } && second is HConst { Value: int b } && a == b && Same(first.Type, second.Type);

    private static bool LocalArrayIndex(HLocal local) => !local.Variable.AddressTaken &&
        local.Variable.Type is PrimitiveSig { Element: Il2CppTypeEnum.I4 } &&
        (local.Type == null || Same(local.Type, local.Variable.Type));

    // Only already retained, single-dimensional reference-element reads. Neither
    // evaluating an array-producing call nor a computed/narrow index belongs here.
    private static bool ArrayReceiver(HElement element)
    {
        TypeSig? ArrayType(HExpr value) => value switch
        {
            HArg argument => argument.Type,
            HLocal local when Same(local.Type, local.Variable.Type) => local.Variable.Type,
            _ => null,
        };
        if (ArrayType(element.Array) is not SzArraySig array || !Closed(array.ElementType) ||
            !ReferenceType(array.ElementType) || !Same(element.Type, array.ElementType)) return false;
        return element.Index switch
        {
            HArg { Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } => true,
            HConst { Value: int, Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } => true,
            HLocal local => LocalArrayIndex(local),
            _ => false,
        };
    }

    private static bool Closed(TypeSig type, int depth = 0) => depth < 12 && (type switch
    {
        PrimitiveSig p => p.Element is not (Il2CppTypeEnum.Void or Il2CppTypeEnum.TypedByRef),
        TypeDefSig d => d.Definition.GenericParameters.Length == 0,
        GenericInstSig g => g.Arguments.Length != 0 && g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(a => Closed(a, depth + 1)),
        SzArraySig a => Closed(a.ElementType, depth + 1),
        ArraySig a => Closed(a.ElementType, depth + 1),
        _ => false,
    });
    internal static bool ReferenceType(TypeSig? type) => type is
        PrimitiveSig { Element: Il2CppTypeEnum.Object or Il2CppTypeEnum.String } or SzArraySig or ArraySig ||
        type?.Definition is { IsValueType: false };
    private static bool Same(TypeSig? first, TypeSig? second) => first != null && second != null && first.Key == second.Key;
    private static bool At(Node address, Node expected, out long offset) =>
        TryAddress(address, out Node root, out offset) && ReferenceEquals(root, expected);

    internal static bool TryAddress(Node address, out Node root, out long offset)
    {
        if (ManagedZeroFillBarrierProof.TryAddress(address, out root, out offset)) return true;
        // The general zero-fill rule deliberately excludes load roots. Only this
        // retained-reference witness may bind an existing typed field-load result.
        root = address; offset = 0;
        for (int depth = 0; depth < 12; depth++)
        {
            if (root.Dead || root.Type != VT.I64) return false;
            if (root.Op is not (Op.Add or Op.Sub))
                return root is { Op: Op.Load, In.Length: 1, Aux: null, Block: not null } && root.Addr != 0 &&
                    root.In[0] is { Type: VT.I64, Dead: false };
            if (root.In.Length != 2 || root.In[1] is not { Op: Op.Const, Dead: false, Type: VT.I64, In.Length: 0 } value)
                return false;
            try { offset = checked(root.Op == Op.Add ? offset + value.Imm : offset - value.Imm); }
            catch (OverflowException) { return false; }
            root = root.In[0];
        }
        return false;
    }
}
