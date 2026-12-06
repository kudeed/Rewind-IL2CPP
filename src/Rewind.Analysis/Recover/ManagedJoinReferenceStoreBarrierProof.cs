using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A helper at a two-predecessor join may mark one exact ordinary reference field,
/// rooted at this or one frozen materialized load of an original this-field.
/// Each incoming edge must already retain its original complete managed field store.
/// Only the known mark-only call is consumed; branch stores, casts and their order remain.
/// </summary>
internal static partial class ManagedJoinReferenceStoreBarrierProof
{
    internal sealed record StoreWitness(Node Store, Node Address, Node Value, Node Receiver,
        HAssign Assignment, HField Target, HExpr Owner, HExpr Source, HExpr Binding,
        TypeSig OwnerType, TypeSig FieldType, FieldDef Field, int Offset, Block Native,
        HBlock Hir, int StatementIndex, Function Function, MethodDef Caller,
        MethodAbi Abi, LayoutCalculator Layouts, SigFactory Sigs, Func<bool> Current, Func<bool>? Fallthrough,
        PhiSourceWitness? PhiSource, HLocal? OwnerBinding = null);

    internal static StoreWitness? Record(Node store, HAssign assignment, HExpr binding,
        Node receiver, MethodDef caller, MethodAbi abi, Function function, HBlock hir,
        Il2CppModel model, LayoutCalculator layouts, Func<bool> bound, Action<string>? diagnostic = null,
        PhiSourceWitness? phiSource = null, HLocal? ownerBinding = null)
    {
        StoreWitness? Reject(string gate) { diagnostic?.Invoke(gate); return null; }
        if (model.Image.Arch != CpuArch.Arm64 || model.Image.Os != TargetOs.Android ||
            model.Image.PointerSize != 8 || !ReferenceEquals(function.Regs, RegisterModel.Arm64))
            return Reject("platform-registers");
        if (store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null,
                In.Length: 2, Addr: > 0, Block: { } native } ||
            !function.Blocks.Contains(native) || !native.Nodes.Contains(store) ||
            store.In[1] is not { Type: VT.I64, Dead: false, Op: not Op.Undef })
            return Reject("native-store");
        if (assignment.Target is not HField { Object: { } root, Type: { } fieldType } field ||
            ExpressionType(root) is not TypeDefSig owner ||
            owner.Definition is not { IsInterface: false, IsEnum: false, GenericParameters.Length: 0 } ||
            owner.IsValueType && (root is not HArg || !ValueThisOwner(owner)))
            return Reject("target-owner-shape");
        if (caller.IsStatic || caller.GenericParameters.Length != 0 ||
            root is HArg && (!ReferenceEquals(caller.DeclaringType.Sig, owner) ||
                !ReferenceEquals(caller.DeclaringType, owner.Definition))) return Reject("caller-owner");
        if (hir.Scope != native.Scope || hir.Statements.Count == 0 ||
            !ReferenceEquals(hir.Statements[^1], assignment) || assignment.Address != store.Addr)
            return Reject("retained-hir");
        if (!Reference(fieldType) ||
            !JoinedField(owner, field.Field, fieldType, layouts, model.Sigs, out FieldSlot slot) ||
            slot.Size != 8 || !At(store.In[0], receiver, out long offset) || offset != slot.Offset)
            return Reject("field-layout-address");
        if (field.DeclaringType != null && !ReferenceEquals(field.DeclaringType,
                ParametricReferenceFieldLayout.FieldOwner(owner, field.Field))) return Reject("field-declaring-annotation");
        if (!ReceiverBinding(caller, abi, function, receiver, owner, root, ownerBinding))
            return Reject("owner-native-binding");
        if (!Source(assignment.Value, caller, fieldType) || !SourceMatches(assignment.Value, binding))
            return Reject("source-reference-binding");
        if (assignment.Value is HConst { Value: null } &&
            store.In[1] is not { Op: Op.Const, In.Length: 0, Aux: null, UImm: 0 }) return Reject("source-null-word");

        var checks = new List<Func<bool>> { bound,
            ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(caller) };
        if (!CaptureExpression(assignment.Value, caller, checks, 0) ||
            !CaptureExpression(binding, caller, checks, 0)) return Reject("source-expression-snapshot");
        if (!CaptureOwnerExpression(root, caller, owner, checks) ||
            ownerBinding != null && !CaptureExpression(ownerBinding, caller, checks, 0))
            return Reject("owner-expression-snapshot");
        Func<bool>? nativeEpoch = NativeEpoch(function, store, receiver);
        Func<bool>? metadata = ManagedSingleRegisterAggregateStoreBarrierProof.CaptureMetadata(
            layouts, caller, caller, owner, fieldType);
        TypeSig[] classes;
        Func<bool>? classMetadata = owner.IsValueType
            ? CaptureValueOwnerMetadata(owner, layouts, model.Sigs, out classes)
            : CaptureClassMetadata(owner, layouts, model.Sigs, out classes);
        if (classMetadata == null) return Reject("class-metadata");
        TypeSig[] sourceTypes = ExpressionTypes(assignment.Value).Concat(ExpressionTypes(binding)).Distinct().ToArray();
        Func<bool>? sourceMetadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, sourceTypes);
        // Fresh layout and ABI are necessary at capture, not just a post-capture raw epoch.
        TypeSig[] extents = classes.Append(fieldType).Concat(classes.SelectMany(t => layouts.Of(t).Fields.Select(f => f.Type)))
            .Concat(caller.Parameters.Select(p => p.Type)).Concat(sourceTypes)
            .Append(caller.DeclaringType.Sig).Append(caller.ReturnType)
            .Where(t => t is not PrimitiveSig { Element: Il2CppTypeEnum.Void }).Distinct().ToArray();
        Func<bool>? extentEpoch = ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, layouts, extents);
        var fresh = new LayoutCalculator(model) { ReuseBaseTailPadding = layouts.ReuseBaseTailPadding };
        MethodAbi freshAbi = new Aapcs64Abi(model, fresh).For(caller, [], []);
        if (nativeEpoch == null) return Reject("native-epoch");
        if (metadata == null) return Reject("caller-metadata");
        if (sourceMetadata == null) return Reject("source-metadata");
        if (extentEpoch == null) return Reject("fresh-extents");
        if (!classes.All(t => SameLayout(layouts.Of(t), fresh.Of(t)))) return Reject("fresh-class-layouts");
        if (!WholeAggregateCallArgumentProof.SameAbi(abi, freshAbi)) return Reject("fresh-caller-abi");
        var classLayouts = classes.Select(t =>
        {
            TypeLayout layout = layouts.Of(t);
            return (Type: t, Layout: new TypeLayout { Known = layout.Known, Size = layout.Size,
                Align = layout.Align, DataSize = layout.DataSize, Fields = layout.Fields.ToArray() });
        }).ToArray();
        FieldDef savedField = field.Field; TypeSig? annotation = field.DeclaringType;
        HExpr source = assignment.Value; Node address = store.In[0], value = store.In[1];
        Block savedBlock = native; ulong start = native.Start, end = native.End;
        int scope = native.Scope, index = hir.Statements.Count - 1;
        var parameters = caller.Parameters.Select(p => (Parameter: p, p.Index)).ToArray();
        Func<bool> current = () => checks.All(check => check()) && nativeEpoch() && metadata() &&
            sourceMetadata() && classMetadata() && extentEpoch() &&
            classLayouts.All(p => SameLayout(layouts.Of(p.Type), p.Layout)) &&
            WholeAggregateCallArgumentProof.SameAbi(abi, freshAbi) &&
            parameters.All(p => p.Parameter.Index == p.Index) &&
            ReferenceEquals(assignment.Target, field) && ReferenceEquals(assignment.Value, source) &&
            ReferenceEquals(field.Object, root) && ReferenceEquals(field.Field, savedField) &&
            ReferenceEquals(field.DeclaringType, annotation) && ReferenceEquals(field.Type, fieldType) &&
            ReceiverBinding(caller, abi, function, receiver, owner, root, ownerBinding) &&
            ReferenceEquals(store.Block, savedBlock) && savedBlock.Start == start && savedBlock.End == end &&
            savedBlock.Scope == scope && hir.Scope == scope &&
            ReferenceEquals(store.In[0], address) && ReferenceEquals(store.In[1], value) &&
            assignment.Address == store.Addr && hir.Statements.Count > index &&
            ReferenceEquals(hir.Statements[index], assignment);
        var result = new StoreWitness(store, address, value, receiver, assignment, field, root,
            source, binding, owner, fieldType, savedField, slot.Offset, native, hir, index,
            function, caller, abi, layouts, model.Sigs, current,
            ManagedJoinReferenceStoreFallthrough.Capture(store, function, model.Image), phiSource, ownerBinding);
        if (!Valid(result)) return Reject("record-current");
        diagnostic?.Invoke("record-accepted");
        return result;
    }

    internal static bool CanElide(Node call, Node? address, HBlock current, Function function,
        IReadOnlyDictionary<Block, HBlock> hirBlocks, IReadOnlyDictionary<Node, StoreWitness> stores,
        bool managedVoid, Func<Node, bool> used)
    {
        if (call is not { Dead: false, Type: VT.None, Addr: > 0, Block: { } join,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            call.Op is not (Op.Call or Op.TailCall) || call.Op == Op.TailCall && !managedVoid ||
            address == null || call.In.Length != 1 || !ReferenceEquals(call.In[0], address) ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            !function.Blocks.Contains(join) || ReferenceEquals(function.Entry, join) ||
            function.Blocks.Distinct().Count() != function.Blocks.Count ||
            !hirBlocks.TryGetValue(join, out HBlock? held) || !ReferenceEquals(held, current) ||
            current.Statements.Count != 0 || current.Scope != join.Scope || !ValidScope(function, join.Scope) ||
            join.Phis.Any(n => !n.Dead)) return false;
        int callAt = join.Nodes.IndexOf(call);
        if (callAt < 0 || join.Nodes.Take(callAt).Any(n => !n.Dead && n.IsEffect)) return false;
        foreach (Node node in function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;

        Block[] incoming = function.Blocks.Where(b => b.Succs.Contains(join)).ToArray();
        if (incoming.Length != 2 || join.Preds.Count != 2 || join.Preds.Distinct().Count() != 2 ||
            !incoming.All(join.Preds.Contains)) return false;
        StoreWitness? first = null;
        foreach (Block predecessor in incoming)
        {
            if (ReferenceEquals(predecessor, join) || predecessor.Scope != join.Scope ||
                predecessor.Succs.Count != 1 || !ReferenceEquals(predecessor.Succs[0], join) ||
                predecessor.Terminator is not { Op: Op.Jump, Type: VT.None, Aux: null, Dead: false,
                    In.Length: 0, Addr: > 0 } jump || !ReferenceEquals(jump.Block, predecessor)) return false;
            Node[] effects = predecessor.Nodes.Where(n => !n.Dead && n.IsEffect).ToArray();
            if (effects.Length < 2 || !ReferenceEquals(effects[^1], jump) ||
                !stores.TryGetValue(effects[^2], out StoreWitness? proof) ||
                !ReferenceEquals(proof.Function, function) || !ReferenceEquals(proof.Native, predecessor) ||
                !Valid(proof) || !PermittedSourcePhi(proof) || !(proof.Store.Addr < jump.Addr ||
                    proof.Store.Addr == jump.Addr && proof.Fallthrough?.Invoke() == true) ||
                !hirBlocks.TryGetValue(predecessor, out HBlock? hir) || !ReferenceEquals(hir, proof.Hir) ||
                hir.Scope != join.Scope || hir.Statements.Count != proof.StatementIndex + 2 ||
                !ReferenceEquals(hir.Statements[^2], proof.Assignment) ||
                hir.Statements[^1] is not HJump next || !ReferenceEquals(next.Target, current) ||
                next.Address != jump.Addr) return false;
            if (first is { } prior && (!ReferenceEquals(proof.Caller, prior.Caller) ||
                !ReferenceEquals(proof.Receiver, prior.Receiver) || !ReferenceEquals(proof.OwnerType, prior.OwnerType) ||
                !SameOwner(proof.Owner, prior.Owner) ||
                !ReferenceEquals(proof.FieldType, prior.FieldType) || !ReferenceEquals(proof.Field, prior.Field) ||
                proof.Offset != prior.Offset)) return false;
            first ??= proof;
        }
        return first != null && At(address, first.Receiver, out long marked) && marked == first.Offset;
    }

    private static bool Valid(StoreWitness p) => p.Current() &&
        p.Function.Blocks.Contains(p.Native) && p.Native.Nodes.Contains(p.Store) &&
        p.Store is { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } &&
        p.Value is { Type: VT.I64, Dead: false, Op: not Op.Undef } &&
        ReceiverBinding(p.Caller, p.Abi, p.Function, p.Receiver, p.OwnerType, p.Owner, p.OwnerBinding) &&
        JoinedField(p.OwnerType, p.Field, p.FieldType, p.Layouts, p.Sigs, out FieldSlot field) &&
        field.Size == 8 && field.Offset == p.Offset && At(p.Address, p.Receiver, out long at) && at == p.Offset &&
        Source(p.Source, p.Caller, p.FieldType) && SourceMatches(p.Source, p.Binding);

    // A local owner is admitted only with the builder's frozen binding of the
    // exact native field load to this HIR local. It is not a type annotation
    // on an arbitrary integer, a phi, or a recomputed object expression.
    private static bool ReceiverBinding(MethodDef caller, MethodAbi abi, Function function,
        Node receiver, TypeSig owner, HExpr expression, HLocal? binding)
    {
        if (expression is HArg argument)
            return binding == null && argument.Index == -1 && ReferenceEquals(argument.Type, owner) &&
                CallerThis(caller, abi, function, receiver, owner);
        if (expression is not HLocal local || binding == null ||
            !ReferenceEquals(local.Variable, binding.Variable) || local.Variable.AddressTaken ||
            !ReferenceEquals(local.Variable.Type, owner) || !ReferenceEquals(ExpressionType(local), owner) ||
            !ReferenceEquals(ExpressionType(binding), owner) || !Reference(owner) ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            receiver is not { Dead: false, Type: VT.I64, Aux: null, Block: { } block } ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(receiver)) return false;
        return receiver is { Op: Op.Load, In.Length: 1 };
    }

    private static bool SameOwner(HExpr left, HExpr right) => (left, right) switch
    {
        (HArg a, HArg b) => a.Index == -1 && b.Index == -1 && ReferenceEquals(a.Type, b.Type),
        (HLocal a, HLocal b) => ReferenceEquals(a.Variable, b.Variable) &&
            ReferenceEquals(ExpressionType(a), ExpressionType(b)),
        _ => false,
    };

    private static bool CallerThis(MethodDef caller, MethodAbi abi, Function function, Node receiver, TypeSig owner) =>
        !caller.IsStatic && caller.GenericParameters.Length == 0 && ReferenceEquals(caller.DeclaringType.Sig, owner) &&
        abi.Known && !abi.UsesFullySharedRuntime && !abi.UsesFullySharedReturnBuffer &&
        abi.This is { Pass: PassKind.Integer, Count: 1, Size: 8, Position: 0 } thisAbi &&
        ReferenceEquals(thisAbi.Type, owner) &&
        receiver is { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: 0 } &&
        function.Params.TryGetValue(0, out Node? current) && ReferenceEquals(receiver, current);

    private static bool Reference(TypeSig? type) => type != null && !type.ContainsGenericParameter &&
        ManagedRetainedReferenceStoreBarrierProof.ReferenceType(type);

    private static TypeSig? ExpressionType(HExpr expression) =>
        expression is HLocal local && expression.Type == null ? local.Variable.Type : expression.Type;

    private static bool Source(HExpr source, MethodDef caller, TypeSig type) =>
        Reference(ExpressionType(source)) && (source is HConst { Value: null } ||
            ReferenceEquals(ExpressionType(source), type)) && Simple(source, caller, 0);

    private static bool Simple(HExpr value, MethodDef caller, int depth)
    {
        if (depth >= 4 || !Reference(ExpressionType(value))) return false;
        return value switch
        {
            HConst { Value: null } => true,
            HLocal local => !local.Variable.AddressTaken &&
                Reference(local.Variable.Type) && (local.Type == null || ReferenceEquals(local.Type, local.Variable.Type)),
            HArg arg => arg.Index == -1 ? ReferenceEquals(arg.Type, caller.DeclaringType.Sig) :
                arg.Index >= 0 && arg.Index < caller.Parameters.Length &&
                ReferenceEquals(arg.Type, caller.Parameters[arg.Index].Type),
            HTypeExpr { Op: HTypeOp.CastClass or HTypeOp.IsInst, Operand: { } operand } cast =>
                ReferenceEquals(cast.Target, cast.Type) && Reference(cast.Target) && Simple(operand, caller, depth + 1),
            _ => false,
        };
    }

    private static bool SourceMatches(HExpr value, HExpr binding)
    {
        if (ReferenceEquals(value, binding)) return true;
        if (value is HLocal a && binding is HLocal b)
            return ReferenceEquals(a.Variable, b.Variable) &&
                ReferenceEquals(ExpressionType(a), ExpressionType(b));
        if (value is HArg x && binding is HArg y) return x.Index == y.Index && ReferenceEquals(x.Type, y.Type);
        if (value is HConst { Value: null } && binding is HConst { Value: null }) return true;
        return value is HTypeExpr { Op: HTypeOp.CastClass or HTypeOp.IsInst, Operand: { } operand } &&
            SourceMatches(operand, binding);
    }

    private static bool CaptureExpression(HExpr expression, MethodDef caller, List<Func<bool>> checks, int depth)
    {
        if (!Simple(expression, caller, depth)) return false;
        TypeSig? annotation = expression.Type;
        checks.Add(() => ReferenceEquals(expression.Type, annotation));
        switch (expression)
        {
            case HLocal local:
                HVar variable = local.Variable; TypeSig type = variable.Type; bool address = variable.AddressTaken;
                checks.Add(() => ReferenceEquals(local.Variable, variable) &&
                    ReferenceEquals(variable.Type, type) && variable.AddressTaken == address);
                return true;
            case HArg arg:
                int index = arg.Index; checks.Add(() => arg.Index == index); return true;
            case HConst constant:
                checks.Add(() => constant.Value == null); return true;
            case HTypeExpr cast:
                HExpr operand = cast.Operand!; HTypeOp operation = cast.Op; TypeSig target = cast.Target;
                checks.Add(() => cast.Op == operation && ReferenceEquals(cast.Operand, operand) &&
                    ReferenceEquals(cast.Target, target));
                return CaptureExpression(operand, caller, checks, depth + 1);
            default: return false;
        }
    }

    private static IEnumerable<TypeSig> ExpressionTypes(HExpr expression)
    {
        if (ExpressionType(expression) is { } type) yield return type;
        if (expression is HTypeExpr { Operand: { } operand })
            foreach (TypeSig nested in ExpressionTypes(operand)) yield return nested;
    }

    private static bool At(Node address, Node expected, out long offset)
    {
        offset = 0;
        for (int depth = 0; depth < 12; depth++)
        {
            if (ReferenceEquals(address, expected)) return !address.Dead && address.Type == VT.I64;
            if (address is not { Dead: false, Type: VT.I64, Aux: null, In.Length: 2 } ||
                address.Op is not (Op.Add or Op.Sub) ||
                address.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } constant) return false;
            try { offset = checked(offset + (address.Op == Op.Sub ? checked(-constant.Imm) : constant.Imm)); }
            catch (OverflowException) { return false; }
            address = address.In[0];
        }
        return false;
    }

    private static Func<bool>? NativeEpoch(Function function, params Node[] roots)
    {
        var seen = new HashSet<Node>(); var active = new HashSet<Node>(); var checks = new List<Func<bool>>();
        bool Visit(Node node, int depth)
        {
            if (depth >= 24 || seen.Count >= 128 || active.Contains(node) || node.Dead) return false;
            if (!seen.Add(node)) return true;
            active.Add(node);
            if (node.Block is { } owner && (!function.Blocks.Contains(owner) ||
                !owner.Nodes.Contains(node) && !owner.Phis.Contains(node))) return false;
            Op op = node.Op; VT type = node.Type; long imm = node.Imm; object? auxiliary = node.Aux;
            Node[] inputs = node.In.ToArray(); Block? block = node.Block; ulong pc = node.Addr;
            checks.Add(() => !node.Dead && node.Op == op && node.Type == type && node.Imm == imm &&
                ReferenceEquals(node.Aux, auxiliary) && ReferenceEquals(node.Block, block) && node.Addr == pc &&
                node.In.SequenceEqual(inputs) && (block == null ||
                    function.Blocks.Contains(block) && (block.Nodes.Contains(node) || block.Phis.Contains(node))));
            if (auxiliary is CallInfo call)
            {
                ulong target = call.Target; bool indirect = call.Indirect, noReturn = call.NoReturn;
                string? intrinsic = call.Intrinsic; ArgSlot[] slots = call.Slots.ToArray();
                checks.Add(() => call.Target == target && call.Indirect == indirect && call.NoReturn == noReturn &&
                    call.Intrinsic == intrinsic && call.Slots.SequenceEqual(slots));
            }
            foreach (Node input in inputs) if (!Visit(input, depth + 1)) return false;
            active.Remove(node); return true;
        }
        return roots.All(root => Visit(root, 0)) ? () => checks.All(check => check()) : null;
    }

    private static Func<bool>? CaptureClassMetadata(TypeSig owner, LayoutCalculator layouts, SigFactory sigs,
        out TypeSig[] classes)
    {
        var chain = new List<TypeSig>(); var definitions = new HashSet<TypeDef>();
        var raw = new HashSet<(TypeSig, TypeDef)>(); var checks = new List<Func<bool>>();
        bool Signature(TypeSig type, TypeDef declaring, int depth)
        {
            if (depth >= 16 || raw.Count >= 128 || checks.Count >= 1024) return false;
            if (!raw.Add((type, declaring))) return true;
            if (type is GenericParamSig variable)
            {
                GenericParam parameter = variable.Parameter;
                if (parameter.IsMethodParameter || parameter.OwnerMethod != null ||
                    !ReferenceEquals(parameter.OwnerType, declaring) || parameter.Position < 0 ||
                    parameter.Position >= declaring.GenericParameters.Length ||
                    !ReferenceEquals(declaring.GenericParameters[parameter.Position], parameter)) return false;
                int index = parameter.Index, position = parameter.Position; var flags = parameter.Flags;
                checks.Add(() => parameter.Index == index && parameter.Position == position && parameter.Flags == flags &&
                    !parameter.IsMethodParameter && parameter.OwnerMethod == null &&
                    ReferenceEquals(parameter.OwnerType, declaring) && position < declaring.GenericParameters.Length &&
                    ReferenceEquals(declaring.GenericParameters[position], parameter));
                return true;
            }
            if (type is GenericInstSig generic)
            {
                TypeSig[] arguments = generic.Arguments.ToArray();
                checks.Add(() => generic.Arguments.SequenceEqual(arguments));
                foreach (TypeSig argument in arguments) if (!Signature(argument, declaring, depth + 1)) return false;
            }
            if (type.ElementType is { } element)
            {
                checks.Add(() => ReferenceEquals(type.ElementType, element));
                if (!Signature(element, declaring, depth + 1)) return false;
            }
            return true;
        }
        classes = [];
        TypeSig? current = owner;
        while (current != null)
        {
            if (chain.Count >= 16 || current.ContainsGenericParameter ||
                current.Definition is not { IsValueType: false, IsInterface: false, IsEnum: false } definition ||
                !definitions.Add(definition) || !ParametricReferenceFieldLayout.OwnerSignature(current)) return null;
            chain.Add(current);
            FieldDef[] fields = definition.Fields.ToArray();
            checks.Add(() => definition.Fields.SequenceEqual(fields));
            foreach (FieldDef field in fields)
            {
                if (checks.Count >= 1024 || !ReferenceEquals(field.DeclaringType, definition)) return null;
                TypeSig type = field.Type; int offset = field.Offset, index = field.Index; var attrs = field.Attrs; string name = field.Name;
                checks.Add(() => ReferenceEquals(field.Type, type) && field.Offset == offset && field.Index == index &&
                    field.Attrs == attrs && field.Name == name && ReferenceEquals(field.DeclaringType, definition));
                if (!Signature(type, definition, 0)) return null;
            }
            TypeSig? parent = definition.BaseType;
            if (parent != null && !Signature(parent, definition, 0)) return null;
            current = parent == null ? null : sigs.Substitute(parent, current is GenericInstSig g ? g.Arguments : [], []);
        }
        classes = chain.ToArray();
        TypeSig[] roots = classes.Concat(classes.SelectMany(t => layouts.Of(t).Fields.Select(f => f.Type))).ToArray();
        Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, roots);
        return metadata == null ? null : () => metadata() && checks.All(check => check());
    }

    private static bool SameLayout(TypeLayout a, TypeLayout b) => a.Known == b.Known && a.Known &&
        a.Size == b.Size && a.Align == b.Align && a.DataSize == b.DataSize && a.Fields.Length == b.Fields.Length &&
        a.Fields.Zip(b.Fields).All(pair => ReferenceEquals(pair.First.Field, pair.Second.Field) &&
            ReferenceEquals(pair.First.Type, pair.Second.Type) && pair.First.Offset == pair.Second.Offset &&
            pair.First.Size == pair.Second.Size);

    private static bool ValidScope(Function function, int scope)
    {
        var seen = new HashSet<int>();
        for (int depth = 0; scope != -1; depth++)
        {
            if (depth >= 16 || scope < 0 || scope / 2 >= function.TryRegions.Count || !seen.Add(scope)) return false;
            TryRegionInfo region = function.TryRegions[scope / 2];
            if (region.Index != scope / 2) return false;
            scope = region.Outer;
        }
        return true;
    }
}
