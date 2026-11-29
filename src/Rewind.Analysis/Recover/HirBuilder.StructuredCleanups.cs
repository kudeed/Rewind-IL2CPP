using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record StructuredCleanupPlan(NativeStructuredCleanup Shape, FieldDef OwnerFlag,
        TypeSig ResourceType, MethodDef ResourceMethod, TypeSig RetainType, TypeSig ExceptionType);
    private readonly Dictionary<Node, StructuredCleanupPlan> _structuredCleanupPlans = [];

    // Complete all fallible type/projection checks before the carrier's pointer stores are hidden.
    // The virtual slot alone is never evidence for a resource class: use the caller cell's actual type.
    private bool PrepareStructuredCleanup(Node call, StructuredCleanupFrame frame)
    {
        if (call.Aux is not CallInfo info || NativeStructuredCleanup.At(_p, info.Target) is not { } shape ||
            Projections(call).Values.Any(p => IsUsed(p) && p.Imm != CallResult.IntReturn) ||
            _m.FindType("System.Exception") is not { IsValueType: false, IsInterface: false } exception ||
            frame.OwnerType.Definition is not { } owner || owner.GenericParameters.Length != 0 ||
            _p.Layouts.FieldAt(frame.OwnerType, shape.OwnerFlagOffset) is not { Size: 1 } field ||
            field.Offset != shape.OwnerFlagOffset || field.Field.IsStatic || field.Field.DeclaringType.GenericParameters.Length != 0 ||
            !(IsBoolType(field.Type) || ReferenceEquals(field.Type, _byte)) ||
            !InvokerFrame(frame.Resource, out int resourceAt) || !_frameTypes.TryGetValue(resourceAt, out TypeSig? resourceType) ||
            resourceType.Definition is not { IsValueType: false, IsInterface: false, GenericParameters.Length: 0 } ||
            Open(resourceType) || !Nameable(resourceType) || FindVirtual(resourceType, shape.ResourceSlot) is not { } resourceMethod ||
            resourceMethod.IsStatic || !resourceMethod.IsVirtual || !resourceMethod.ReturnType.IsVoid ||
            resourceMethod.Parameters.Length != 0 || resourceMethod.GenericParameters.Length != 0 ||
            resourceMethod.DeclaringType.GenericParameters.Length != 0) return false;
        MethodAbi abi = _p.Abi.For(resourceMethod, [], []);
        if (!abi.Known || abi.UsesFullGenericSharing || abi.Return != ReturnKind.Void || abi.ReturnBuffer != null ||
            abi.Params.ToArray() is not
            [{ Role: ParamRole.This, Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 },
             { Role: ParamRole.MethodInfo, Position: 1, Pass: PassKind.Integer, Count: 1, Size: 8 }]) return false;
        Node[] cells = [frame.Pending, frame.Owner, frame.Path, frame.Resource, frame.Retain];
        if (cells.Any(cell => !InvokerFrame(cell, out _))) return false;
        InvokerFrame(frame.Retain, out int retainAt);
        TypeSig retain = _frameTypes.TryGetValue(retainAt, out TypeSig? known) && IsBoolType(known) ? known : _byte;
        _structuredCleanupPlans[call] = new(shape, field.Field, resourceType, resourceMethod, retain, exception.Sig);
        return true;
    }

    private void RememberStructuredCleanupLocations(Node call, StructuredCleanupFrame frame)
    {
        StructuredCleanupPlan plan = _structuredCleanupPlans[call];
        (Node Cell, TypeSig Type)[] cells =
        [(frame.Pending, plan.ExceptionType), (frame.Owner, frame.OwnerType), (frame.Path, _string),
         (frame.Resource, plan.ResourceType), (frame.Retain, plan.RetainType)];
        foreach (var (cell, type) in cells)
        {
            InvokerFrame(cell, out int at);
            if (!_frameTypes.ContainsKey(at))
            {
                _frameTypes[at] = type;
                RefinedFrameTypes[at] = type;
                FrameTypesRefined = true;
            }
            if (!_frameVotes.TryGetValue(at, out HashSet<TypeSig>? votes)) _frameVotes[at] = votes = [];
            votes.Add(type);
        }
    }

    private bool EmitStructuredCleanup(Node call, bool tail)
    {
        if (!_structuredCleanupFrames.TryGetValue(call, out StructuredCleanupFrame? frame)) return false;
        // PlanStructuredCleanupFrames accepts only ordinary calls, after all of these checks.
        // Once accepted this is not a best-effort expansion: there is no native fallback with erased stores.
        StructuredCleanupPlan plan = _structuredCleanupPlans[call];
        HExpr Cell(Node node, TypeSig type)
        {
            InvokerFrame(node, out int at);
            return new HLocal(FrameVar(at, type)) { Type = type };
        }
        HExpr Pending() => Cell(frame.Pending, plan.ExceptionType);
        HExpr Path() => Cell(frame.Path, _string);
        HExpr Resource() => Cell(frame.Resource, plan.ResourceType);
        HExpr Retain() => Cell(frame.Retain, plan.RetainType);
        HExpr Flag() => new HField
        {
            Object = Cell(frame.Owner, frame.OwnerType), Field = plan.OwnerFlag,
            DeclaringType = plan.OwnerFlag.DeclaringType.Sig, Type = plan.OwnerFlag.Type,
        };
        HExpr NonZero(HExpr value) => new HCompare(HCompareOp.Ne, value,
            IsReference(value.Type) ? new HConst(null, value.Type) : new HConst(0, value.Type)) { Type = _bool };
        HExpr Local(HVar variable) => new HLocal(variable) { Type = variable.Type };
        HVar path = _h.NewLocal(_string, "cleanupPath");
        HVar resource = _h.NewLocal(plan.ResourceType, "cleanupResource");
        HVar pending = _h.NewLocal(plan.ExceptionType, "cleanupPending");
        int outer = _cur.Scope;
        int index = Math.Max(_fn.TryRegions.Count, _h.TryRegions.Count == 0 ? 0 : _h.TryRegions.Keys.Max() + 1);
        HBlock Block(int scope)
        {
            var block = new HBlock { Id = _h.Blocks.Count, Scope = scope };
            _h.Blocks.Add(block);
            return block;
        }
        HBlock pathGuard = Block(outer), gate = Block(outer), pendingCheck = Block(outer),
            pendingThrow = Block(outer), onward = Block(outer);
        HBlock entry = Block(2 * index), close = Block(2 * index), exists = Block(2 * index),
            retained = Block(2 * index), action = Block(2 * index);
        HBlock handler = Block(2 * index + 1), rethrow = Block(2 * index + 1);
        var region = new HTryRegion
        {
            Index = index, Outer = outer, Entry = entry, HandlerEntry = handler,
            Exception = _h.NewLocal(plan.ExceptionType, "cleanupException"),
        };
        _h.TryRegions.Add(index, region);
        Emit(new HBranch(NonZero(Flag()), pathGuard, pendingCheck), call.Addr);
        _cur = pathGuard;
        Emit(new HAssign(Local(path), Path()), call.Addr);
        Emit(new HBranch(NonZero(Local(path)), gate, pendingCheck), call.Addr);
        _cur = gate;
        Emit(new HJump(entry), call.Addr);
        _cur = entry;
        Emit(new HAssign(Local(resource), Resource()), call.Addr);
        Emit(new HBranch(NonZero(Local(resource)), close, exists), call.Addr);
        _cur = close;
        Emit(new HEval(new HCall
        {
            Method = plan.ResourceMethod, DeclaringType = plan.ResourceMethod.DeclaringType.Sig,
            This = Local(resource), Virtual = true, Type = _void,
        }), call.Addr);
        // The native body reloads the path only after the resource call, not on its skipped arm.
        Emit(new HAssign(Local(path), Path()), call.Addr);
        Emit(new HJump(exists), call.Addr);
        _cur = exists;
        Emit(new HBranch(new HCall
        {
            Method = plan.Shape.Predicate, Arguments = [Local(path)], Type = _bool,
        }, retained, pendingCheck), call.Addr);
        _cur = retained;
        Emit(new HBranch(NonZero(Retain()), pendingCheck, action), call.Addr);
        _cur = action;
        Emit(new HEval(new HCall
        {
            Method = plan.Shape.Action, Arguments = [Path()], Type = _void,
        }), call.Addr);
        Emit(new HJump(pendingCheck), call.Addr);
        _cur = handler;
        Emit(new HBranch(NonZero(Local(region.Exception)), rethrow, pendingCheck), call.Addr);
        _cur = rethrow;
        Emit(new HThrow(null), call.Addr);
        _cur = pendingCheck;
        Emit(new HAssign(Local(pending), Pending()), call.Addr);
        Emit(new HBranch(NonZero(Local(pending)), pendingThrow, onward), call.Addr);
        _cur = pendingThrow;
        Emit(new HThrow(Local(pending)), call.Addr);
        _cur = onward;
        // The only normal RET is reached after x0 was read from a zero pending-exception cell.
        if (Projections(call).TryGetValue(CallResult.IntReturn, out Node? result))
            _sem[result] = new SVal(new HConst(0L, _long));
        return true;
    }
}
