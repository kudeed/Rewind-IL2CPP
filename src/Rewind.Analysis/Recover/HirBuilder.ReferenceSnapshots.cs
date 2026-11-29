using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A peek may have kept the old expression inside an address before its native value was saved.
    // Bind that expression to its own SSA capture, never to an unrelated later read of the same field.
    private readonly Dictionary<Node, (HExpr Before, HExpr Saved)> _capturedValues = [];
    private readonly HashSet<Node> _capturedReferences = [];
    private readonly HashSet<HExpr> _frozenReferenceLocations = [];

    /// <summary>
    /// A selected address keeps its ingredients at the native definition. Taking &array[index] or &obj.field
    /// here would add an early bounds/null check, so keep the existing values of array/index/obj instead.
    /// No memory read or call is introduced by this operation.
    /// </summary>
    private bool SnapshotReferenceAddress(Node node, SRef reference, bool looked)
    {
        HExpr location = reference.Location;
        if (location is HLocal or HArg || _frozenReferenceLocations.Contains(location))
        {
            _capturedReferences.Add(node);
            return true;
        }
        if (location is not (HField or HElement or HDeref) || (looked && Held(node))) return false;

        var saved = new Dictionary<HExpr, HExpr?>();
        var visited = new HashSet<Node>();
        var pending = new Stack<Node>(node.In);
        int budget = 512;
        while (pending.Count > 0)
        {
            Node input = pending.Pop();
            if (!visited.Add(input)) continue;
            if (--budget < 0) return false;
            if (_capturedValues.TryGetValue(input, out var capture))
            {
                // A phi owns its current value; following its other paths would use a sibling definition.
                if (Held(input)) continue;
                if (saved.TryGetValue(capture.Before, out HExpr? prior) && !ReferenceEquals(prior, capture.Saved))
                    saved[capture.Before] = null;
                else saved[capture.Before] = capture.Saved;
                continue;
            }
            if (input.Op is Op.Phi or Op.Param or Op.Load or Op.Proj or Op.SlotValue) continue;
            foreach (Node part in input.In) pending.Push(part);
        }

        HExpr? Replacement(HExpr expression) =>
            saved.TryGetValue(expression, out HExpr? held) ? held : null;
        var components = new Dictionary<HExpr, HExpr>();
        bool Component(HExpr expression)
        {
            if (expression.Type == null) return false;
            HExpr copy = HirCopy.Of(expression, Replacement);
            if (!AddressIngredient(copy, 0)) return false;
            components[expression] = copy;
            return true;
        }
        bool Location(HExpr expression, int depth)
        {
            if (depth > 32 || expression.Type == null) return false;
            return expression switch
            {
                HLocal or HArg => true,
                HField { Object: null } => true,
                HField { Object: { } owner } => IsStructType(owner.Type)
                    ? Location(owner, depth + 1) : Component(owner),
                HElement element => Component(element.Array) && Component(element.Index),
                HDeref dereference => Component(dereference.Pointer),
                _ => false,
            };
        }
        if (!Location(location, 0)) return false;
        if (components.Count == 0)
        {
            _frozenReferenceLocations.Add(location);
            _capturedReferences.Add(node);
            return true;
        }

        // Update a cached location in place so already-peeked consumers keep the capture too. A location
        // already emitted elsewhere cannot be changed to depend on locals which are defined only now.
        bool emitted = false;
        foreach (HBlock block in _h.Blocks)
            foreach (HStmt statement in block.Statements)
                FinallyFolding.Visit(statement, expression => emitted |= ReferenceEquals(expression, location));
        if (emitted) return false;

        var heldComponents = new Dictionary<HExpr, HExpr>();
        HExpr Capture(HExpr expression)
        {
            if (heldComponents.TryGetValue(expression, out HExpr? prior)) return prior;
            HExpr value = components[expression];
            if (value is HConst) return heldComponents[expression] = value;
            HVar temp = _h.NewLocal(value.Type!, "address");
            var held = new HLocal(temp) { Type = temp.Type };
            Emit(new HAssign(held, value), node.Addr);
            return heldComponents[expression] = held;
        }
        HExpr Freeze(HExpr expression) => expression switch
        {
            HField field => new HField
            {
                Object = field.Object == null ? null : IsStructType(field.Object.Type)
                    ? Freeze(field.Object) : Capture(field.Object),
                Field = field.Field, DeclaringType = field.DeclaringType, Type = field.Type,
            },
            HElement element => new HElement
            {
                Array = Capture(element.Array), Index = Capture(element.Index), Type = element.Type,
            },
            HDeref dereference => new HDeref(Capture(dereference.Pointer)) { Type = dereference.Type },
            _ => expression, // a local/argument's storage address is stable, although its contents may change
        };
        HExpr frozen = Freeze(location);
        switch (location)
        {
            case HField field: field.Object = ((HField)frozen).Object; break;
            case HElement element:
                element.Array = ((HElement)frozen).Array;
                element.Index = ((HElement)frozen).Index;
                break;
            case HDeref dereference: dereference.Pointer = ((HDeref)frozen).Pointer; break;
        }
        _frozenReferenceLocations.Add(location);
        _capturedReferences.Add(node);
        return true;
    }

    private static bool AddressIngredient(HExpr expression, int depth)
    {
        if (depth > 64) return false;
        bool Child(HExpr child) => AddressIngredient(child, depth + 1);
        return expression switch
        {
            HConst or HLocal or HArg => true,
            HUnary unary => Child(unary.Operand),
            HBinary binary => binary.Op is not (HBinaryOp.Div or HBinaryOp.DivUn or HBinaryOp.Rem or HBinaryOp.RemUn
                or HBinaryOp.AddOvf or HBinaryOp.AddOvfUn or HBinaryOp.SubOvf or HBinaryOp.SubOvfUn
                or HBinaryOp.MulOvf or HBinaryOp.MulOvfUn) && Child(binary.Left) && Child(binary.Right),
            HCompare compare => Child(compare.Left) && Child(compare.Right),
            HConv conversion => conversion.Kind < HConvKind.OvfI1 && Child(conversion.Operand),
            HSelect select => Child(select.Condition) && Child(select.WhenTrue) && Child(select.WhenFalse),
            HTypeExpr { Op: HTypeOp.SizeOf or HTypeOp.TypeToken, Operand: null } => true,
            _ => false, // in particular a field/element/dereference has not necessarily been read yet
        };
    }

    private void HoldReferenceSnapshotProblem(Node node)
    {
        const string problem = "reference address inputs were not captured at their native definition";
        if (!_heldProblems.TryGetValue(node, out List<string>? problems)) _heldProblems[node] = problems = [];
        if (!problems.Contains(problem)) problems.Add(problem);
    }
}
