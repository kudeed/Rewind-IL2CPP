using System.Globalization;
using System.Text;
using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A complete, ordered description, not a collection of things a method happens to mention.
/// Only block/local names and empty jump blocks are immaterial. No arithmetic, calls, memory
/// operations, conditions, or statement ordering are commuted or discarded.
/// </summary>
internal static class CompleteBodyIdentity
{
    internal static bool Eligible(MethodDef method, bool initializersEstablished = false)
    {
        // Calling a value-type instance constructor on existing storage has the ordinary byref
        // this/void contract. It neither allocates an object nor invokes a class base constructor.
        // Its complete ordered field reads/writes and nested initialization still need the same
        // independent registered-body proof; class constructors and allocation constructors remain
        // ineligible. The caller must nominate actual typed storage before proposing this body.
        bool valueConstructor = method.IsConstructor && method.Name == ".ctor" && !method.IsStatic && !method.IsVirtual &&
            method.DeclaringType.IsValueType && !method.DeclaringType.IsEnum && method.ReturnType.IsVoid;
        if (method.Address == 0 || method.IsAbstract || method.IsConstructor && !valueConstructor || method.Name == "Finalize" ||
            (method.Flags & MethodDef.PInvokeImpl) != 0 || (method.ImplFlags & 0x1027) != 0 ||
            method.GenericParameters.Length != 0 || method.DeclaringType.GenericParameters.Length != 0 ||
            method.ReturnType.ContainsGenericParameter || method.Parameters.Any(p => p.Type.ContainsGenericParameter)) return false;
        // Calling a managed declaration can trigger its class initializer. The exception is a caller
        // that preserves an actual native initialization boundary in IL before this call; nominal
        // receiver types, BeforeFieldInit and metadata readiness alone never establish that fact.
        var seen = new HashSet<TypeDef>();
        for (TypeDef? type = method.DeclaringType; type != null; type = type.BaseType?.Definition)
        {
            if (!seen.Add(type) || seen.Count > 32 ||
                !initializersEstablished && type.Methods.Any(m => m.Name == ".cctor")) return false;
        }
        return true;
    }
    // A native private entry is an ordinary direct call. This closed contract is also used by the
    // normalizer for the independently emitted registered body, not just while proving a copy.
    internal static bool DirectContract(MethodDef method) => !method.IsStatic && !method.IsVirtual &&
        !method.DeclaringType.IsValueType && !method.DeclaringType.IsInterface &&
        Eligible(method, initializersEstablished: true);

    public static string? Key(HMethod method, Dictionary<object, int> members, bool receiverObserved = false,
        IReadOnlySet<MethodDef>? checkedCalls = null, bool directCall = false)
    {
        if (directCall && !DirectContract(method.Method) ||
            method.Problems.Count != 0 || method.Blocks.Count is < 1 or > 512 ||
            method.TryRegions.Count != 0 || method.Blocks.Any(b => b.Scope != -1) ||
            method.PutBack?.Contains(method.Method) == true) return null;
        var writer = new Writer(method, members);
        string? key = writer.Write();
        // The existing emitter uses callvirt for a nonvirtual class instance call. It may add its
        // null check only when the body itself checks this before any other observable action,
        // or the individual caller has independently preserved an earlier non-null observation.
        return key != null && (directCall || receiverObserved || method.Method.IsStatic || method.Method.IsVirtual ||
            method.Method.DeclaringType.IsValueType || ChecksReceiverFirst(method, checkedCalls)) ? key : null;
    }

    private enum FirstEffect { None, ReceiverCheck, Other }

    internal static bool ChecksReceiverFirst(HMethod method, IReadOnlySet<MethodDef>? checkedCalls = null)
    {
        var aliases = new HashSet<HVar>();
        bool This(HExpr? expression) => expression is HArg { Index: -1 } ||
            expression is HLocal local && aliases.Contains(local.Variable);
        FirstEffect Expression(HExpr? expression, int depth = 0)
        {
            if (depth > 96) return FirstEffect.Other;
            FirstEffect Child(HExpr? child) => Expression(child, depth + 1);
            FirstEffect Children(HExpr left, HExpr right)
            {
                FirstEffect first = Child(left);
                return first != FirstEffect.None ? first : Child(right);
            }
            switch (expression)
            {
                case null or HConst or HArg or HLocal: return FirstEffect.None;
                case HField field:
                {
                    FirstEffect owner = Child(field.Object);
                    return owner != FirstEffect.None ? owner : This(field.Object) ? FirstEffect.ReceiverCheck : FirstEffect.Other;
                }
                case HUnary unary: return Child(unary.Operand);
                case HBinary binary:
                {
                    FirstEffect inputs = Children(binary.Left, binary.Right);
                    return inputs != FirstEffect.None ? inputs : binary.Op is HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or
                        HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor or HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn
                        ? FirstEffect.None : FirstEffect.Other;
                }
                case HCompare comparison: return Children(comparison.Left, comparison.Right);
                case HConv conversion:
                {
                    FirstEffect input = Child(conversion.Operand);
                    return input != FirstEffect.None ? input : conversion.Kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or
                        HConvKind.U2 or HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U
                        ? FirstEffect.None : FirstEffect.Other;
                }
                case HCall call when call.Method is { IsStatic: false, IsVirtual: false } target &&
                    !target.DeclaringType.IsValueType && !call.Virtual && call.Constrained == null &&
                    !call.ReceiverUnused && !call.ReceiverIndependent && !call.ElidedNativeReceiver && !call.NativeIndirectCdecl && call.NativeArgumentMap == null && call.NativeCopyTarget == null && call.Alternatives.Count == 0 &&
                    call.DeclaringType == null && call.MethodArguments.Length == 0 &&
                    checkedCalls?.Contains(target) == true:
                {
                    FirstEffect first = Child(call.This);
                    if (first != FirstEffect.None) return first;
                    foreach (HExpr argument in call.Arguments)
                    {
                        first = Child(argument);
                        if (first != FirstEffect.None) return first;
                    }
                    // This declaration's whole original/copy proof independently established its
                    // early receiver observation. A name, a signature, or callvirt emission alone
                    // never supplies the fact, and contextual non-null proofs do not seed it.
                    return This(call.This) ? FirstEffect.ReceiverCheck : FirstEffect.Other;
                }
                // A select only evaluates one arm; an address alone need not read its pointee.
                // Calls, allocation, dereferences and other reads can act or throw before this is checked.
                default: return FirstEffect.Other;
            }
        }
        var seen = new HashSet<HBlock>();
        HBlock block = method.Blocks[0];
        while (seen.Add(block) && seen.Count <= 512)
        {
            HBlock? next = null;
            foreach (HStmt statement in block.Statements)
            {
                FirstEffect effect;
                switch (statement)
                {
                    case HAssign { Target: HLocal local } assignment:
                        effect = Expression(assignment.Value);
                        if (effect == FirstEffect.None)
                        {
                            if (This(assignment.Value)) aliases.Add(local.Variable);
                            else aliases.Remove(local.Variable);
                        }
                        break;
                    case HAssign { Target: HField field } assignment:
                        // stfld checks the receiver after evaluating the RHS: no RHS call, allocation,
                        // throwing read or arithmetic may be moved behind a new callvirt null check.
                        effect = Expression(field.Object);
                        if (effect == FirstEffect.None) effect = Expression(assignment.Value);
                        if (effect == FirstEffect.None) effect = This(field.Object) ? FirstEffect.ReceiverCheck : FirstEffect.Other;
                        break;
                    case HEval evaluation: effect = Expression(evaluation.Expression); break;
                    case HReturn returned: return Expression(returned.Value) == FirstEffect.ReceiverCheck;
                    case HBranch branch: return Expression(branch.Condition) == FirstEffect.ReceiverCheck;
                    case HSwitch choice: return Expression(choice.Value) == FirstEffect.ReceiverCheck;
                    case HJump jump: next = jump.Target; continue;
                    default: return false;
                }
                if (effect != FirstEffect.None) return effect == FirstEffect.ReceiverCheck;
            }
            if (next == null) return false;
            block = next;
        }
        return false;
    }

    private sealed class Writer(HMethod method, Dictionary<object, int> members)
    {
        private readonly StringBuilder _key = new();
        private readonly Dictionary<HBlock, int> _blocks = [];
        private readonly List<HBlock> _order = [];
        private readonly Dictionary<HVar, int> _variables = [];
        private readonly Dictionary<HBlock, HashSet<HVar>> _reads = [], _writes = [];
        private readonly HashSet<HBlock> _declared = method.Blocks.ToHashSet();
        private HashSet<HVar> _used = [], _defined = [];
        private bool _valid = true, _anchor;
        private int _expressions;

        private void Atom(string? value)
        {
            if (value == null) { _key.Append("-;"); return; }
            _key.Append(value.Length).Append(':').Append(value).Append(';');
        }
        private void Number(long number) => Atom(number.ToString(CultureInfo.InvariantCulture));
        private void Type(TypeSig? type) => Atom(type?.Key);
        private void Types(TypeSig[] types) { Number(types.Length); foreach (TypeSig t in types) Type(t); }
        private void Member(object? value)
        {
            if (value == null) { Number(-1); return; }
            if (!members.TryGetValue(value, out int id)) { id = members.Count; members.Add(value, id); }
            Number(id);
        }
        private void Method(MethodDef? value) => Member(value);
        private void Field(FieldDef? value) => Member(value);

        private HBlock? EndOfEmptyJumps(HBlock block)
        {
            var seen = new HashSet<HBlock>();
            while (true)
            {
                if (!_declared.Contains(block) || !seen.Add(block)) return null;
                if (block.Statements is not [HJump jump]) return block;
                block = jump.Target;
            }
        }

        private IEnumerable<HBlock> Successors(HBlock block)
        {
            if (block.Statements.Count == 0) yield break;
            switch (block.Statements[^1])
            {
                case HJump jump: yield return jump.Target; break;
                case HBranch branch: yield return branch.WhenTrue; yield return branch.WhenFalse; break;
                case HSwitch choice:
                    foreach (HBlock target in choice.Targets) yield return target;
                    yield return choice.Default;
                    break;
            }
        }

        private void Target(HBlock target)
        {
            if (EndOfEmptyJumps(target) is not { } block || !_blocks.TryGetValue(block, out int id))
            { _valid = false; return; }
            Number(id);
        }

        public string? Write()
        {
            if (EndOfEmptyJumps(method.Blocks[0]) is not { } entry) return null;
            _blocks[entry] = 0;
            _order.Add(entry);
            for (int at = 0; at < _order.Count; at++)
                foreach (HBlock target in Successors(_order[at]))
                {
                    if (EndOfEmptyJumps(target) is not { } next) return null;
                    if (_blocks.TryAdd(next, _order.Count)) _order.Add(next);
                }
            // An unvisited real block is not silently omitted from a supposed complete proof.
            foreach (HBlock block in method.Blocks)
                if (EndOfEmptyJumps(block) is not { } resolved || !_blocks.ContainsKey(resolved)) return null;
            Method(method.Method);
            Number(_order.Count);
            foreach (HBlock block in _order)
            {
                if (block.Statements.Count == 0) return null;
                _used = []; _defined = [];
                Number(block.Statements.Count);
                for (int i = 0; i < block.Statements.Count; i++)
                {
                    HStmt statement = block.Statements[i];
                    bool terminal = statement is HReturn or HThrow or HJump or HBranch or HSwitch;
                    if (terminal != (i == block.Statements.Count - 1)) return null;
                    Statement(statement);
                    if (!_valid) return null;
                }
                _reads[block] = _used;
                _writes[block] = _defined;
            }
            return _anchor && AssignedOnEveryPath() ? _key.ToString() : null;
        }

        private void Variable(HVar variable, bool written)
        {
            if (!method.Locals.Contains(variable) || variable.Type == null) { _valid = false; return; }
            if (!_variables.TryGetValue(variable, out int id))
            { id = _variables.Count; _variables.Add(variable, id); }
            Number(id); Type(variable.Type); Number(variable.AddressTaken ? 1 : 0);
            if (!written && !_defined.Contains(variable)) _used.Add(variable);
        }

        private void Statement(HStmt statement)
        {
            Atom(statement.GetType().Name);
            switch (statement)
            {
                case HAssign assignment:
                    // Keep IL evaluation order in the key; a local target itself is not a read.
                    Expression(assignment.Target, written: assignment.Target is HLocal);
                    Expression(assignment.Value);
                    if (assignment.Target is HLocal local) _defined.Add(local.Variable);
                    break;
                case HEval evaluation: Expression(evaluation.Expression); break;
                case HReturn returned: Expression(returned.Value); break;
                case HThrow thrown:
                    if (thrown.Exception == null) { _valid = false; break; }
                    Expression(thrown.Exception); _anchor = true; break;
                case HJump jump: Target(jump.Target); break;
                case HBranch branch:
                    Expression(branch.Condition); Target(branch.WhenTrue); Target(branch.WhenFalse); break;
                case HSwitch choice:
                    Expression(choice.Value); Number(choice.Targets.Length);
                    foreach (HBlock target in choice.Targets) Target(target);
                    Target(choice.Default); break;
                default: _valid = false; break;
            }
        }

        private void Expressions(HExpr[] expressions, int depth)
        {
            Number(expressions.Length);
            foreach (HExpr expression in expressions) Expression(expression, depth: depth + 1);
        }

        private void Expression(HExpr? expression, bool written = false, int depth = 0)
        {
            if (expression == null) { Atom(null); return; }
            if (depth > 96 || ++_expressions > 32768) { _valid = false; return; }
            Atom(expression.GetType().Name); Type(expression.Type);
            void Child(HExpr? child) => Expression(child, depth: depth + 1);
            switch (expression)
            {
                case HConst constant:
                    Atom(constant.Value?.GetType().FullName);
                    switch (constant.Value)
                    {
                        case null: Atom(null); break;
                        case float f: Number(BitConverter.SingleToInt32Bits(f)); break;
                        case double d: Number(BitConverter.DoubleToInt64Bits(d)); break;
                        case string s: Atom(s); break;
                        case bool b: Number(b ? 1 : 0); break;
                        case char c: Number(c); break;
                        case byte or sbyte or short or ushort or int or uint or long or ulong:
                            Atom(Convert.ToString(constant.Value, CultureInfo.InvariantCulture)); break;
                        default: _valid = false; break;
                    }
                    break;
                case HLocal local: Variable(local.Variable, written); break;
                case HArg argument:
                    if (argument.Index < -1 || argument.Index >= method.Method.Parameters.Length ||
                        argument.Index == -1 && method.Method.IsStatic) _valid = false;
                    Number(argument.Index); break;
                case HField field:
                    _anchor = true; Field(field.Field); Type(field.DeclaringType); Child(field.Object); break;
                case HElement element:
                    _anchor = true; Child(element.Array); Child(element.Index); break;
                case HArrayLength length: _anchor = true; Child(length.Array); break;
                case HAddressOf address: Child(address.Target); break;
                case HDeref dereference: _anchor = true; Number(dereference.Unaligned ? 1 : 0); Child(dereference.Pointer); break;
                case HUnary unary: Number((int)unary.Op); Child(unary.Operand); break;
                case HBinary binary: Number((int)binary.Op); Child(binary.Left); Child(binary.Right); break;
                case HCompare comparison: Number((int)comparison.Op); Child(comparison.Left); Child(comparison.Right); break;
                case HConv conversion: Number((int)conversion.Kind); Child(conversion.Operand); break;
                case HCall call:
                    if (call.Alternatives.Count != 0 || ReferenceEquals(call.Method, method.Method) ||
                        call.DirectNativeCopy && (!ReferenceEquals(call.NativeCopyTarget, call.Method) ||
                            !DirectContract(call.Method) || call.ReceiverUnused || call.Virtual || call.Constrained != null ||
                            call.DeclaringType != null || call.MethodArguments.Length != 0 ||
                            !ReferenceEquals(call.This?.Type, call.Method.DeclaringType.Sig)))
                    { _valid = false; break; }
                    _anchor = true; Method(call.Method); Type(call.DeclaringType); Types(call.MethodArguments);
                    Number(call.Virtual ? 1 : 0); Type(call.Constrained); Method(call.ReceiverIndependentTarget); Method(call.NativeCopyTarget);
                    Number(call.NativeIndirectCdecl ? 1 : 0); Number(call.ReceiverIndependent ? 1 : 0);
                    Number(call.ElidedNativeReceiver ? 1 : 0);
                    Number(call.NativeArgumentMap?.Length ?? -1);
                    if (call.NativeArgumentMap != null) foreach (int index in call.NativeArgumentMap) Number(index);
                    Child(call.This); Expressions(call.Arguments, depth); break;
                case HIndirectCall call:
                    if (call.Operands.Length != call.ParameterTypes.Length + 1) { _valid = false; break; }
                    _anchor = true; Types(call.ParameterTypes); Expressions(call.Operands, depth); break;
                case HNewObject creation:
                    _anchor = true; Method(creation.Constructor); Type(creation.DeclaringType); Expressions(creation.Arguments, depth); break;
                case HNewArray array:
                    _anchor = true; Type(array.ElementType); Child(array.Length); break;
                case HTypeExpr typed:
                    Number((int)typed.Op); Type(typed.Target); Child(typed.Operand);
                    _anchor |= typed.Op is HTypeOp.Box or HTypeOp.UnboxAny or HTypeOp.IsInst or HTypeOp.CastClass or HTypeOp.Allocate or HTypeOp.StackAlloc;
                    break;
                case HMethodPointer pointer:
                    if (ReferenceEquals(pointer.Method, method.Method)) { _valid = false; break; }
                    Method(pointer.Method); Type(pointer.DeclaringType); Types(pointer.MethodArguments); Child(pointer.VirtualOn); break;
                case HMemberToken token:
                    Method(token.Method); Field(token.Field); Type(token.DeclaringType); Types(token.MethodArguments); break;
                case HCachedDelegate cache:
                    Child(cache.Cache); Child(cache.Creation); break;
                case HSelect selection:
                    Child(selection.Condition); Child(selection.WhenTrue); Child(selection.WhenFalse); break;
                // Even a nonthrowing remark denotes a native effect the comparison cannot prove.
                case HOpaque:
                default: _valid = false; break;
            }
        }

        private bool AssignedOnEveryPath()
        {
            var predecessors = _order.ToDictionary(b => b, _ => new List<HBlock>());
            foreach (HBlock block in _order)
                foreach (HBlock successor in Successors(block))
                    predecessors[EndOfEmptyJumps(successor)!].Add(block);
            var all = _variables.Keys.ToHashSet();
            var after = _order.ToDictionary(b => b, _ => new HashSet<HVar>(all));
            var incoming = _order.ToDictionary(b => b, _ => new HashSet<HVar>(all));
            bool changed = true;
            int budget = _order.Count * (all.Count + 1) + 1;
            while (changed && budget-- > 0)
            {
                changed = false;
                for (int i = 0; i < _order.Count; i++)
                {
                    HBlock block = _order[i];
                    var before = i == 0 ? new HashSet<HVar>() : new HashSet<HVar>(all);
                    if (i != 0)
                    {
                        if (predecessors[block].Count == 0) return false;
                        foreach (HBlock predecessor in predecessors[block]) before.IntersectWith(after[predecessor]);
                    }
                    incoming[block] = before;
                    var next = new HashSet<HVar>(before);
                    next.UnionWith(_writes[block]);
                    if (!next.SetEquals(after[block])) { after[block] = next; changed = true; }
                }
            }
            return !changed && _order.All(b => _reads[b].IsSubsetOf(incoming[b]));
        }
    }
}
