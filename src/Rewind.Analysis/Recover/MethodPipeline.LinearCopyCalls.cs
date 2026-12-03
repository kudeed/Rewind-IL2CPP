using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    private sealed record CompleteLinearCall(HCall Call, MethodDef Method, Node Native, ulong Site, ulong Target);
    private sealed record CompleteLinearBody(HMethod Body, CompleteCopyBody Summary);
    private readonly Dictionary<(ulong Address, MethodDef Method), CompleteLinearBody> _completeLinearBodies = [];
    private int _completeLinearDepth;

    private bool LinearCopyCandidate(MethodDef method, bool initializersEstablished = false)
    {
        if (!CompleteBodyIdentity.Eligible(method, initializersEstablished) || method.IsConstructor || method.IsVirtual ||
            !method.IsStatic && !method.DeclaringType.IsValueType && !CompleteBodyIdentity.DirectContract(method) ||
            method.ReturnType is ByRefSig or PointerSig ||
            !_program.Model.MethodsByAddress.TryGetValue(method.Address, out var registered) ||
            registered.Count != 1 || !ReferenceEquals(registered[0], method) ||
            _program.Model.Image is not ElfImage image ||
            !image.TryGetLsdaFreeUnwindRange(method.Address, out FunctionRange range) ||
            range.Chained || range.Start != method.Address || range.End <= range.Start ||
            range.End - range.Start > 128 || _program.RangeOf(method.Address) is not { Chained: false } actual ||
            actual.Start != range.Start || actual.End != range.End) return false;
        var abi = _program.Abi.For(method, [], []);
        return abi.Known && !abi.UsesFullySharedRuntime;
    }

    // The eventual HCall must still be this exact builder-produced expression, selected from one
    // actual native instruction. A subsequently invented call or a same-name declaration is no proof.
    private List<CompleteLinearCall> CaptureCompleteLinearCalls(HirBuilder builder, HMethod body,
        Function function, CompleteNativeCall[] originals)
    {
        var result = new List<CompleteLinearCall>();
        var calls = function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.Op == Op.Call)
            .GroupBy(n => n.Addr).ToDictionary(g => g.Key, g => g.ToArray());
        foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
        {
            HCall? call = LinearCallExpression(statement);
            if (call == null || !LinearCallShape(call) || !LinearCopyCandidate(call.Method, initializersEstablished: true) ||
                !calls.TryGetValue(statement.Address, out Node[]? nodes) || nodes.Length != 1 ||
                nodes[0].Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } native ||
                native.Target != call.Method.Address ||
                !builder.ChosenCalls.TryGetValue(nodes[0], out var selected) ||
                !ReferenceEquals(selected.Method, call.Method) || selected.Shift != 0 ||
                !selected.Abi.Known || selected.Abi.UsesFullySharedRuntime ||
                !builder.ChosenCallGenericArguments.TryGetValue(nodes[0], out var arguments) ||
                arguments.Classes.Length != 0 || arguments.Methods.Length != 0 ||
                originals.Count(c => c.Site == statement.Address && c.Target == native.Target &&
                    !c.Indirect && !c.NoReturn && c.Intrinsic == null && !c.ClassInitialization) != 1 ||
                !builder.PreservesCopyInitializersBefore(body, nodes[0], call)) continue;
            result.Add(new(call, call.Method, nodes[0], statement.Address, native.Target));
        }
        return result;
    }

    private static HCall? LinearCallExpression(HStmt statement) => statement switch
    {
        HEval { Expression: HCall call } => call,
        HAssign { Target: HLocal, Value: HCall call } => call,
        HReturn { Value: HCall call } => call,
        _ => null,
    };

    private static bool LinearCallShape(HCall call) =>
        !call.Virtual && call.Constrained == null && !call.ReceiverUnused &&
        (!call.DirectNativeCopy || ReferenceEquals(call.NativeCopyTarget, call.Method) && CompleteBodyIdentity.DirectContract(call.Method)) &&
        call.DeclaringType == null && call.MethodArguments.Length == 0 && call.Alternatives.Count == 0 &&
        call.Arguments.Length == call.Method.Parameters.Length &&
        call.Arguments.Where((argument, index) => argument.Type?.Key != call.Method.Parameters[index].Type.Key).Any() == false &&
        call.Type?.Key == call.Method.ReturnType.Key &&
        (call.Method.IsStatic ? call.This == null :
            call.This?.Type?.Key == call.Method.DeclaringType.Sig.Key &&
            call.This is HArg or HLocal or HField or HElement or HDeref);

    private void RememberCompleteLinearBody(ulong address, MethodDef method, MethodInst? binding,
        HMethod body, CompleteCopyBody summary, CompleteNativeCall[] originals)
    {
        if (address != method.Address || binding != null || !LinearCopyCandidate(method, initializersEstablished: true) ||
            originals.Any(c => c.ClassInitialization) || body.Blocks.Count != 1 ||
            body.Blocks[0].Scope != -1 || body.Blocks[0].Statements.Count is < 1 or > 48 ||
            body.Blocks[0].Statements[^1] is not HReturn ||
            body.Blocks[0].Statements.Take(body.Blocks[0].Statements.Count - 1)
                .Any(s => s is not (HAssign or HEval)) ||
            body.Locals.Count > 48) return;
        // A reference receiver is a value, not the address of the variable holding that value.
        // Admit class leaves only after their entire body has proved ordinary reads of this,
        // with the original first receiver observation and no call, write or other effect.
        if (!method.IsStatic && !method.DeclaringType.IsValueType &&
            (originals.Length != 0 || !OrdinaryNativeCopyReads(address) ||
             !CompleteCopyReadSnapshots.ClassReadLeaf(body) ||
             !CompleteBodyIdentity.ChecksReceiverFirst(body, _completeReceiverChecks))) return;
        _completeLinearBodies[(address, method)] = new(body, summary);
    }

    // Used only by complete-copy comparison. The emitted game method is untouched. Each small
    // callee first passes the same complete native/HIR/dependency proof as a full copy. We then
    // substitute its whole straight-line body, including every downstream call and memory effect.
    private Dictionary<(ulong Site, ulong Target), CompleteCopyBody> ExpandCompleteLinearCalls(
        HMethod body, List<CompleteLinearCall> candidates, HirBuilder builder)
    {
        var expanded = new Dictionary<(ulong, ulong), CompleteCopyBody>();
        int budget = 32;
        foreach (CompleteLinearCall original in candidates)
        {
            if (budget == 0 || !LinearCallShape(original.Call) ||
                !ReferenceEquals(original.Call.Method, original.Method) ||
                !builder.PreservesCopyInitializersBefore(body, original.Native, original.Call)) continue;
            var occurrences = body.Blocks.SelectMany(block => block.Statements.Select(statement => (block, statement)))
                .Where(p => ReferenceEquals(LinearCallExpression(p.statement), original.Call)).ToArray();
            if (occurrences.Length != 1) continue;
            if (_completeLinearDepth >= 4) continue;
            CompleteCopyBody? summary;
            _completeLinearDepth++;
            try { summary = CompleteBody(original.Target, original.Method, false, false); }
            finally { _completeLinearDepth--; }
            if (summary == null || !_completeLinearBodies.TryGetValue((original.Target, original.Method), out var proved) ||
                proved.Summary != summary) continue;
            var (block, statement) = occurrences[0];
            List<HStmt>? replacement = SubstituteCompleteLinearCall(body, statement, original.Call, proved.Body);
            if (replacement == null) continue;
            int position = block.Statements.IndexOf(statement);
            block.Statements.RemoveAt(position);
            block.Statements.InsertRange(position, replacement);
            expanded.Add((original.Site, original.Target), summary);
            budget--;
        }
        // The same ordinary cleanup runs on both sides, even if only one contained an out-of-line
        // call. It may remove local copy temporaries; it does not waive a different effect or branch.
        HirCleanup.Run(body);
        return expanded;
    }

    private List<HStmt>? SubstituteCompleteLinearCall(HMethod caller, HStmt statement, HCall call, HMethod callee)
    {
        HReturn returned = (HReturn)callee.Blocks[0].Statements[^1];
        if (call.Method.ReturnType.IsVoid != (returned.Value == null) ||
            returned.Value != null && returned.Value.Type?.Key != call.Method.ReturnType.Key ||
            statement is HAssign assign && assign.Target.Type?.Key != call.Method.ReturnType.Key ||
            statement is HReturn && caller.Method.ReturnType.Key != call.Method.ReturnType.Key) return null;

        var result = new List<HStmt>();
        var variables = new Dictionary<HVar, HVar>();
        var parameters = new Dictionary<int, HExpr>();
        var exposedLocals = new HashSet<HVar>();
        var exposedArguments = new HashSet<int>();
        var mutableParameters = new HashSet<int>();
        static HExpr Root(HExpr value)
        {
            while (value is HField { Object: { } owner }) value = owner;
            return value;
        }
        void Exposed(HExpr location)
        {
            if (Root(location) is HLocal local) exposedLocals.Add(local.Variable);
            else if (Root(location) is HArg argument) exposedArguments.Add(argument.Index);
        }
        foreach (HStmt operation in caller.Blocks.SelectMany(block => block.Statements))
            FinallyFolding.Visit(operation, expression =>
            {
                if (expression is HAddressOf address) Exposed(address.Target);
                else if (expression is HCall { This: { } receiver } && receiver.Type?.IsValueType == true) Exposed(receiver);
            });
        bool validArguments = true;
        foreach (HStmt operation in callee.Blocks[0].Statements)
        {
            if (operation is HAssign assigned && Root(assigned.Target) is HArg changed) mutableParameters.Add(changed.Index);
            FinallyFolding.Visit(operation, expression =>
            {
                if (expression is HAddressOf addressed && Root(addressed.Target) is HArg addressArgument)
                    mutableParameters.Add(addressArgument.Index);
                else if (expression is HCall { This: { } receiver } && receiver.Type?.IsValueType == true && Root(receiver) is HArg receiverArgument)
                    mutableParameters.Add(receiverArgument.Index);
                if (expression is HArg argument &&
                    (argument.Index < (call.Method.IsStatic ? 0 : -1) || argument.Index >= call.Arguments.Length)) validArguments = false;
            });
        }
        if (!validArguments) return null;
        bool Stable(HExpr value) => value switch
        {
            HConst => true,
            HLocal local => !local.Variable.AddressTaken && !exposedLocals.Contains(local.Variable),
            HArg argument => !exposedArguments.Contains(argument.Index),
            _ => false,
        };
        HExpr Capture(HExpr value, TypeSig type)
        {
            HVar local = caller.NewLocal(type, "copyInput");
            var location = new HLocal(local) { Type = type };
            result.Add(new HAssign(location, HirCopy.Of(value)) { Address = statement.Address });
            return new HLocal(local) { Type = type };
        }
        // Taking the value receiver's address has the same position in evaluation order as the
        // original managed call. It is an alias, never a copy of the struct being modified.
        if (call.This != null)
        {
            TypeSig owner = call.Method.DeclaringType.Sig;
            if (!owner.IsValueType)
            {
                // Capture the object value once at the call site, before any argument. Taking
                // the address of its local/field would instead let a later write change this.
                parameters[-1] = Capture(call.This, owner);
            }
            // A local/argument is the storage itself; no receiver value is reloaded by reusing
            // its location. Other address computations stay captured once at the original site.
            else if (call.This is HLocal or HArg) parameters[-1] = HirCopy.Of(call.This);
            else
            {
                TypeSig pointer = _program.Model.Sigs.ByRef(owner);
                HExpr address = Capture(new HAddressOf(HirCopy.Of(call.This)) { Type = pointer }, pointer);
                parameters[-1] = new HDeref(address) { Type = owner };
            }
        }
        for (int i = 0; i < call.Arguments.Length; i++)
            parameters[i] = !mutableParameters.Contains(i) && Stable(call.Arguments[i])
                ? HirCopy.Of(call.Arguments[i]) : Capture(call.Arguments[i], call.Method.Parameters[i].Type);
        foreach (HVar local in callee.Locals)
        {
            HVar copy = caller.NewLocal(local.Type, "copyLocal");
            copy.AddressTaken = local.AddressTaken;
            variables.Add(local, copy);
        }
        HExpr? Replace(HExpr expression) => expression switch
        {
            HArg argument when parameters.TryGetValue(argument.Index, out HExpr? boundValue) => HirCopy.Of(boundValue),
            HLocal local when variables.TryGetValue(local.Variable, out HVar? variable) => new HLocal(variable) { Type = local.Type },
            _ => null,
        };
        foreach (HStmt operation in callee.Blocks[0].Statements.Take(callee.Blocks[0].Statements.Count - 1))
        {
            HStmt copy = HirCopy.Of(operation, Replace)!;
            copy.Address = statement.Address;
            result.Add(copy);
        }
        HExpr? returnValue = returned.Value == null ? null : HirCopy.Of(returned.Value, Replace);
        HStmt? last = statement switch
        {
            HAssign assignment when returnValue != null => new HAssign(HirCopy.Of(assignment.Target), returnValue),
            HReturn => new HReturn(returnValue),
            HEval when returnValue != null => new HEval(returnValue),
            _ => null,
        };
        if (last != null) { last.Address = statement.Address; result.Add(last); }
        return result;
    }
}
