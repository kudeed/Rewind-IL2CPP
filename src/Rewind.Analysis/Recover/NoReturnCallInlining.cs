using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>Replace an original direct nonreturning call by its complete single-block throwing body.
/// The native unreachable sentinel is not an additional managed effect. Never invent a return or exception.</summary>
public static class NoReturnCallInlining
{
    public static int Run(HMethod caller, Function native, Func<MethodDef, HMethod?> bodyOf)
    {
        int count = 0;
        foreach (var block in caller.Blocks)
        {
            if (block.Statements.Count < 2 ||
                block.Statements[^1] is not HThrow { Exception: HOpaque { Text: "unreachable", Operands.Length: 0 } } sentinel ||
                block.Statements[^2] is not HEval { Expression: HCall call } invocation ||
                invocation.Address == 0 || invocation.Address != sentinel.Address) continue;
            MethodDef method = call.Method;
            if (method.IsStatic || method.IsConstructor || method.IsVirtual || method.IsAbstract || !method.ReturnType.IsVoid ||
                method.Address == 0 || method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition ||
                method.DeclaringType.IsValueType || !ReferenceEquals(method.DeclaringType, caller.Method.DeclaringType) ||
                call.This == null || call.Virtual || call.Constrained != null || call.NativeIndirectCdecl ||
                call.ElidedNativeReceiver || call.NativeArgumentMap != null || call.MethodArguments.Length != 0 ||
                call.Alternatives.Count != 0 || call.Arguments.Length != method.Parameters.Length ||
                method.Parameters.Any(p => p.Type is ByRefSig or PointerSig || p.Type.ContainsGenericParameter)) continue;
            var sites = native.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.Op == Op.Call &&
                n.Addr == invocation.Address && n.Aux is CallInfo { NoReturn: true, Indirect: false, Intrinsic: null } info &&
                info.Target == method.Address && n.Block?.Terminator is { Op: Op.Unreachable } term && term.Addr == sentinel.Address).ToArray();
            if (sites.Length != 1 || bodyOf(method) is not { Problems.Count: 0, Blocks.Count: 1, TryRegions.Count: 0 } body ||
                !ReferenceEquals(body.Method, method) || body.Blocks[0].Statements.Count == 0 ||
                body.Blocks[0].Statements[^1] is not HThrow { Exception: { } exception } ||
                body.Blocks[0].Statements.Take(body.Blocks[0].Statements.Count - 1).Any(s => s is not (HAssign or HEval))) continue;
            bool invalid = false;
            foreach (var statement in body.Blocks[0].Statements)
                FinallyFolding.Visit(statement, e =>
                {
                    invalid |= e is HOpaque or HMethodPointer or HCachedDelegate ||
                        e is HArg a && (a.Index < -1 || a.Index >= method.Parameters.Length) ||
                        e is HLocal l && !body.Locals.Contains(l.Variable);
                });
            if (invalid) continue;
            // Evaluate receiver and every original actual exactly once, left to right,
            // before any original callee effect, including unused actual arguments.
            var statements = new List<HStmt>();
            var arguments = new Dictionary<int, HVar>();
            void Capture(int formal, HExpr actual, TypeSig type)
            {
                HVar local = caller.NewLocal(type, "noReturnArg"); arguments.Add(formal, local);
                statements.Add(new HAssign(new HLocal(local) { Type = type }, HirCopy.Of(actual)) { Address = invocation.Address });
            }
            Capture(-1, call.This, call.DeclaringType ?? method.DeclaringType.Sig);
            for (int i = 0; i < call.Arguments.Length; i++) Capture(i, call.Arguments[i], method.Parameters[i].Type);
            var locals = body.Locals.ToDictionary(v => v, v => caller.NewLocal(v.Type, "noReturnLocal"));
            HExpr? Map(HExpr e) => e switch
            {
                HArg a => new HLocal(arguments[a.Index]) { Type = arguments[a.Index].Type },
                HLocal l => new HLocal(locals[l.Variable]) { Type = locals[l.Variable].Type },
                _ => null
            };
            foreach (var statement in body.Blocks[0].Statements.Take(body.Blocks[0].Statements.Count - 1))
            {
                HStmt copy = HirCopy.Of(statement, Map) ?? throw new InvalidDataException("Validated no-return body has an unsupported statement");
                copy.Address = invocation.Address; statements.Add(copy);
            }
            statements.Add(new HThrow(HirCopy.Of(exception, Map)) { Address = invocation.Address });
            block.Statements.RemoveRange(block.Statements.Count - 2, 2);
            block.Statements.AddRange(statements);
            caller.Notes.Add("Inlined complete proven nonreturning original body: " + method.FullName + " @0x" + method.Address.ToString("x"));
            count++;
        }
        return count;
    }
}
