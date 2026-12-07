using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

// One original, effectful initialization operation. Its type token is a value,
// but evaluating RunClassConstructor is never treated as pure or non-throwing.
internal sealed class ManagedValueReadInitialization
{
    internal HEval Statement { get; }
    internal MethodDef FrameworkMethod { get; }
    internal TypeSig Target { get; }
    internal Func<bool> Current { get; }

    private ManagedValueReadInitialization(HEval statement, MethodDef frameworkMethod, TypeSig target, Func<bool> current)
    { Statement = statement; FrameworkMethod = frameworkMethod; Target = target; Current = current; }

    internal static bool Shape(Il2CppModel model, HEval statement, out HCall call, out HTypeExpr token)
    {
        call = null!; token = null!;
        if (statement.Expression is not HCall found || found.This != null || found.Virtual ||
            found.Constrained != null || found.ReceiverIndependentTarget != null || found.UnusedAddressReceiver != null ||
            found.Alternatives.Count != 0 || found.MethodArguments.Length != 0 ||
            found.Arguments is not [HTypeExpr { Op: HTypeOp.TypeToken, Operand: null } type] ||
            !ReferenceEquals(FrameworkClassConstructor.MethodFor(model), found.Method) ||
            found.Method is not { IsStatic: true, IsVirtual: false, IsAbstract: false, HasSlot: false,
                IsGenericDefinition: false, Parameters: [var parameter] } method ||
            (method.Flags & MethodDef.AccessMask) != 6 || !method.ReturnType.IsVoid ||
            !ReferenceEquals(found.Type, method.ReturnType) || parameter.Position != 0 ||
            !ReferenceEquals(type.Type, parameter.Type) ||
            found.DeclaringType != null && !ReferenceEquals(found.DeclaringType, method.DeclaringType.Sig) ||
            type.Target is not TypeDefSig { Definition.IsGenericDefinition: false } target ||
            target.Definition.Index < 0 || target.Definition.Index >= model.Types.Length ||
            !ReferenceEquals(model.Types[target.Definition.Index], target.Definition)) return false;
        call = found; token = type; return true;
    }

    internal static ManagedValueReadInitialization? Capture(Il2CppModel model, HMethod body, HEval statement,
        UnusedMethodInfoInput.ReadBoundaryInitializationEdge native, Func<MethodDef, TypeSig, Func<bool>?> metadata)
    {
        if (!Shape(model, statement, out HCall call, out HTypeExpr token) || statement.Address != native.Address ||
            body.Blocks.Where(b => b.Statements.Contains(statement)).ToArray() is not [var block] ||
            body.Blocks.Count(b => ReferenceEquals(b, block)) != 1 || block.Statements.Count(s => ReferenceEquals(s, statement)) != 1 ||
            body.Blocks.Sum(b => b.Statements.OfType<HEval>().Count(s => s.Address == native.Address)) != 1 ||
            metadata(call.Method, token.Target) is not { } currentMetadata || !native.Current()) return null;
        MethodDef owner = body.Method, method = call.Method;
        TypeSig target = token.Target; int scope = block.Scope;
        HExpr[] arguments = call.Arguments; TypeSig[] methodArguments = call.MethodArguments;
        List<MethodDef> alternatives = call.Alternatives;
        TypeSig? declaring = call.DeclaringType;
        bool Current() => ReferenceEquals(body.Method, owner) && body.Blocks.Count(b => ReferenceEquals(b, block)) == 1 &&
            body.Blocks.Sum(b => b.Statements.Count(s => ReferenceEquals(s, statement))) == 1 && block.Scope == scope &&
            body.Blocks.Sum(b => b.Statements.OfType<HEval>().Count(s => s.Address == native.Address)) == 1 &&
            block.Statements.Contains(statement) && statement.Address == native.Address &&
            ReferenceEquals(statement.Expression, call) && ReferenceEquals(call.Arguments, arguments) &&
            ReferenceEquals(call.MethodArguments, methodArguments) && ReferenceEquals(call.Alternatives, alternatives) &&
            ReferenceEquals(call.DeclaringType, declaring) && ReferenceEquals(call.Method, method) &&
            arguments.Length == 1 && ReferenceEquals(arguments[0], token) && ReferenceEquals(token.Target, target) &&
            Shape(model, statement, out HCall now, out HTypeExpr currentToken) && ReferenceEquals(now, call) &&
            ReferenceEquals(currentToken, token) && currentMetadata() && native.Current();
        return Current() ? new(statement, method, target, Current) : null;
    }

    internal static bool Same(ManagedValueReadInitialization? left, ManagedValueReadInitialization? right) =>
        left == null ? right == null : right != null && ReferenceEquals(left.FrameworkMethod, right.FrameworkMethod) &&
            ReferenceEquals(left.Target, right.Target) && left.Current() && right.Current();
}
