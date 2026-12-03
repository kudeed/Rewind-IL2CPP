using System.Reflection.Metadata.Ecma335;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.IL.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Rewind.Output;

/// <summary>
/// Finds iterators the C# decompiler rebuilt wrongly: "yield return" code whose state can never change.
///
/// The decompiler turns an iterator's state machine back into "yield return" by following the state field
/// through MoveNext. Where it cannot follow it all the way, it may still go on: the state field becomes an
/// ordinary variable, the writes that advanced it are dropped as part of the machine, and what is left switches
/// on a variable nothing ever changes - the first "yield return" again and again, for ever. Such a body is
/// detected here (a switch on a local that, through the copies made of it, is only ever given its first value),
/// and the method is then written as the compiler made it: the few statements that create the state machine, and
/// the state machine as a class, which say exactly what the recovered code does. Likewise a rebuilt iterator that
/// is no C#: one that needs pointers ("unsafe" and "yield" do not go together), and "yield return" that ended up
/// in a lambda (the lambda held a pasted-in copy of an iterator's first statements).
/// </summary>
internal static class IteratorCheck
{
    /// <summary>
    /// The methods (by metadata token) whose rebuilt "yield return" body is not to be used; null when one of
    /// them cannot be named, and only the whole type as state machines will do.
    /// </summary>
    public static List<int>? Unfit(AstNode tree)
    {
        var tokens = new List<int>();
        foreach (AstNode body in tree.Descendants.Where(n => n is BlockStatement && n.Parent is EntityDeclaration or Accessor))
        {
            if (!body.Descendants.Any(n => n is YieldReturnStatement or YieldBreakStatement)) continue;
            bool pointers = Unsafe(body.Parent!);
            if (!pointers && !Stuck((BlockStatement)body)) continue;
            if (body.Parent!.GetSymbol() is not IMethod { MetadataToken.IsNil: false } method) return null;
            tokens.Add(MetadataTokens.GetToken(method.MetadataToken));
        }
        return tokens;
    }

    /// <summary>Whether the declaration, or the property or event an accessor belongs to, is marked "unsafe".</summary>
    private static bool Unsafe(AstNode declaration) =>
        (declaration as EntityDeclaration ?? declaration.Parent as EntityDeclaration) is { } entity && entity.HasModifier(Modifiers.Unsafe);

    /// <summary>"yield" inside a lambda or an anonymous method: nothing C# allows.</summary>
    public static bool YieldsInAnonymousFunction(AstNode tree) =>
        tree.Descendants.Any(n => n is YieldReturnStatement or YieldBreakStatement &&
                                  n.Ancestors.Any(a => a is LambdaExpression or AnonymousMethodExpression));

    /// <summary>
    /// Takes out the iterator classes nothing in the type names any more. Where every method keeps the C#
    /// decompiler's "yield return" but the listed ones, all state machine classes are written first; those of the
    /// methods that were turned back are then left over.
    /// </summary>
    public static void RemoveUnusedMachines(AstNode tree)
    {
        foreach (TypeDeclaration machine in tree.Descendants.OfType<TypeDeclaration>().Where(t => IsIteratorClass(t)).ToList())
        {
            bool named = false;
            foreach (AstNode n in tree.Descendants)
            {
                string? name = n switch
                {
                    SimpleType s => s.Identifier,
                    MemberType m => m.MemberName,
                    _ => null,
                };
                if (name != machine.Name || n.Ancestors.Contains(machine)) continue;
                named = true;
                break;
            }
            if (!named) machine.Remove();
        }
    }

    /// <summary>A class the compiler made for an iterator: "&lt;Name&gt;d__7", with the state it is in.</summary>
    private static bool IsIteratorClass(TypeDeclaration t) =>
        t.Name.StartsWith('<') && t.Name.Contains(">d__", StringComparison.Ordinal) && t.ClassType == ClassType.Class &&
        t.Members.OfType<FieldDeclaration>().Any(f => f.Variables.Any(v => v.Name == "<>1__state")) &&
        t.Members.OfType<MethodDeclaration>().Any(m => m.Name == "MoveNext" && m.ReturnType is ICSharpCode.Decompiler.CSharp.Syntax.PrimitiveType { Keyword: "bool" });

    private static bool Stuck(BlockStatement body)
    {
        // Every local's declarations (with what they start as) and other assignments.
        var starts = new Dictionary<string, Expression?>();
        var assigned = new HashSet<string>();
        foreach (AstNode n in body.Descendants)
        {
            switch (n)
            {
                case VariableInitializer v when v.Parent is VariableDeclarationStatement:
                    if (!starts.TryAdd(v.Name, v.Initializer)) assigned.Add(v.Name);
                    break;
                case AssignmentExpression { Left: IdentifierExpression target }:
                    assigned.Add(target.Identifier);
                    break;
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement, Expression: IdentifierExpression changed }:
                    assigned.Add(changed.Identifier);
                    break;
                case DirectionExpression { Expression: IdentifierExpression handed }:
                    assigned.Add(handed.Identifier);
                    break;
                case ForeachStatement each:
                    foreach (SingleVariableDesignation one in each.VariableDesignation.DescendantsAndSelf.OfType<SingleVariableDesignation>())
                        assigned.Add(one.Identifier);
                    break;
                case CatchClause { VariableName: { Length: > 0 } caught }:
                    assigned.Add(caught);
                    break;
            }
        }

        // A local read that was never given anything (not even a first value): the state the writes were dropped from.
        foreach (var (name, start) in starts)
            if (start == null && !assigned.Contains(name) &&
                body.Descendants.OfType<IdentifierExpression>().Any(id => id.Identifier == name))
                return true;

        foreach (SwitchStatement s in body.Descendants.OfType<SwitchStatement>())
        {
            // Through casts and the copies made of it ("int num = num2"), back to where the value comes from.
            Expression e = s.Expression;
            for (int depth = 0; depth < 8; depth++)
            {
                while (e is CastExpression c) e = c.Expression;
                while (e is ParenthesizedExpression p) e = p.Expression;
                if (e is not IdentifierExpression id || !starts.TryGetValue(id.Identifier, out Expression? start) || assigned.Contains(id.Identifier)) break;
                if (start is IdentifierExpression or CastExpression or ParenthesizedExpression)
                {
                    e = start;
                    continue;
                }
                // Given its first value and nothing else, ever: a constant or "default".
                if (start == null || start is PrimitiveExpression or DefaultValueExpression || start is NullReferenceExpression) return true;
                break;
            }
        }
        // Some recovered MoveNext bodies dispatch with ifs rather than a switch. When
        // ILSpy drops the state writes, the surviving outer int defaults to zero and
        // is copied into each loop iteration. Keep the original compiler state class
        // for this bounded pattern: an immutable outer int, 0/1 equality dispatch,
        // and an unconditional while containing yields. Single configuration tests,
        // mutable locals, calls/fields and comparisons outside such a loop do not qualify.
        var dispatch = new Dictionary<(string Name, WhileStatement Loop), HashSet<int>>();
        foreach (IfElseStatement branch in body.Descendants.OfType<IfElseStatement>())
        {
            if (Unwrap(branch.Condition) is not BinaryOperatorExpression comparison ||
                comparison.Operator is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality) ||
                comparison.Left is not Expression leftOperand || comparison.Right is not Expression rightOperand) continue;
            Expression left = Unwrap(leftOperand), right = Unwrap(rightOperand);
            if (left is PrimitiveExpression) (left, right) = (right, left);
            if (right is not PrimitiveExpression { Value: int value } || value < 0) continue;
            string? root = null;
            Expression current = left;
            for (int depth = 0; depth < 8; depth++)
            {
                current = Unwrap(current);
                if (current is not IdentifierExpression id || assigned.Contains(id.Identifier) ||
                    !starts.TryGetValue(id.Identifier, out Expression? initial) || initial == null) break;
                initial = Unwrap(initial);
                if (initial is IdentifierExpression) { current = initial; continue; }
                if (initial is DefaultValueExpression or PrimitiveExpression { Value: int }) root = id.Identifier;
                break;
            }
            if (root == null) continue;
            var declaration = body.Statements.OfType<VariableDeclarationStatement>()
                .SingleOrDefault(d => d.Type.ToString() == "int" && d.Variables.Any(v => v.Name == root));
            if (declaration == null) continue;
            WhileStatement? loop = null;
            for (AstNode? parent = branch.Parent; parent != null && parent != body; parent = parent.Parent)
                if (parent is WhileStatement found) { loop = found; break; }
            if (loop == null || Unwrap(loop.Condition) is not PrimitiveExpression { Value: true } ||
                !loop.Descendants.Any(n => n is YieldReturnStatement)) continue;
            var key = (root, loop);
            if (!dispatch.TryGetValue(key, out HashSet<int>? states)) dispatch.Add(key, states = new());
            states.Add(value);
            if (states.Contains(0) && states.Contains(1)) return true;
        }
        return false;
    }

    private static Expression Unwrap(Expression expression)
    {
        while (true)
        {
            if (expression is CastExpression cast) expression = cast.Expression;
            else if (expression is ParenthesizedExpression parentheses) expression = parentheses.Expression;
            else return expression;
        }
    }
}

/// <summary>
/// The C# decompiler's own step that turns an iterator back into "yield return", for every method but the listed
/// ones. The decompiler it stands in is set to write state machines as classes (so that none is left out of the
/// output); for the methods not listed the step is run as if it were not.
/// </summary>
internal sealed class SelectiveYield(IILTransform inner, HashSet<int> skip) : IILTransform
{
    public void Run(ILFunction function, ILTransformContext context)
    {
        if (function.Method is { MetadataToken.IsNil: false } method && skip.Contains(MetadataTokens.GetToken(method.MetadataToken))) return;
        bool before = context.Settings.YieldReturn;
        context.Settings.YieldReturn = true;
        try
        {
            inner.Run(function, context);
        }
        finally
        {
            context.Settings.YieldReturn = before;
        }
    }
}
