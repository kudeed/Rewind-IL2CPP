using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Rewind.Output;

/// <summary>
/// Puts the initializers of fields and automatic properties back on their declarations where the C# decompiler
/// left them in the constructor.
///
/// "public float Volume { get; set; } = 10f;" is compiled as a store into the property's storage at the start
/// of every constructor, before the base class's constructor runs. The decompiler moves such stores back to the
/// declarations - one after the other, and stops at the first it cannot place. The storage of an automatic
/// property it places by the name inside the storage's name; where the names do not go together (a program
/// whose names were changed), that store stays, every one after it stays, and the constructor is written as
/// "Volume = 10f; base..ctor();": a call of the base constructor that is not the first thing is nothing C# has.
///
/// Here the stores a constructor has before that call go to the declarations: of an automatic property of the
/// class, or of a field of it, that has no initializer yet, given something that names no parameter, no local
/// and not the object itself - and only where every constructor that calls the base class's has the very same
/// stores there, as it does when they were initializers. What is left of the explicit call is then the first
/// statement, and is written as ": base(...)" again (or not at all, without arguments).
/// </summary>
internal static class ConstructorInitializers
{
    private static readonly bool Disabled = Environment.GetEnvironmentVariable("REWIND_NO_CONSTRUCTOR_INITIALIZERS") != null;

    /// <summary>How many initializers went back to their declarations.</summary>
    public static int Apply(AstNode tree)
    {
        if (Disabled) return 0;
        int moved = 0;
        foreach (TypeDeclaration type in tree.Descendants.OfType<TypeDeclaration>().ToList())
            moved += ApplyTo(type);
        return moved;
    }

    /// <summary>The statement "base..ctor(args)" or "this..ctor(args)" as the decompiler writes one that is not first.</summary>
    private static InvocationExpression? ExplicitCall(Statement statement, out bool toBase)
    {
        toBase = false;
        if (statement is not ExpressionStatement { Expression: InvocationExpression { Target: MemberReferenceExpression { MemberName: ".ctor", Target: var on } } call }) return null;
        if (on is BaseReferenceExpression) toBase = true;
        else if (on is not ThisReferenceExpression) return null;
        return call;
    }

    private static int ApplyTo(TypeDeclaration type)
    {
        if (type.ClassType is not (ClassType.Class or ClassType.Struct)) return 0;
        var constructors = new List<(ConstructorDeclaration Constructor, BlockStatement Body)>();
        foreach (ConstructorDeclaration constructor in type.Members.OfType<ConstructorDeclaration>())
            if (!constructor.HasModifier(Modifiers.Static) && constructor.Body is { } body)
                constructors.Add((constructor, body));
        if (constructors.Count == 0) return 0;

        // The constructors that run the initializers: all but those that go on to another constructor of the class.
        var running = new List<(ConstructorDeclaration Constructor, BlockStatement Body, int CallAt)>();
        foreach (var (c, body) in constructors)
        {
            if (c.Initializer is { ConstructorInitializerType: ConstructorInitializerType.This }) continue;
            int at = -1;
            bool chained = false;
            Statement[] statements = body.Statements.ToArray();
            for (int i = 0; i < statements.Length && at < 0; i++)
                if (ExplicitCall(statements[i], out bool toBase) != null)
                {
                    at = i;
                    chained = !toBase;
                }
            if (chained) continue;
            running.Add((c, body, at));
        }
        // Stores stand before an explicit call only; where one constructor has none, nothing was an initializer.
        if (running.Count == 0 || running.Any(r => r.CallAt <= 0)) return 0;
        // The stores each of them starts with, word for word the same, each to a declaration of this class that can
        // take it: as far as that goes (the decompiler too moves them one after the other, and stops at the first
        // it cannot place).
        int most = running.Min(r => r.CallAt);
        Statement[] first = running[0].Body.Statements.Take(most).ToArray();
        var targets = new List<(EntityDeclaration Declaration, VariableInitializer? Variable)>();
        var taken = new HashSet<AstNode>();
        int leading = 0;
        for (; leading < first.Length; leading++)
        {
            Statement statement = first[leading];
            string text = statement.ToString();
            int at = leading;
            if (running.Skip(1).Any(r => r.Body.Statements.ElementAt(at).ToString() != text)) break;
            if (statement is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var left, Right: var right } }) break;
            if (left is MemberReferenceExpression { Target: not ThisReferenceExpression }) break;
            if (left is not (IdentifierExpression or MemberReferenceExpression)) break;
            if (left.Annotation<MemberResolveResult>() is not { Member: { IsStatic: false } member }) break;
            if (!Plain(right)) break;
            (EntityDeclaration Declaration, VariableInitializer? Variable)? place = null;
            foreach (EntityDeclaration declared in type.Members)
            {
                if (declared is PropertyDeclaration { Getter.Body: null, Initializer: null } property && (property.Setter == null || property.Setter.Body == null) &&
                    property.GetSymbol() is IProperty symbol && member is IProperty && symbol.MemberDefinition.MetadataToken == member.MemberDefinition.MetadataToken)
                    place = (property, null);
                else if (declared is FieldDeclaration field && member is IField)
                    foreach (VariableInitializer variable in field.Variables)
                        if (variable.Initializer == null && variable.GetSymbol() is IField stored && stored.MemberDefinition.MetadataToken == member.MemberDefinition.MetadataToken)
                            place = (field, variable);
                if (place != null) break;
            }
            if (place == null || !taken.Add((AstNode?)place.Value.Variable ?? place.Value.Declaration)) break;
            targets.Add(place.Value);
        }
        if (leading == 0) return 0;
        first = first[..leading];

        // Moved: the first constructor's go to the declarations, the others' go away.
        for (int i = 0; i < first.Length; i++)
        {
            Expression value = ((AssignmentExpression)((ExpressionStatement)first[i]).Expression).Right;
            value.Remove();
            if (targets[i].Variable is { } variable) variable.Initializer = value;
            else ((PropertyDeclaration)targets[i].Declaration).Initializer = value;
        }
        foreach (var (_, body, _) in running)
            foreach (Statement statement in body.Statements.Take(leading).ToArray())
                statement.Remove();

        // The explicit call, now first: the constructor's initializer.
        foreach (var (constructor, body) in constructors)
        {
            if (body.Statements.FirstOrDefault() is not { } head || ExplicitCall(head, out bool toBase) is not { } call) continue;
            if (constructor.Initializer != null) continue;
            if (toBase && call.Arguments.Count == 0)
            {
                head.Remove();
                continue;
            }
            var initializer = new ConstructorInitializer { ConstructorInitializerType = toBase ? ConstructorInitializerType.Base : ConstructorInitializerType.This };
            foreach (Expression argument in call.Arguments.ToArray())
            {
                argument.Remove();
                initializer.Arguments.Add(argument);
            }
            initializer.CopyAnnotationsFrom(call);
            constructor.Initializer = initializer;
            head.Remove();
        }
        return first.Length;
    }

    /// <summary>What an initializer can be: nothing in it names a parameter, a local or the object being made.</summary>
    private static bool Plain(Expression value)
    {
        foreach (AstNode node in value.DescendantsAndSelf)
        {
            if (node is ThisReferenceExpression or BaseReferenceExpression) return false;
            if (node is IdentifierExpression identifier)
            {
                ResolveResult? named = identifier.GetResolveResult();
                if (named is ILVariableResolveResult) return false;
                if (named is MemberResolveResult { Member.IsStatic: false }) return false;
                if (identifier.Annotation<ILVariable>() != null) return false;
            }
        }
        return true;
    }
}
