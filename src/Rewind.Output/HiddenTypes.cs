using System.Reflection.Metadata;
using System.Text;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Rewind.Output;

/// <summary>
/// Declares the nested types that C# names and does not declare, and names the types the C# decompiler could
/// not find by the name an attribute gives them.
///
/// The classes and structs the compiler makes (an iterator's or an async method's state machine, a closure) are
/// left out of the output: every use of them is expected to become "yield return", "await" or a lambda again.
/// Where a use stays as it is, the decompiler writes the type after all - if it sees the use. It looks for one
/// right after it has written a member, when the variables of that member are not declared yet: a state machine
/// struct that is only filled in field by field ("stateMachine.builder = ...; stateMachine.state = -1;") is
/// named by nothing but the declaration added later, and stays undeclared. Such a type is decompiled on its own
/// here and put into the type it is nested in.
///
/// An attribute names a type as text ("[AsyncStateMachine(typeof(...))]" keeps "Outer+Inner"), with a backslash
/// before each character of a name that the text form uses for something else ("+", ",", "[", "]", "*", "&amp;").
/// The decompiler reads that text without taking the backslashes off, finds no such type and writes the text as
/// it is. With them taken off the name is that of a nested type of the class at hand, which is then written.
/// </summary>
internal static class HiddenTypes
{
    private static readonly bool Disabled = Environment.GetEnvironmentVariable("REWIND_NO_HIDDEN_TYPES") != null;

    /// <summary>How many types were declared, and how many names in attributes were put right.</summary>
    public static (int Declared, int Named) Apply(SyntaxTree tree, CSharpDecompiler decompiler)
    {
        if (Disabled) return (0, 0);
        int named = FixEscapedNames(tree);
        int declared = 0;
        // (A type put in may name further ones: until nothing is added, a few rounds at most.)
        for (int round = 0; round < 8; round++)
        {
            int added = DeclareOnce(tree, decompiler);
            if (added == 0) break;
            declared += added;
        }
        return (declared, named);
    }

    private static int Token(IEntity entity) => System.Reflection.Metadata.Ecma335.MetadataTokens.GetToken(entity.MetadataToken);

    private static int DeclareOnce(SyntaxTree tree, CSharpDecompiler decompiler)
    {
        var declared = new Dictionary<int, TypeDeclaration>();
        foreach (TypeDeclaration t in tree.Descendants.OfType<TypeDeclaration>())
            if (t.GetSymbol() is ITypeDefinition { MetadataToken.IsNil: false } symbol)
                declared.TryAdd(Token(symbol), t);
        if (declared.Count == 0) return 0;

        // The types nested in the ones the tree declares that it does not declare, by name ...
        var missing = new Dictionary<string, List<ITypeDefinition>>(StringComparer.Ordinal);
        foreach (TypeDeclaration t in declared.Values)
        {
            if (t.GetSymbol() is not ITypeDefinition symbol) continue;
            foreach (ITypeDefinition nested in symbol.NestedTypes)
            {
                if (nested.MetadataToken.IsNil || declared.ContainsKey(Token(nested))) continue;
                if (!missing.TryGetValue(nested.Name, out List<ITypeDefinition>? list)) missing[nested.Name] = list = [];
                list.Add(nested);
            }
        }
        if (missing.Count == 0) return 0;

        // ... and those of them the tree names as a type: written out where a variable is declared, an object
        // made, a cast written. (A name that is known to mean another type is that one.)
        var wanted = new List<ITypeDefinition>();
        var seen = new HashSet<int>();
        foreach (AstNode node in tree.Descendants)
        {
            string? name = node switch
            {
                SimpleType s => s.Identifier,
                MemberType m => m.MemberName,
                _ => null,
            };
            if (name == null || !missing.TryGetValue(name, out List<ITypeDefinition>? candidates)) continue;
            ITypeDefinition? meant = (node.GetResolveResult() as TypeResolveResult)?.Type.GetDefinition();
            foreach (ITypeDefinition candidate in candidates)
            {
                if (meant != null && (meant.MetadataToken.IsNil || Token(meant) != Token(candidate))) continue;
                if (meant == null && candidates.Count != 1) continue;
                if (seen.Add(Token(candidate))) wanted.Add(candidate);
            }
        }

        int added = 0;
        foreach (ITypeDefinition type in wanted)
        {
            // Into the type it is nested in, which must be in the tree (now, or after the round that puts it there).
            if (type.DeclaringTypeDefinition is not { } outer || !declared.TryGetValue(Token(outer), out TypeDeclaration? parent)) continue;
            // (An enum's, a delegate's place cannot hold types.)
            if (parent.ClassType is not (ClassType.Class or ClassType.Struct or ClassType.Interface or ClassType.RecordClass or ClassType.RecordStruct)) continue;
            TypeDeclaration? made;
            try
            {
                SyntaxTree part = decompiler.Decompile((EntityHandle)type.MetadataToken);
                made = part.Descendants.OfType<TypeDeclaration>().FirstOrDefault(t => t.GetSymbol() is ITypeDefinition s && Token(s) == Token(type));
            }
            catch (Exception)
            {
                continue;
            }
            if (made == null) continue;
            made.Remove();
            // (Nested types stand first in a type, as the decompiler writes them.)
            AstNode? first = parent.Members.FirstOrDefault();
            if (first != null) parent.Members.InsertBefore((EntityDeclaration)first, made);
            else parent.Members.Add(made);
            declared[Token(type)] = made;
            added++;
        }
        return added;
    }

    /// <summary>
    /// "typeof(\]\[\[)" in an attribute: the name with the backslashes of its text form still on it. Written as the
    /// type of that name (backslashes off) nested in a type the attribute stands in, if there is exactly one.
    /// </summary>
    private static int FixEscapedNames(SyntaxTree tree)
    {
        int fixedNames = 0;
        foreach (TypeOfExpression typeOf in tree.Descendants.OfType<TypeOfExpression>().ToList())
        {
            if (typeOf.Type is not SimpleType { TypeArguments.Count: 0 } written || written.Identifier.IndexOf('\\') < 0) continue;
            if (!typeOf.Ancestors.Any(a => a is ICSharpCode.Decompiler.CSharp.Syntax.Attribute)) continue;
            string name = Unescape(written.Identifier);
            ITypeDefinition? found = null;
            bool several = false;
            // The types the attribute stands in, innermost first: a type nested in one of them is in scope by its name.
            foreach (TypeDeclaration around in typeOf.Ancestors.OfType<TypeDeclaration>())
            {
                if (around.GetSymbol() is not ITypeDefinition outer) continue;
                foreach (ITypeDefinition nested in outer.NestedTypes)
                {
                    if (!string.Equals(nested.Name, name, StringComparison.Ordinal)) continue;
                    several |= found != null;
                    found = nested;
                }
                if (found != null) break;
            }
            if (found == null || several) continue;
            var type = new SimpleType(found.Name);
            type.AddAnnotation(new TypeResolveResult(found));
            written.ReplaceWith(type);
            fixedNames++;
        }
        return fixedNames;
    }

    /// <summary>The name without the backslashes its text form puts before "+", ",", "[", "]", "*", "&amp;" and "\".</summary>
    private static string Unescape(string text)
    {
        var sb = new StringBuilder(text.Length);
        for (int i = 0; i < text.Length; i++)
        {
            if (text[i] == '\\' && i + 1 < text.Length) i++;
            sb.Append(text[i]);
        }
        return sb.ToString();
    }
}
