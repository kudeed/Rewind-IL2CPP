using System.Globalization;
using System.Text;
using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Rewind.Output;

public static partial class Decompiler
{
    // Identifier tokens have already been separated from expressions, string literals
    // and comments by the decompiler. Renaming must never rewrite rendered source text.
    // The full UTF-16 spelling is encoded, so distinct metadata names cannot collapse
    // to the same C# name; valid names in the reserved namespace are encoded as well.
    private const string SourceIdentifierPrefix = "__RewindId_";

    private static void SanitizeIdentifiers(SyntaxTree tree)
    {
        foreach (Identifier identifier in tree.Descendants.OfType<Identifier>())
        {
            string name = identifier.Name;
            if (name.Length == 0 || ValidSourceIdentifier(name) &&
                !name.StartsWith(SourceIdentifierPrefix, StringComparison.Ordinal)) continue;
            var encoded = new StringBuilder(SourceIdentifierPrefix, SourceIdentifierPrefix.Length + name.Length * 4);
            foreach (char character in name)
                encoded.Append(((int)character).ToString("X4", CultureInfo.InvariantCulture));
            identifier.Name = encoded.ToString();
        }
    }

    private static bool ValidSourceIdentifier(string name)
    {
        static bool Letter(char c) => c == '_' || char.GetUnicodeCategory(c) is
            UnicodeCategory.UppercaseLetter or UnicodeCategory.LowercaseLetter or
            UnicodeCategory.TitlecaseLetter or UnicodeCategory.ModifierLetter or
            UnicodeCategory.OtherLetter or UnicodeCategory.LetterNumber;
        if (name.Length == 0 || !Letter(name[0])) return false;
        for (int i = 1; i < name.Length; i++)
            if (!Letter(name[i]) && char.GetUnicodeCategory(name[i]) is not
                (UnicodeCategory.DecimalDigitNumber or UnicodeCategory.ConnectorPunctuation or
                UnicodeCategory.NonSpacingMark or UnicodeCategory.SpacingCombiningMark)) return false;
        // C# discards formatting characters inside identifiers. Encode those instead
        // of letting two different metadata spellings become one source identifier.
        return true;
    }
}
