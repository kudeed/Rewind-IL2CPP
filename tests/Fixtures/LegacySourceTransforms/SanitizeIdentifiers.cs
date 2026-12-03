using System.Text.RegularExpressions;

namespace Rewind.Output;

public static partial class Decompiler
{
    /// <summary>
    /// Gives metadata identifiers a C# spelling without rewriting the operations
    /// that name them. Literals, comments and interpolation format text stay exact.
    /// A backing field stays a field; a ref/in argument stays a reference; a
    /// metadata accessor stays a method until its interface/property is resolved.
    /// </summary>
    private static void SanitizeIdentifiers(ref string text)
    {
        var protectedText = SourceTextProtection.Mask(text, static expression =>
        {
            SanitizeIdentifiers(ref expression);
            return expression;
        });
        text = protectedText.Text;
        text = protectedText.RewriteIdentifiers(text, @"(?<![\w@])<([^<>]+)>d__(\d+)", m => IdentName(m.Groups[1].Value) + "_d__" + m.Groups[2].Value);
        text = protectedText.RewriteIdentifiers(text, @"(?<![\w@])<([^<>]+)>(\d+)__(\d+)", m => IdentName(m.Groups[1].Value) + "_" + m.Groups[2].Value + "__" + m.Groups[3].Value);
        text = protectedText.RewriteIdentifiers(text, @"(?<![\w@])<([^<>]+)>g__(\w+)\|(\d+)(?:_(\d+))?", m => IdentName(m.Groups[1].Value) + "_g__" + m.Groups[2].Value + "_" + m.Groups[3].Value + (m.Groups[4].Success ? "_" + m.Groups[4].Value : ""));
        text = protectedText.RewriteIdentifiers(text, @"(?<![\w@])<([^<>]+)>b__(\d+)(?:_(\d+))?", m => IdentName(m.Groups[1].Value) + "_b__" + m.Groups[2].Value + (m.Groups[3].Success ? "_" + m.Groups[3].Value : ""));
        text = Regex.Replace(text, @"<>([A-Za-z0-9_]+)", m => "_" + m.Groups[1].Value);
        text = text.Replace("CS$<>", "CS__");
        text = Regex.Replace(text, @"(?<![A-Za-z0-9_])\$([A-Za-z_])", m => "_" + m.Groups[1].Value);
        text = Regex.Replace(text, @"([A-Za-z0-9_])\$([A-Za-z0-9_])", m => m.Groups[1].Value + "_" + m.Groups[2].Value);
        text = Regex.Replace(text, @"(?<![A-Za-z0-9_])<([A-Za-z_][A-Za-z0-9_]*)>(?=\.)", m => "_" + m.Groups[1].Value + "_");

        // Use the same name for a field declaration and every field access, including
        // writes through a struct field and references to it. A getter/copy/setter
        // sequence would change evaluation order, aliasing and possible side effects.
        text = Regex.Replace(text, @"(?<![\w@])<([A-Za-z_]\w*)>(k__BackingField|P|d)\b",
            m => "_rewind_cg_" + m.Groups[1].Value + "_" + m.Groups[2].Value);
        text = Regex.Replace(text, @"(?<=_PrivateImplementationDetails_\.)([0-9A-F]{64})\b",
            m => "_" + m.Groups[1].Value);
        text = protectedText.Restore(text);
    }

    private static string IdentName(string s) => Regex.Replace(s, "[^A-Za-z0-9_]", "_");
}
