using System.Buffers.Binary;
using System.Text;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // Unity's service hashes assembly-qualified declaring and parameter types, separated by '|'.
    // The long human-readable Burst export (which also includes return type and parameter names)
    // is a different namespace and cannot select an AOT registration.
    private static string? NativeRequestSignature(ProgramAnalysis program, MethodDef requested)
    {
        if (!requested.IsStatic || requested.IsVirtual || requested.IsAbstract ||
            requested.GenericParameters.Length != 0 || requested.DeclaringType.GenericParameters.Length != 0 ||
            requested.Name.EndsWith("$BurstManaged", StringComparison.Ordinal) ||
            !NativeRequestName(requested.Name)) return null;
        string? owner = NativeRequestType(program, requested.DeclaringType.Sig);
        if (owner == null) return null;
        var parameters = new List<string>();
        foreach (var parameter in requested.Parameters)
        {
            string? type = NativeRequestType(program, parameter.Type);
            if (type == null) return null;
            parameters.Add(type);
        }
        string signature = owner + "::" + requested.Name + "(" + string.Join("|", parameters) + ")";
        // This proof recognizes the complete >=192-byte native SpookyHash path. Short requests
        // have a separate native mixing routine and are deliberately not inferred from its name.
        return signature.Length is >= 192 and <= 16384 ? signature : null;
    }

    private static bool NativeRequestName(string name) => name.Length != 0 &&
        name.All(c => c is >= ' ' and <= '~' && c is not ('|' or '(' or ')' or ','));

    private static string? NativeRequestType(ProgramAnalysis program, TypeSig type)
    {
        string suffix = "";
        if (type is ByRefSig reference) { suffix = "&"; type = reference.ElementType; }
        else if (type is PointerSig pointer) { suffix = "*"; type = pointer.ElementType; }
        if (type.ContainsGenericParameter || type is GenericInstSig or ByRefSig or PointerSig) return null;
        TypeDef? definition = type.Definition;
        if (definition == null && type is PrimitiveSig primitive)
        {
            string? name = primitive.Element switch
            {
                Il2CppTypeEnum.Void => "Void", Il2CppTypeEnum.Boolean => "Boolean", Il2CppTypeEnum.Char => "Char",
                Il2CppTypeEnum.I1 => "SByte", Il2CppTypeEnum.U1 => "Byte", Il2CppTypeEnum.I2 => "Int16",
                Il2CppTypeEnum.U2 => "UInt16", Il2CppTypeEnum.I4 => "Int32", Il2CppTypeEnum.U4 => "UInt32",
                Il2CppTypeEnum.I8 => "Int64", Il2CppTypeEnum.U8 => "UInt64", Il2CppTypeEnum.R4 => "Single",
                Il2CppTypeEnum.R8 => "Double", Il2CppTypeEnum.I => "IntPtr", Il2CppTypeEnum.U => "UIntPtr",
                _ => null,
            };
            TypeDef[] candidates = name == null ? [] : program.Model.Types.Where(t => t.Namespace == "System" &&
                t.Name == name && t.Assembly.Name is "mscorlib" or "System.Private.CoreLib").ToArray();
            if (candidates.Length != 1) return null;
            definition = candidates[0];
        }
        if (definition == null || definition.GenericParameters.Length != 0) return null;
        var owners = new HashSet<TypeDef>();
        for (TypeDef? declaring = definition; declaring != null; declaring = declaring.DeclaringType)
            if (owners.Count >= 64 || !owners.Add(declaring) ||
                !NativeRequestName(declaring.Name) || declaring.GenericParameters.Length != 0) return null;
        AssemblyModel assembly = definition.Assembly;
        if (!NativeRequestName(assembly.Name) ||
            assembly.Culture.Any(c => c is < ' ' or > '~' || c is ',' or '\0') ||
            assembly.Version.Build < 0 || assembly.Version.Revision < 0) return null;
        Span<byte> token = stackalloc byte[8];
        BinaryPrimitives.WriteUInt64LittleEndian(token, assembly.PublicKeyToken);
        // AssemblyNameToString checks byte zero, rather than the numeric value of the whole token.
        string publicKey = token[0] == 0 ? "null" : Convert.ToHexString(token).ToLowerInvariant();
        string assemblyName = assembly.Name + ", Version=" + assembly.Version + ", Culture=" +
            (assembly.Culture.Length == 0 ? "neutral" : assembly.Culture) + ", PublicKeyToken=" + publicKey +
            ((assembly.Flags & 0x100) != 0 ? ", Retargetable=Yes" : "") +
            (assembly.Name == "WindowsRuntimeMetadata" ? ", ContentType=WindowsRuntime" : "");
        string reflectionName = definition.ReflectionName.Replace('/', '+');
        if (reflectionName.Any(c => c is < ' ' or > '~')) return null;
        return reflectionName + suffix + ", " + assemblyName;
    }

    // Bob Jenkins' public-domain SpookyHash V2 long path. The recognized original native body
    // supplies two zero seeds, processes 96-byte blocks and performs all three final rounds.
    private static string NativeRequestHash(string signature)
    {
        byte[] bytes = Encoding.UTF8.GetBytes(signature);
        if (bytes.Length is < 192 or > 16384) throw new ArgumentOutOfRangeException(nameof(signature));
        const ulong constant = 0xDEADBEEFDEADBEEFUL;
        Span<ulong> state = stackalloc ulong[12] { 0, 0, constant, 0, 0, constant, 0, 0, constant, 0, 0, constant };
        ReadOnlySpan<int> mix = [11, 32, 43, 31, 17, 28, 39, 57, 55, 54, 22, 46];
        ReadOnlySpan<int> end = [44, 15, 34, 21, 38, 33, 10, 13, 38, 53, 42, 54];
        int offset = 0;
        unchecked
        {
            while (bytes.Length - offset >= 96)
            {
                for (int i = 0; i < 12; i++)
                {
                    state[i] += BinaryPrimitives.ReadUInt64LittleEndian(bytes.AsSpan(offset + i * 8, 8));
                    state[(i + 2) % 12] ^= state[(i + 10) % 12];
                    state[(i + 11) % 12] ^= state[i];
                    state[i] = Rotate(state[i], mix[i]);
                    state[(i + 11) % 12] += state[(i + 1) % 12];
                }
                offset += 96;
            }
            Span<byte> tail = stackalloc byte[96];
            tail.Clear();
            bytes.AsSpan(offset).CopyTo(tail);
            tail[95] = (byte)(bytes.Length - offset);
            for (int i = 0; i < 12; i++)
                state[i] += BinaryPrimitives.ReadUInt64LittleEndian(tail.Slice(i * 8, 8));
            for (int round = 0; round < 3; round++)
                for (int i = 0; i < 12; i++)
                {
                    int a = (11 + i) % 12, b = (1 + i) % 12, c = (2 + i) % 12;
                    state[a] += state[b];
                    state[c] ^= state[a];
                    state[b] = Rotate(state[b], end[i]);
                }
        }
        Span<byte> hash = stackalloc byte[16];
        BinaryPrimitives.WriteUInt64LittleEndian(hash, state[0]);
        BinaryPrimitives.WriteUInt64LittleEndian(hash[8..], state[1]);
        // The native formatter reads byte 0 through byte 15, high nibble before low nibble.
        return Convert.ToHexString(hash).ToLowerInvariant();

        static ulong Rotate(ulong value, int amount) => (value << amount) | (value >> (64 - amount));
    }
}
