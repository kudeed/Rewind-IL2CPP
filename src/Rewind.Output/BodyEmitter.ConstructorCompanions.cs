using Mono.Cecil;
using Mono.Cecil.Cil;
using Mono.Cecil.Rocks;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;

namespace Rewind.Output;

public sealed partial class BodyEmitter
{
    private readonly Dictionary<(MethodDef Method, int Omitted), MethodDefinition> _constructorCompanions = [];
    private readonly HashSet<(MethodDef Method, int Omitted)> _buildingConstructorCompanions = [];

    private MethodReference ConstructorCompanion(HNewObject creation, ModuleDefinition from)
    {
        MethodDef method = creation.Constructor;
        if (creation.NativeArgumentMap is not { } map || map.Length != creation.Arguments.Length ||
            !ConstructorArgumentElision.OmitsOne(map, method.Parameters.Length, out int omitted) ||
            !_recoveredReceiverBodies.TryGetValue(method, out HMethod? body) ||
            !ConstructorArgumentElision.Unused(body, method, omitted))
            throw new CannotEmit("constructor companion requires an exact clean original body and unused-formal mapping: " + method.FullName);
        var key = (method, omitted);
        if (_constructorCompanions.TryGetValue(key, out var known)) return from.ImportReference(known);
        if (!_buildingConstructorCompanions.Add(key)) throw new CannotEmit("recursive constructor companion emission: " + method.FullName);
        MethodDefinition original = _emitter[method];
        TypeDefinition owner = original.DeclaringType;
        var types = original.Parameters.Where((_, i) => i != omitted).Select(p => p.ParameterType.FullName).ToArray();
        if (owner.Methods.Any(m => m.IsConstructor && !m.IsStatic && m.Parameters.Select(p => p.ParameterType.FullName).SequenceEqual(types)))
        {
            _buildingConstructorCompanions.Remove(key);
            throw new CannotEmit("constructor companion signature collides with an existing original or generated constructor: " + method.FullName);
        }
        var companion = new MethodDefinition(".ctor", MethodAttributes.Assembly | MethodAttributes.HideBySig |
            MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, owner.Module.TypeSystem.Void);
        foreach (var parameter in original.Parameters)
            companion.Parameters.Add(new ParameterDefinition(parameter.Name,
                parameter.Attributes & (ParameterAttributes.In | ParameterAttributes.Out), parameter.ParameterType));
        owner.Methods.Add(companion);
        try
        {
            string? error = EmitTo(method, body, companion);
            if (error != null) throw new CannotEmit("clean original constructor body could not be emitted: " + error);
            try { RemoveUnusedConstructorParameter(companion, omitted); }
            catch (InvalidDataException invalid) { throw new CannotEmit(invalid.Message + ": " + method.FullName); }
            if (companion.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"))
                throw new CannotEmit("constructor companion contains a recovery marker: " + method.FullName);
            _constructorCompanions.Add(key, companion);
            return from.ImportReference(companion);
        }
        catch { owner.Methods.Remove(companion); throw; }
        finally { _buildingConstructorCompanions.Remove(key); }
    }

    internal static void RemoveUnusedConstructorParameter(MethodDefinition method, int omitted)
    {
        if (!method.IsConstructor || !method.HasThis || !method.HasBody || method.HasGenericParameters ||
            omitted < 0 || omitted >= method.Parameters.Count)
            throw new InvalidDataException("Invalid instance constructor companion parameter contract");
        method.Body.SimplifyMacros();
        var removed = method.Parameters[omitted];
        foreach (Instruction instruction in method.Body.Instructions)
        {
            if (ReferenceEquals(instruction.Operand, removed))
                throw new InvalidDataException("Constructor companion reads, writes or takes the address of the omitted formal");
            if (instruction.OpCode.Code is Code.Ldarg or Code.Ldarga or Code.Starg &&
                (instruction.Operand is not ParameterDefinition parameter ||
                 !ReferenceEquals(parameter, method.Body.ThisParameter) && !method.Parameters.Contains(parameter)))
                throw new InvalidDataException("Constructor companion has an unsupported argument operand");
        }
        method.Parameters.RemoveAt(omitted);
        method.Body.OptimizeMacros();
    }
}
