using Mono.Cecil;
using Mono.Cecil.Cil;
using Mono.Cecil.Rocks;
using Rewind.Analysis.Arm64;
using Rewind.Analysis;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Output;

public sealed partial class BodyEmitter
{
    private readonly Dictionary<MethodDef, MethodDefinition> _argumentCompanions = [];
    private readonly HashSet<MethodDef> _buildingArgumentCompanions = [];
    private ProgramAnalysis? _originalArgumentAnalysis;

    public void RegisterOriginalArgumentAnalysis(ProgramAnalysis analysis)
    {
        if (!ReferenceEquals(analysis.Model, _model))
            throw new InvalidDataException("Native argument proof analysis belongs to a different original model");
        if (_originalArgumentAnalysis != null && !ReferenceEquals(_originalArgumentAnalysis, analysis))
            throw new InvalidDataException("Native argument proof analysis registered twice with different identities");
        _originalArgumentAnalysis = analysis;
    }

    private MethodReference ArgumentCompanion(MethodDef method, ModuleDefinition from)
    {
        if (_argumentCompanions.TryGetValue(method, out MethodDefinition? known)) return from.ImportReference(known);
        if (!method.IsStatic || !method.ReturnType.IsVoid || method.IsConstructor || method.IsVirtual || method.IsAbstract ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition ||
            method.Parameters.Length == 0 || method.Parameters[0].Type is not ByRefSig ||
            _model.Image is not ElfImage image || image.Arch != CpuArch.Arm64 ||
            !_recoveredReceiverBodies.TryGetValue(method, out var body) || body.Problems.Count != 0 ||
            !ReferenceEquals(body.Method, method))
            throw new CannotEmit("argument-elided call requires the clean original static nongeneric void body with first byref formal: " + method.FullName);
        if (_originalArgumentAnalysis is not { } analysis)
            throw new CannotEmit("Native argument companion requires registered original analysis for helper identity");
        var ranges = image.FunctionTable.Where(r => r.Start == method.Address).ToArray();
        if (ranges.Length != 1 || ranges[0].Chained ||
            !Arm64ReceiverProof.IsUnused(image, ranges[0].Start, ranges[0].End,
                arglessThrow: target => analysis.Helpers.At(target) is { Kind: HelperKind.ThrowNullReference, IntArgs: 0, NoReturn: true },
                nonGeneralReturn: true))
            throw new CannotEmit("original first-argument independence proof failed: " + method.FullName);
        if (!_buildingArgumentCompanions.Add(method))
            throw new CannotEmit("recursive native argument companion emission is unsupported: " + method.FullName);
        MethodDefinition original = _emitter[method];
        TypeDefinition owner = original.DeclaringType;
        string name = "RewindNativeArgument0_" + method.Token.ToString("X8");
        if (owner.Methods.Any(m => m.Name == name))
        {
            _buildingArgumentCompanions.Remove(method);
            throw new CannotEmit("native argument companion method name collision: " + method.FullName);
        }
        // Keep the original owner so its exact managed type initializer semantics
        // are the same as calling the original static method.
        var companion = new MethodDefinition(name, MethodAttributes.Assembly | MethodAttributes.Static | MethodAttributes.HideBySig,
            _emitter.Import(owner.Module, method.ReturnType));
        foreach (ParameterDefinition parameter in original.Parameters)
            companion.Parameters.Add(new ParameterDefinition(parameter.Name,
                parameter.Attributes & (ParameterAttributes.In | ParameterAttributes.Out), parameter.ParameterType));
        owner.Methods.Add(companion);
        try
        {
            string? error = EmitTo(method, body, companion);
            if (error != null) throw new CannotEmit("argument-elided original body cannot be emitted: " + method.FullName + ": " + error);
            try { RemoveUnusedFirstParameter(companion); }
            catch (InvalidDataException invalid) { throw new CannotEmit(invalid.Message + ": " + method.FullName); }
            if (companion.Body.Instructions.Any(i => i.Operand is MethodReference called && called.DeclaringType.Name == "__Rewind"))
                throw new CannotEmit("argument-elided body contains a recovery marker: " + method.FullName);
            _argumentCompanions.Add(method, companion);
            return from.ImportReference(companion);
        }
        catch
        {
            owner.Methods.Remove(companion);
            throw;
        }
        finally { _buildingArgumentCompanions.Remove(method); }
    }

    internal static void RemoveUnusedFirstParameter(MethodDefinition method)
    {
        if (method.HasThis || method.Parameters.Count == 0 || method.Parameters[0].ParameterType is not ByReferenceType)
            throw new InvalidDataException("Native argument companion requires a static first-byref signature");
        // Simplify first: ldarg.1 must bind its original ParameterDefinition
        // before deleting formal zero. Cecil then updates the retained indexes.
        method.Body.SimplifyMacros();
        ParameterDefinition removed = method.Parameters[0];
        foreach (Instruction instruction in method.Body.Instructions)
        {
            if (ReferenceEquals(instruction.Operand, removed))
                throw new InvalidDataException("Native argument companion body still reads, writes or takes the address of omitted formal zero");
            if (instruction.OpCode.Code is Code.Ldarg or Code.Ldarga or Code.Starg &&
                (instruction.Operand is not ParameterDefinition argument || !method.Parameters.Contains(argument)))
                throw new InvalidDataException("Native argument companion has an unsupported argument operand");
        }
        method.Parameters.RemoveAt(0);
        method.Body.OptimizeMacros();
    }
}
