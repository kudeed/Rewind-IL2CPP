using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    internal sealed record ReadBoundaryInitializationEdge(ulong Address, ulong Target, Func<bool> Current);

    // A retained class-constructor operation, not a no-throw helper. Bind the
    // complete exported API, its complete implementation, and the original
    // direct alias / already-proved flag wrapper using the existing recognizer.
    // This also serves the caller prefix: no extra lifting or callee decoding
    // through MethodPipeline is performed to authorize its removal.
    internal static ReadBoundaryInitializationEdge? CaptureReadBoundaryInitialization(
        ProgramAnalysis program, MethodDef method, ulong pc)
    {
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            !UniqueDefinition(program.Model, method.Address, method) ||
            program.RangeOf(method.Address) is not { Chained: false } range || range.Start != method.Address ||
            pc < range.Start || pc > range.End || range.End - pc < 4 || (pc & 3) != 0 ||
            !InstructionSpan(pc, 4) || A64Decoder.Decode(image.U32(pc), pc) is not { Op: A64Op.Bl } call ||
            program.Helpers.At(call.Target) is not { Kind: HelperKind.RuntimeClassConstructor,
                IntArgs: 1, FloatArgs: 0, NoReturn: false, ReturnsValue: false } helper ||
            !image.Exports.TryGetValue("il2cpp_runtime_class_init", out ulong api)) return null;
        var bodies = new Arm64CompleteHelperBodies(image, program.Context.IsManaged, program.Context.FunctionStarts);
        if (Arm64ClassConstructorShape.FromExports(image.Exports, bodies.Body) is not { } contract)
            return null;
        ulong methodAddress = method.Address, target = call.Target, implementation = contract.Entry;
        A64Instruction[] code = bodies.Body(target);
        bool direct = code is [var branch] && Arm64CompleteHelperBodies.TailBranch(branch) &&
            branch.Target == implementation;
        if (!direct && !Arm64ClassConstructorShape.Matches(code, program.Klass, contract, bodies.Body))
            return null;
        // Matches may contain one additional complete B-only alias.
        ulong[] dependencies = new[] { api, implementation, target }
            .Concat(code.Length == 4 && code[3].Target != implementation ? [code[3].Target] : [])
            .Distinct().ToArray();
        var snapshots = new List<Func<bool>>();
        foreach (ulong at in dependencies)
        {
            if (!bodies.Sizes.TryGetValue(at, out int size) || !InstructionSpan(at, size) ||
                CaptureCode(program, at) is not { } current) return null;
            int capturedSize = size; ulong end = at + (ulong)size;
            snapshots.Add(() => !program.Context.IsManaged(at) && InstructionSpan(at, capturedSize) && current() &&
                !image.FunctionTable.Any(r => r.Start > at && r.Start < end) &&
                !image.Exports.Values.Any(e => e > at && e < end) &&
                !image.Symbols.Keys.Any(e => e > at && e < end) &&
                !program.Context.FunctionStarts.Any(e => e > at && e < end));
        }
        uint word = image.U32(pc);
        int flagOffset = program.Klass.CctorFinished, exceptionHandleSize = program.Klass.InitializationExceptionGCHandleSize;
        bool Current() => ReferenceEquals(program.Model.Image, image) &&
            method.Address == methodAddress && UniqueDefinition(program.Model, methodAddress, method) && program.RangeOf(methodAddress) == range &&
            image.FunctionTable.Count(r => r.Start == range.Start) == 1 && image.FunctionTable.Contains(range) &&
            InstructionSpan(pc, 4) && image.U32(pc) == word &&
            image.Exports.TryGetValue("il2cpp_runtime_class_init", out ulong now) && now == api &&
            ReferenceEquals(program.Helpers.At(target), helper) &&
            (direct || program.Klass.CctorFinished == flagOffset &&
                program.Klass.InitializationExceptionGCHandleSize == exceptionHandleSize) &&
            helper is { Kind: HelperKind.RuntimeClassConstructor, IntArgs: 1, FloatArgs: 0,
                NoReturn: false, ReturnsValue: false } && snapshots.All(check => check());
        return Current() ? new(pc, target, Current) : null;

        bool InstructionSpan(ulong at, int size)
        {
            if (size <= 0 || at > ulong.MaxValue - (ulong)size || !image.TrySpan(at, size, out _)) return false;
            ulong end = at + (ulong)size;
            var sections = image.Sections.Where(s => s.Va < end && at < s.End).ToArray();
            return sections is [var section] && section.Va <= at && end <= section.End &&
                (section.Flags & (SectionFlags.Read | SectionFlags.Execute)) == (SectionFlags.Read | SectionFlags.Execute) &&
                (section.Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) == 0;
        }
    }
}
