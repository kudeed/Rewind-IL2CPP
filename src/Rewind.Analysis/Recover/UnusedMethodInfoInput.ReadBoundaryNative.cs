using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

// Reuse the existing bounded raw-code/FDE/CIE proof. No second unwind parser,
// native-body recognizer, or game-specific token/address whitelist is introduced.
internal sealed partial class UnusedMethodInfoInput
{
    internal static Func<bool>? CaptureReadBoundaryNative(ProgramAnalysis program, MethodDef method, Action<string>? diagnostic = null)
        => CaptureReadBoundaryNativeWithInitializations(program, method, out _, false, diagnostic);

    // The effect-bearing overload is used only together with the complete typed
    // read contract. Every recorded edge must occur once on both callee paths,
    // before their original reads. The legacy native-only entry stays closed.
    internal static Func<bool>? CaptureReadBoundaryNativeWithInitializations(ProgramAnalysis program, MethodDef method,
        out ReadBoundaryInitializationEdge[] initializations, bool includeInitializations, Action<string>? diagnostic = null)
    {
        initializations = [];
        if (program.Model.Image is not ElfImage image || image.Arch != CpuArch.Arm64 ||
            image.PointerSize != 8 || method.Address == 0 || (method.Address & 3) != 0 ||
            !program.Model.MethodsByAddress.TryGetValue(method.Address, out var owners) ||
            owners.Count != 1 || !ReferenceEquals(owners[0], method) ||
            program.Model.InstsByAddress.TryGetValue(method.Address, out var insts) && insts.Count != 0 ||
            program.RangeOf(method.Address) is not { } range ||
            range.End <= range.Start || range.End - range.Start > 4096 || ((range.End - range.Start) & 3) != 0 ||
            NativeUnwindHeader.Capture(image) is not { } header ||
            CaptureCode(program, method.Address) is not { } code ||
            CaptureNonLsdaFunctionUnwind(image, range, header) is not { } unwind)
        { diagnostic?.Invoke("native-registration-range-code-or-nonLSDA-epoch"); return null; }
        ulong address = method.Address;
        var checks = new List<Func<bool>> { code, unwind, header.Unchanged };
        var helpers = new HashSet<ulong>();
        var effects = new List<ReadBoundaryInitializationEdge>();
        for (ulong pc = range.Start; pc < range.End; pc += 4)
        {
            var ins = A64Decoder.Decode(image.U32(pc), pc);
            if (ins.Op is not (A64Op.Bl or A64Op.B) || ins.Target >= range.Start && ins.Target < range.End)
                continue;
            // Full typed HIR proves the one managed interface invocation. These
            // direct edges are only the original runtime metadata/dispatch helpers.
            if (includeInitializations && program.Helpers.At(ins.Target)?.Kind == HelperKind.RuntimeClassConstructor)
            {
                // Tail initialization is not the supported read-prefix contract.
                // Never let a retained runtime effect inherit metadata purity.
                if (ins.Op != A64Op.Bl || effects.Count != 0 ||
                    CaptureReadBoundaryInitialization(program, method, pc) is not { } effect)
                { diagnostic?.Invoke("unproved-effectful-initialization:0x" + pc.ToString("X")); return null; }
                effects.Add(effect); checks.Add(effect.Current); continue;
            }
            if (program.Helpers.At(ins.Target) is not { } helper ||
                helper.Kind is not (HelperKind.MetadataInit or HelperKind.MetadataInitInline or
                    HelperKind.ClassInit or HelperKind.ClassInitSlow or
                    HelperKind.InterfaceInvokeDataEntry))
            { diagnostic?.Invoke("unproved-runtime-edge:0x" + ins.Target.ToString("X")); return null; }
            if (!helpers.Add(ins.Target)) continue;
            ulong target = ins.Target;
            if (CaptureCode(program, target) is not { } helperCode)
            { diagnostic?.Invoke("runtime-edge-raw-code:0x" + target.ToString("X")); return null; }
            checks.Add(() => ReferenceEquals(program.Helpers.At(target), helper) && helperCode());
        }
        initializations = [.. effects];
        return () => ReferenceEquals(program.Model.Image, image) && method.Address == address &&
            program.Model.MethodsByAddress.TryGetValue(address, out var current) &&
            current.Count == 1 && ReferenceEquals(current[0], method) &&
            (!program.Model.InstsByAddress.TryGetValue(address, out var currentInsts) || currentInsts.Count == 0) &&
            checks.All(check => check());
    }
}
