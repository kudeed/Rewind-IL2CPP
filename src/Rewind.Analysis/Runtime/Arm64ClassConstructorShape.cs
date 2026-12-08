using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// A runtime class-constructor call is an effect, unlike a metadata-slot initializer.
/// The public API anchors that effect; a complete short wrapper only tests the same
/// class's cctor-finished flag before forwarding the unchanged class pointer.
/// </summary>
internal static class Arm64ClassConstructorShape
{
    internal sealed record Contract(ulong Entry);

    internal static int Add(Il2CppModel model, ModelCodeContext context, RuntimeHelpers helpers,
        ICollection<string>? diagnostics = null)
    {
        if (model.Image.Arch != CpuArch.Arm64 || model.Image.PointerSize != 8 ||
            model.UnityVersion is not { Major: 2022, Minor: 3 })
        {
            diagnostics?.Add("class-constructor shape rejected: unsupported architecture or Unity version");
            return 0;
        }
        KlassLayout layout = KlassLayout.For(model.Version, 8, model.UnityVersion);
        return Add(model.Image, layout, context.IsManaged, helpers, context.FunctionStarts, diagnostics);
    }

    internal static int Add(NativeImage image, KlassLayout layout, Func<ulong, bool> isManaged,
        RuntimeHelpers helpers, IEnumerable<ulong>? entries = null, ICollection<string>? diagnostics = null)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            layout.CctorFinished < 0 || layout.InitializationExceptionGCHandleSize != 4)
        {
            diagnostics?.Add("class-constructor shape rejected: unsupported architecture or runtime layout");
            return 0;
        }
        var bodies = new Arm64CompleteHelperBodies(image, isManaged, entries);
        Contract? contract = FromExports(image.Exports, bodies.Body);
        if (contract == null)
        {
            diagnostics?.Add("class-constructor shape rejected: public il2cpp_runtime_class_init contract unavailable");
            return 0;
        }
        diagnostics?.Add($"class-constructor public API contract entry=0x{contract.Entry:X}; complete native bodies={bodies.Sizes.Count}");
        var roots = bodies.Sizes.Where(p => p.Value == 16 &&
            Matches(bodies.Body(p.Key), layout, contract, bodies.Body)).Select(p => p.Key).ToHashSet();
        int added = 0;
        foreach (ulong start in bodies.Sizes.Keys)
        {
            // The public API and its complete B-only aliases have the same
            // effect as the checked flag wrapper. In particular a four-byte
            // alias must not keep an older ClassInit role that deletes it.
            // A bare prefix of a larger function is never an alias proof.
            ulong resolved = bodies.ResolveBranch(start);
            bool direct = bodies.Sizes[start] == 4 && resolved == contract.Entry &&
                bodies.Body(start) is [var branch] && Arm64CompleteHelperBodies.TailBranch(branch);
            if (!direct && !roots.Contains(resolved)) continue;
            HelperInfo? previous = helpers.At(start);
            // A complete one-instruction B-only alias to the exported public API is
            // stronger evidence than a signature seed at this address. It forwards
            // every argument and the return convention unchanged. A guarded wrapper
            // is different: only replace the compatible one-argument void ClassInit seed.
            if (previous != null && !direct && previous is not { Kind: HelperKind.ClassInit, IntArgs: 1,
                    FloatArgs: 0, NoReturn: false, ReturnsValue: false })
            {
                diagnostics?.Add($"class-constructor alias conflict at 0x{start:X}: existing={previous.Kind}/{previous.IntArgs}i/{previous.FloatArgs}f/noreturn={previous.NoReturn}/returns={previous.ReturnsValue}; preserved existing helper");
                continue;
            }
            if (direct && previous != null)
                diagnostics?.Add($"class-constructor direct alias at 0x{start:X} overrides lower-confidence helper seed {previous.Kind}/{previous.IntArgs}i/{previous.FloatArgs}f/noreturn={previous.NoReturn}/returns={previous.ReturnsValue} via complete public API branch");
            helpers.Add(start, new HelperInfo(HelperKind.RuntimeClassConstructor, 1, false, false,
                direct ? "complete ARM64 public class-constructor alias (retained caller proof required)" :
                    "complete ARM64 class-constructor flag wrapper (retained caller proof required)"));
            diagnostics?.Add($"class-constructor alias registered at 0x{start:X}: {(direct ? "direct public API branch alias" : "guarded class-init wrapper")}");
            added++;
        }
        return added;
    }

    internal static Contract? FromExports(IReadOnlyDictionary<string, ulong> exports,
        Func<ulong, A64Instruction[]> body)
    {
        if (!exports.TryGetValue("il2cpp_runtime_class_init", out ulong api)) return null;
        A64Instruction[] entry = body(api);
        if (entry.Length != 1 || !Arm64CompleteHelperBodies.TailBranch(entry[0]) ||
            entry[0].Target == api) return null;
        A64Instruction[] implementation = body(entry[0].Target);
        // The public API supplies the operation's semantic identity, including
        // cctor synchronization, recursion and cached exceptions. Require its
        // complete file-backed implementation; never use a first-RET prefix.
        if (implementation.Length < 2 ||
            implementation.Any(i => i.IsInvalid || i.Op == A64Op.Unknown)) return null;
        return new Contract(entry[0].Target);
    }

    internal static bool Matches(A64Instruction[] code, KlassLayout layout, Contract contract,
        Func<ulong, A64Instruction[]> body)
    {
        if (code.Length != 4 || code.Any(i => i.IsInvalid || i.Op == A64Op.Unknown) ||
            code.Where((i, n) => i.Address != code[0].Address + (ulong)n * 4).Any() ||
            code[0] is not { Op: A64Op.Ldr, Vector: false, Signed: false, Mode: A64Mode.Offset,
                Rd: 8, Rn: 0, Size: 4 } ||
            code[0].Imm != layout.CctorFinished ||
            code[1] is not { Op: A64Op.Cbz, Is64: false, Rd: 8 } ||
            code[1].Target != code[3].Address || code[2].Word != 0xD65F03C0 ||
            !Arm64CompleteHelperBodies.TailBranch(code[3])) return false;
        if (code[3].Target == contract.Entry) return true;
        A64Instruction[] tail = body(code[3].Target);
        return tail.Length == 1 && Arm64CompleteHelperBodies.TailBranch(tail[0]) &&
            tail[0].Target == contract.Entry && code[3].Target != contract.Entry;
    }
}
