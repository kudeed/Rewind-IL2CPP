using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    private sealed record OriginalReferenceParkProof(ulong Address, ulong End, NativeImage Image,
        Dictionary<int, (Node Value, Op Op, VT Type, long Imm)> Parameters, HashSet<Node> References);
    private readonly ConditionalWeakTable<Function, OriginalReferenceParkProof> _originalReferenceParks = new();
    private readonly HashSet<(ulong Address, ArgSlot Slot)> _privateCaptureQueries = [];

    private void RememberOriginalReferenceParks(Function function, MethodAbi abi)
    {
        // Capture a positive original no-local-handler proof before any metadata, throw or null
        // helper disappears. EH methods keep the existing original-call-site algorithm only.
        if (_originalReferenceParks.TryGetValue(function, out _) || !abi.Known ||
            function.Problems.Count != 0 || function.TryRegions.Count != 0 ||
            function.Blocks.Any(block => block.Scope != -1) ||
            !function.Params.ContainsKey(function.Regs.StackPointer) ||
            _program.Model.Image is not ElfImage image ||
            !image.TryGetLsdaFreeUnwindRange(function.Address, out FunctionRange range) || range.Chained ||
            range.Start != function.Address || range.End != function.End) return;
        HashSet<Node> references = EntryReferences(function, abi);
        if (references.Count == 0) return;
        _originalReferenceParks.Add(function, new(function.Address, function.End, image,
            function.Params.ToDictionary(pair => pair.Key, pair => (pair.Value, pair.Value.Op, pair.Value.Type, pair.Value.Imm)), references));
    }

    private bool ResolvePrivateFrameParks(LiftedMethod lifted, HirBuilder builder)
    {
        Function function = lifted.Function;
        if (Environment.GetEnvironmentVariable("REWIND_NO_PARKED") != null ||
            !builder.IsFunctionForPrivateFeedback(function) ||
            !_originalReferenceParks.TryGetValue(function, out var original) ||
            original.Address != function.Address || original.End != function.End ||
            !ReferenceEquals(original.Image, _program.Model.Image) ||
            function.Problems.Count != 0 || function.TryRegions.Count != 0 ||
            function.Blocks.Any(block => block.Scope != -1) ||
            original.Parameters.Count != function.Params.Count ||
            original.Parameters.Any(pair => !function.Params.TryGetValue(pair.Key, out Node? value) ||
                !ReferenceEquals(value, pair.Value.Value) || value.Op != pair.Value.Op ||
                value.Type != pair.Value.Type || value.Imm != pair.Value.Imm) ||
            !original.References.SetEquals(EntryReferences(function, lifted.Abi))) return false;
        builder.PrepareFixedCarrierCaptureProof(KnownNotRetainedArgument);
        Dictionary<int, int> boxes = InPlaceBoxes(function);
        return ParkedAddresses.Run(function,
            (call, input) => EscapeExtent(call, input, function, boxes, builder),
            static (_, _) => false, KnownNotRetainedArgument, original.References,
            builder.TryDisjointFixedCarrierParkStore);
    }

    // This is the same complete physical-ABI exclusion used by promotion/splitting, now fed
    // back after HIR has proved an indirect or private call. A missing parameter start, guessed
    // last register, method name or a foreign builder is never an exclusion proof.
    private bool TrimProvenPhysicalCallInputs(Function function, HirBuilder builder)
    {
        if (NoUntakenInputs || Environment.GetEnvironmentVariable("REWIND_NO_ARG_TRIM") != null ||
            function.Regs.SharedPositions || !builder.IsFunctionForPrivateFeedback(function) ||
            builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined || builder.ArrayAddressPhisRefined) return false;
        var changes = new List<(Node Call, CallInfo Info, Node[] Inputs, ArgSlot[] Slots, int[] Kept)>();
        foreach (Node call in function.Blocks.SelectMany(block => block.Nodes))
        {
            if (call.Dead || call.Op is not (Op.Call or Op.TailCall) ||
                call.Aux is not CallInfo { Intrinsic: null } info || info.Slots.Count != call.In.Length ||
                info.Slots.Count == 0 || info.Slots.Distinct().Count() != info.Slots.Count ||
                !builder.ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 || !chosen.Abi.Known) continue;
            int[] kept = Enumerable.Range(0, call.In.Length)
                .Where(input => !UntakenPhysicalInput(call, input, builder)).ToArray();
            if (kept.Length != call.In.Length)
                changes.Add((call, info, call.In.ToArray(), info.Slots.ToArray(), kept));
        }
        bool changed = false;
        foreach (var plan in changes)
        {
            if (plan.Call.Dead || plan.Call.Op is not (Op.Call or Op.TailCall) ||
                !ReferenceEquals(plan.Call.Aux, plan.Info) || !plan.Call.In.SequenceEqual(plan.Inputs) ||
                !plan.Info.Slots.SequenceEqual(plan.Slots)) continue;
            plan.Call.In = plan.Kept.Select(index => plan.Inputs[index]).ToArray();
            plan.Info.Slots = plan.Kept.Select(index => plan.Slots[index]).ToList();
            changed = true;
        }
        return changed;
    }

    private void SeedPrivateFrameCaptureProofs(Function function, HirBuilder builder)
    {
        if (!builder.IsFunctionForPrivateFeedback(function) || !builder.HasFixedAllocationForPrivateFeedback ||
            builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined || builder.ArrayAddressPhisRefined ||
            !function.Params.TryGetValue(function.Regs.StackPointer, out Node? sp)) return;
        // This bounds new top-level seed requests. The existing raw proof independently keeps
        // its recursive depth, exact-FDE, 16-KiB body and 8192-node limits.
        int budget = 32;
        foreach (Node call in function.Blocks.SelectMany(block => block.Nodes))
        {
            if (call.Dead || call.Op != Op.Call || call.Aux is not CallInfo
                { Indirect: false, Intrinsic: null, NoReturn: false } info ||
                info.Target == function.Address ||
                info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
                !builder.ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 ||
                !chosen.Abi.Known || chosen.Abi.UsesFullGenericSharing ||
                ProgramAnalysis.SlotsFrom(chosen.Abi, function.Regs).Slots is not { } consumed) continue;
            CallTarget target = _program.Resolve(info.Target);
            if (!target.IsManaged || target.Helper != null || target.Forwarded) continue;
            Node[] inputs = call.In.ToArray(); ArgSlot[] slots = info.Slots.ToArray(); ulong address = info.Target;
            for (int input = 0; input < inputs.Length; input++)
            {
                ArgSlot slot = slots[input];
                if (slot.Kind != ArgSlotKind.IntReg || slot.Index is < 0 or > 8 || !consumed.Contains(slot) ||
                    StackOffset(sp, inputs[input]) is not int at || at >= 0 ||
                    _privateCaptureQueries.Contains((address, slot))) continue;
                if (budget-- == 0) return;
                _privateCaptureQueries.Add((address, slot));
                // This is the existing independent raw-body cache: it insists on exact original
                // registrations, complete physical ABIs, FDE coverage and every returned/stored
                // representation. It does not consume any fixed-carrier or park fact. Unknown,
                // forwarded and merely nominated bodies therefore remain unproved.
                _ = (_nativeArgumentCapture ??= new NativeArgumentCapture(_program))
                    .DoesNotRetain(call, input, function.Address);
                if (call.Dead || call.Op != Op.Call || !ReferenceEquals(call.Aux, info) ||
                    info.Target != address || info.Indirect || info.Intrinsic != null || info.NoReturn ||
                    !call.In.SequenceEqual(inputs) || !info.Slots.SequenceEqual(slots)) return;
            }
        }
    }

    // Never re-lift/recover the caller. Independent callee capture summaries are seeded through
    // their existing raw-body cache before entering any carrier proof; the latter can only look
    // them up. Each park changes one cell at most, then this same Function is rebuilt, so no
    // following cell can reuse a stale fixed-carrier snapshot.
    private (HirBuilder Builder, Rewind.Analysis.Hir.HMethod Result) RefinePrivateFrameProofs(
        LiftedMethod lifted, HirBuilder builder, Rewind.Analysis.Hir.HMethod result, bool mergedAddresses = true)
    {
        for (int round = 0; round < 8; round++)
        {
            Function function = lifted.Function;
            bool changed = TrimProvenPhysicalCallInputs(function, builder);
            if (!changed)
            {
                SeedPrivateFrameCaptureProofs(function, builder);
                changed = ResolvePrivateFrameParks(lifted, builder);
            }
            if (!changed) break;
            DeadCode.Run(function);
            _normalizer.Cleanup(function);
            Dictionary<int, int> boxes = InPlaceBoxes(function);
            ParkedAddresses.Canonicalize(function);
            HirBuilder prior = builder;
            lifted.Frame = StackPromotion.Run(function,
                (call, input) => EscapeExtent(call, input, function, boxes, prior),
                StackArguments(lifted.Abi, function.Regs));
            DeadCode.Run(function);
            _normalizer.Cleanup(function);
            CheckShape(function, "proved call inputs and private frame parks");
            (builder, result) = BuildRounds(lifted, mergedAddresses);
        }
        return (builder, result);
    }

    private bool OrdinaryNativeCopyReads(ulong address)
    {
        if (_program.Model.Image is not ElfImage { Arch: CpuArch.Arm64 } image ||
            !image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) || range.Chained ||
            range.Start != address || range.End <= address || range.End - address > 32768 ||
            ((range.End - address) & 3) != 0 || !image.TrySpan(address, checked((int)(range.End - address)), out _)) return false;
        for (ulong pc = address; pc < range.End; pc += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(image.U32(pc), pc);
            // Acquire/release, atomics, barriers, system observations and undecoded words may
            // distinguish repeated reads. The comparison must not erase that distinction.
            if (instruction.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Barrier or A64Op.Clrex or
                A64Op.Mrs or A64Op.Msr or A64Op.Sys or A64Op.Svc or A64Op.Hlt or A64Op.Brk or A64Op.Udf or
                A64Op.Ldxr or A64Op.Stxr or A64Op.Ldaxr or A64Op.Stlxr or A64Op.Ldar or A64Op.Stlr or
                A64Op.Ldxp or A64Op.Stxp or A64Op.Ldaxp or A64Op.Stlxp or A64Op.Cas or A64Op.Casp or
                A64Op.Swp or A64Op.LdAdd or A64Op.LdClr or A64Op.LdEor or A64Op.LdSet or A64Op.LdSmax or
                A64Op.LdSmin or A64Op.LdUmax or A64Op.LdUmin or A64Op.Vector or A64Op.Ld1Lane or A64Op.St1Lane or A64Op.Ld1R ||
                instruction.Op == A64Op.Nop && instruction.Word != 0xD503201F) return false;
        }
        return true;
    }
}
