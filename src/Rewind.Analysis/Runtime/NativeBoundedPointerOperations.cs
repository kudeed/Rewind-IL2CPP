using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// Complete native memory contracts for a pointer/length/flags value and an eight-byte introsort.
/// They preserve the calls themselves. No method name, target address, sampled output or nominal
/// pointer element size establishes a bound: every instruction and every pointer-consuming subcall
/// is covered. Callers must independently prove the actual live buffer and its count.
/// </summary>
internal static class NativeBoundedPointerOperations
{
    private sealed class Cache
    {
        internal readonly Dictionary<ulong, bool> Slices = [], Sorts = [];
    }
    private static readonly ConditionalWeakTable<ProgramAnalysis, Cache> Caches = new();

    internal static bool Slice8(ProgramAnalysis program, ulong address) =>
        Cached(program, address, true);
    internal static bool Sort8(ProgramAnalysis program, ulong address) =>
        Cached(program, address, false);

    internal static bool EmptyVoid(ProgramAnalysis program, ulong address) =>
        Body(program, address, [0xD65F03C0u], []) != null;

    private static bool Cached(ProgramAnalysis program, ulong address, bool slice)
    {
        Cache cache = Caches.GetValue(program, _ => new());
        var entries = slice ? cache.Slices : cache.Sorts;
        lock (entries)
        {
            if (entries.TryGetValue(address, out bool known)) return known;
            entries[address] = false;
            return entries[address] = slice ? ProveSlice(program, address) : ProveSort(program, address);
        }
    }

    // Only specified link-time relocations vary. Conditional and internal branches, every memory
    // width/addressing mode, arithmetic operation, spill and return are part of the full template.
    private static A64Instruction[]? Body(ProgramAnalysis program, ulong address, uint[] expected,
        int[] links, int[]? pages = null, int[]? pageLoads = null)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            !image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) ||
            range.Start != address || range.Chained || range.End - address != (ulong)expected.Length * 4 ||
            image.SectionAt(address) is not { IsExecutable: true } section || range.End > section.End ||
            !image.TrySpan(address, expected.Length * 4, out _)) return null;
        var code = new A64Instruction[expected.Length];
        for (int n = 0; n < code.Length; n++)
        {
            ulong at = address + (ulong)n * 4;
            uint actual = image.U32(at);
            uint mask = links.Contains(n) ? 0xFC000000u
                : pages?.Contains(n) == true ? 0x9F00001Fu
                : pageLoads?.Contains(n) == true ? 0xFFC003FFu : uint.MaxValue;
            if ((actual & mask) != (expected[n] & mask)) return null;
            code[n] = A64Decoder.Decode(actual, at);
            if (links.Contains(n))
            {
                if (code[n].Op is not (A64Op.Bl or A64Op.B) || !image.IsCodeAddress(code[n].Target)) return null;
            }
            else if (code[n].IsBranch && code[n].Op != A64Op.Ret &&
                (code[n].Target < address || code[n].Target >= range.End)) return null;
        }
        return code;
    }

    private static bool Initializer(ProgramAnalysis program, A64Instruction instruction, HelperKind kind) =>
        instruction.Op == A64Op.Bl && program.Helpers.At(instruction.Target) is
        { IntArgs: 1, FloatArgs: 0, NoReturn: false, BufferFirst: false } helper && helper.Kind == kind;

    private static bool Arguments(ProgramAnalysis program, ulong address, int count, CallReturn returns)
    {
        // This uses an independently known physical contract, not guessed volatile captures.
        // In particular an opaque native call does not acquire a small argument list here.
        if (!program.Context.IsManaged(address) && program.Helpers.At(address) == null) return false;
        return ArgumentShape(program, address, count, returns);
    }

    private static bool ArgumentShape(ProgramAnalysis program, ulong address, int count, CallReturn returns)
    {
        if (!program.Model.Image.IsCodeAddress(address)) return false;
        var shape = program.ShapeOf(address);
        return shape != null && shape.Returns == returns && shape.Slots is { } slots &&
            slots.Count == count && slots.Select((slot, index) =>
                slot == new Rewind.Analysis.Ir.ArgSlot(Rewind.Analysis.Ir.ArgSlotKind.IntReg, index)).All(equal => equal);
    }

    private static bool MetadataInitializerResult(ProgramAnalysis program, ulong address)
    {
        // An otherwise unnamed integer-returning call is not a metadata helper. Tie this
        // exception to the core reached by the already trusted void metadata wrapper, or
        // its complete one-instruction branch thunk. ShapeOf then reuses the independent
        // complete core return/publication proof; it does not infer identity from captures.
        HashSet<ulong> cores = Arm64MetadataInitializerReturn.InputCores(program);
        if (!cores.Contains(address))
        {
            A64Instruction[]? thunk = Body(program, address, [0x14000000u], [0]);
            if (thunk == null || !cores.Contains(thunk[0].Target)) return false;
        }
        return ArgumentShape(program, address, 1, CallReturn.Integer);
    }

    private static bool ProveSlice(ProgramAnalysis program, ulong address)
    {
        A64Instruction[]? code = Body(program, address, Slice,
            [18,30,31,34,40,41,44,47], [27,37], [29,39]);
        if (code == null || !Initializer(program, code[18], HelperKind.ClassInitSlow) ||
            code[30].Target != code[40].Target || code[31].Target != code[41].Target ||
            !MetadataInitializerResult(program, code[30].Target) ||
            program.Helpers.At(code[31].Target) is not { Kind: HelperKind.NewObject, IntArgs: 1, FloatArgs: 0 } ||
            !Arguments(program, code[34].Target, 2, CallReturn.Void) ||
            !Arguments(program, code[44].Target, 2, CallReturn.Void) ||
            program.Helpers.At(code[47].Target) is not { Kind: HelperKind.Throw, IntArgs: 2, FloatArgs: 0, NoReturn: true })
            return false;
        // The only normal return reads 16 header bytes, returns base + start*8 in X0,
        // and returns (uint length | old flags<<32) in X1. Both signed count checks
        // and the null/nonzero check are retained. With start=0 no 32-bit sum can wrap.
        // No header address or payload pointer is passed to the error/metadata callees.
        return true;
    }

    private static bool ProveSort(ProgramAnalysis program, ulong address)
    {
        A64Instruction[]? outer = Body(program, address, SpanSort, [8,15]);
        if (outer == null || !Initializer(program, outer[8], HelperKind.RgctxInitSlow)) return false;
        A64Instruction[]? middle = Body(program, outer[15].Target, Sort, [8,16]);
        if (middle == null || !Initializer(program, middle[8], HelperKind.RgctxInitSlow)) return false;
        A64Instruction[]? entry = Body(program, middle[16].Target, SortWithComparer, [10,13,24]);
        if (entry == null || !Initializer(program, entry[10], HelperKind.RgctxInitSlow) ||
            Body(program, entry[13].Target, Log2, []) == null) return false;
        ulong introAddress = entry[24].Target;
        A64Instruction[]? intro = Body(program, introAddress, IntroSort, [13,29,38,61,78,85,96,107]);
        if (intro == null || !Initializer(program, intro[13], HelperKind.RgctxInitSlow) ||
            intro[38].Target != introAddress || intro[78].Target != intro[85].Target ||
            intro[78].Target != intro[96].Target) return false;
        A64Instruction[]? partition = Body(program, intro[29].Target, Partition, [16,27,34,41,50,72,92,103,115]);
        A64Instruction[]? heap = Body(program, intro[61].Target, HeapSort, [12,25,36,48]);
        A64Instruction[]? swap = Body(program, intro[78].Target, SwapIfGreater, [11,19,28]);
        A64Instruction[]? insertion = Body(program, intro[107].Target, InsertionSort, [13,30]);
        if (partition == null || heap == null || swap == null || insertion == null ||
            heap[25].Target != heap[48].Target) return false;
        A64Instruction[]? down = Body(program, heap[25].Target, DownHeap, [15,35,44]);
        if (down == null) return false;
        foreach (int n in new[] {16,50,103,115})
            if (!Initializer(program, partition[n], HelperKind.RgctxInitSlow)) return false;
        foreach (int n in new[] {12,36})
            if (!Initializer(program, heap[n], HelperKind.RgctxInitSlow)) return false;
        foreach (int n in new[] {11,28})
            if (!Initializer(program, swap[n], HelperKind.RgctxInitSlow)) return false;
        if (!Initializer(program, insertion[13], HelperKind.RgctxInitSlow) ||
            !Initializer(program, down[15], HelperKind.RgctxInitSlow)) return false;
        ulong compare = swap[19].Target;
        if (!program.Context.IsManaged(compare) || !Arguments(program, compare, 4, CallReturn.Integer) ||
            new[] {partition[27],partition[34],partition[41]}.Any(call => call.Target != intro[78].Target) ||
            new[] {partition[72],partition[92],insertion[30],down[35],down[44]}.Any(call => call.Target != compare))
            return false;

        // Entry passes [0, count-1]. With 0<=count<=Int32.MaxValue, every helper keeps
        // its indexes inside that closed interval: partition's scans stop at both ends,
        // recursive ranges strictly shrink, insertion shifts only low..current, and heap
        // children are tested against its remaining count. The full templates include
        // those guards and all eight-byte loads/stores. Count 0 and 1 reach no payload.
        // The comparer receives a private one-byte receiver and copied element words;
        // neither the buffer base nor a pointer into the caller's frame is an argument.
        // There is no pointer export or normal pointer result. All original calls remain.
        return true;
    }

    private static readonly uint[] Slice =
    [
        0xa9be57feu, 0xa9014ff4u, 0x2a010049u, 0x37f80309u, 0x0b010049u, 0xb940080au, 
        0x2a0203f3u, 0x93407d29u, 0xaa0003e8u, 0xeb0a013fu, 0x5400022cu, 0xf9401060u, 
        0xf9400109u, 0xb9400d15u, 0x9104d40au, 0x8b214d34u, 0x7940014au, 0x3700004au, 
        0x97641fbcu, 0x34000053u, 0xb4000214u, 0x2a1303e8u, 0xaa1403e0u, 0xa9414ff4u, 
        0xaa158101u, 0xa8c257feu, 0xd65f03c0u, 0xb0011a20u, 0xaa0303f3u, 0xf9456800u, 
        0x97635188u, 0x97635228u, 0xaa1f03e1u, 0xaa0003f4u, 0x9431f930u, 0x1400000au, 
        0xf9406008u, 0xd0011ac0u, 0xf9402d13u, 0xf9425800u, 0x9763517eu, 0x9763521eu, 
        0xaa1f03e1u, 0xaa0003f4u, 0x9431f8fdu, 0xaa1403e0u, 0xaa1303e1u, 0x976351cdu, 
    ];

    private static readonly uint[] SpanSort =
    [
        0xa9be57feu, 0xa9014ff4u, 0xf9401c48u, 0xaa0103f3u, 0xaa0003f4u, 0xb50000a8u, 
        0xaa0203e0u, 0xaa0203f5u, 0x97b6f313u, 0xf9401ea8u, 0xaa1403e0u, 0x2a1303e1u, 
        0xf9401102u, 0xa9414ff4u, 0xa8c257feu, 0x17fbc82eu, 
    ];

    private static readonly uint[] Sort =
    [
        0xa9be57feu, 0xa9014ff4u, 0xf9401c48u, 0x2a0103f3u, 0xaa0003f4u, 0xb50000a8u, 
        0xaa0203e0u, 0xaa0203f5u, 0x97bb2ad6u, 0xf9401ea8u, 0xaa1403e0u, 0x2a1303e1u, 
        0xf9400903u, 0xa9414ff4u, 0xaa1f03e2u, 0xa8c257feu, 0x17ffea3du, 
    ];

    private static readonly uint[] SortWithComparer =
    [
        0xf81d0ffeu, 0xa90157f6u, 0xa9024ff4u, 0xf9401c68u, 0xaa0303f5u, 0xaa0203f3u, 
        0x2a0103f6u, 0xaa0003f4u, 0xb5000068u, 0xaa1503e0u, 0x97bb4087u, 0x2a1603e0u, 
        0xaa1f03e1u, 0x94b29b61u, 0xf9401ea8u, 0x510006c2u, 0x531f7803u, 0x92401e64u, 
        0xaa1403e0u, 0x2a1f03e1u, 0xa9424ff4u, 0xf9400505u, 0xa94157f6u, 0xf84307feu, 
        0x1400083fu, 
    ];

    private static readonly uint[] IntroSort =
    [
        0xa9bc67feu, 0xa9015ff8u, 0xa90257f6u, 0xa9034ff4u, 0xf9401ca8u, 0xaa0503f7u, 
        0xaa0403f4u, 0x2a0303f8u, 0x2a0203f3u, 0x2a0103f6u, 0xaa0003f5u, 0xb5000068u, 
        0xaa1703e0u, 0x97bb382du, 0x6b16027fu, 0x540003edu, 0x51000718u, 0x4b160268u, 
        0x11000509u, 0x7100413fu, 0x5400030du, 0x3100071fu, 0x540003a0u, 0xf9401ee8u, 
        0x92401e83u, 0xaa1503e0u, 0x2a1603e1u, 0x2a1303e2u, 0xf9401104u, 0x9400029au, 
        0xf9401ee8u, 0x2a0003f9u, 0x11000401u, 0x92401e84u, 0xaa1503e0u, 0x2a1303e2u, 
        0xf9401505u, 0x2a1803e3u, 0x97ffffdau, 0x51000733u, 0x51000718u, 0x6b16027fu, 
        0x54fffcecu, 0x14000003u, 0x6b16027fu, 0x54000221u, 0xa9434ff4u, 0xa94257f6u, 
        0xa9415ff8u, 0xa8c467feu, 0xd65f03c0u, 0xf9401ee8u, 0x92401e83u, 0xaa1503e0u, 
        0x2a1603e1u, 0x2a1303e2u, 0xa9434ff4u, 0xf9400d04u, 0xa94257f6u, 0xa9415ff8u, 
        0xa8c467feu, 0x17ffe828u, 0x7100091fu, 0x54000100u, 0x7100051fu, 0x54000401u, 
        0xf9401ee8u, 0x92401e83u, 0xaa1503e0u, 0x2a1603e1u, 0x14000014u, 0xf9401ee8u, 
        0x51000678u, 0x92401e83u, 0xaa1503e0u, 0x2a1603e1u, 0x2a1803e2u, 0xf9400504u, 
        0x94001006u, 0xf9401ee8u, 0x92401e83u, 0xaa1503e0u, 0x2a1603e1u, 0x2a1303e2u, 
        0xf9400504u, 0x94000fffu, 0xf9401ee8u, 0x92401e83u, 0xaa1503e0u, 0x2a1803e1u, 
        0xf9400504u, 0x2a1303e2u, 0xa9434ff4u, 0xa94257f6u, 0xa9415ff8u, 0xa8c467feu, 
        0x14000ff4u, 0xf9401ee8u, 0x92401e83u, 0xaa1503e0u, 0x2a1603e1u, 0x2a1303e2u, 
        0xa9434ff4u, 0xf9400904u, 0xa94257f6u, 0xa9415ff8u, 0xa8c467feu, 0x17fff2b4u, 
    ];

    private static readonly uint[] Partition =
    [
        0xd10203ffu, 0xa9027bfdu, 0xa9036ffcu, 0xa90467fau, 0xa9055ff8u, 0xa90657f6u, 
        0xa9074ff4u, 0xf9401c88u, 0xaa0403f5u, 0xaa0303f7u, 0x2a0203f6u, 0x2a0103f4u, 
        0xaa0003f3u, 0x390073f7u, 0xb5000088u, 0xaa1503e0u, 0x97bb3573u, 0xf9401ea8u, 
        0x4b1402c9u, 0xf9400504u, 0x92401ee3u, 0x7100013fu, 0xaa1303e0u, 0x2a1403e1u, 
        0x1a89a529u, 0x0b890698u, 0x2a1803e2u, 0x94000d82u, 0xf9401ea8u, 0x92401ee3u, 
        0xaa1303e0u, 0x2a1403e1u, 0x2a1603e2u, 0xf9400504u, 0x94000d7bu, 0xf9401ea8u, 
        0x92401ee3u, 0xaa1303e0u, 0x2a1803e1u, 0x2a1603e2u, 0xf9400504u, 0x94000d74u, 
        0xf9401ea8u, 0xf878da77u, 0x937d7f18u, 0x510006dbu, 0xf9401100u, 0xaa1703e8u, 
        0xf9401c09u, 0xb5000069u, 0x97bb3551u, 0xf8786a68u, 0xf87bda69u, 0x6b14037fu, 
        0xf8386a69u, 0xf83bda68u, 0x540006cdu, 0x91002268u, 0xd100227au, 0xa900a3fbu, 
        0x6b16029fu, 0x1a96c29cu, 0x93407f88u, 0xcb34c11du, 0xf9400be8u, 0x8b34cd18u, 
        0xb400019du, 0xf9401ea8u, 0xf8408702u, 0x910073e0u, 0xaa1703e1u, 0xf9401903u, 
        0x946f8013u, 0x7100001fu, 0xd10007bdu, 0x11000694u, 0x54fffeccu, 0x14000002u, 
        0x2a1c03f4u, 0x93407f7du, 0x93407e9cu, 0x6b14037fu, 0x8b3bcf59u, 0x1a94b378u, 
        0xeb1c03bfu, 0x5400016du, 0xf9401ea8u, 0xf85f8722u, 0x910073e0u, 0xaa1703e1u, 
        0xd10007bdu, 0xf9401903u, 0x946f7fffu, 0x37fffee0u, 0x2a1d03fbu, 0x14000002u, 
        0x2a1803fbu, 0x6b1b029fu, 0x5400016au, 0xf9401ea8u, 0xf9401100u, 0xf9401c08u, 
        0xb5000048u, 0x97bb351cu, 0xf87bda68u, 0xf87c7a69u, 0xf83c7a68u, 0xf83bda69u, 
        0x17ffffd0u, 0xf94007fbu, 0xf9401ea8u, 0x937d7f75u, 0xf9401100u, 0xf9401c08u, 
        0xb5000048u, 0x97bb3510u, 0xf8756a68u, 0xf874da69u, 0x2a1403e0u, 0xf834da68u, 
        0xa9455ff8u, 0xf8356a69u, 0xa9474ff4u, 0xa94657f6u, 0xa94467fau, 0xa9436ffcu, 
        0xa9427bfdu, 0x910203ffu, 0xd65f03c0u, 
    ];

    private static readonly uint[] HeapSort =
    [
        0xa9bc67feu, 0xa9015ff8u, 0xa90257f6u, 0xa9034ff4u, 0xf9401c88u, 0xaa0403f3u, 
        0xaa0303f4u, 0x2a0203f5u, 0x2a0103f6u, 0xaa0003f7u, 0xb5000068u, 0xaa1303e0u, 
        0x97bb4fc9u, 0x4b1602a8u, 0x11000518u, 0x71000b1fu, 0x540004abu, 0x53017f19u, 
        0xf9401e68u, 0x92401e84u, 0xaa1703e0u, 0x2a1903e1u, 0x2a1803e2u, 0x2a1603e3u, 
        0xf9400505u, 0x94000494u, 0x71000739u, 0x54fffee8u, 0x71000b1fu, 0x5400030bu, 
        0x91000718u, 0x4b1603f9u, 0xf9401e68u, 0xf9400900u, 0xf9401c08u, 0xb5000048u, 
        0x97bb4fb1u, 0xf875dae8u, 0xf876dae9u, 0x0b150322u, 0xf836dae8u, 0x92401e84u, 
        0xaa1703e0u, 0xf835dae9u, 0x52800021u, 0x2a1603e3u, 0xf9401e68u, 0xf9400505u, 
        0x9400047du, 0xd1000718u, 0x510006b5u, 0xf1000b1fu, 0x54fffd8cu, 0xa9434ff4u, 
        0xa94257f6u, 0xa9415ff8u, 0xa8c467feu, 0xd65f03c0u, 
    ];

    private static readonly uint[] SwapIfGreater =
    [
        0xf81d0ffeu, 0xa90157f6u, 0xa9024ff4u, 0xf9401c88u, 0xaa0403f5u, 0x2a0203f4u, 
        0x2a0103f6u, 0xaa0003f3u, 0x390033e3u, 0xb5000068u, 0xaa1503e0u, 0x97bb27dbu, 
        0x6b1402dfu, 0x54000280u, 0xf9401ea8u, 0xf876da61u, 0x910033e0u, 0xf874da62u, 
        0xf9401103u, 0x946f72abu, 0x7100041fu, 0x5400018bu, 0xf9401ea8u, 0x937d7ed5u, 
        0x937d7e94u, 0xf9401500u, 0xf9401c08u, 0xb5000048u, 0x97bb27cau, 0xf8746a68u, 
        0xf8756a69u, 0xf8356a68u, 0xf8346a69u, 0xa9424ff4u, 0xa94157f6u, 0xf84307feu, 
        0xd65f03c0u, 
    ];

    private static readonly uint[] InsertionSort =
    [
        0xf81b0ffeu, 0xa90167fau, 0xa9025ff8u, 0xa90357f6u, 0xa9044ff4u, 0xf9401c88u, 
        0xaa0403f3u, 0x2a0203f6u, 0x2a0103f4u, 0xaa0003f5u, 0x390033e3u, 0xb5000068u, 
        0xaa1303e0u, 0x97bb450eu, 0x6b16029fu, 0x540003eau, 0x93407e97u, 0x93407ed8u, 
        0xaa1703f9u, 0xaa1903e8u, 0x91000739u, 0xf8797ab6u, 0xeb17011fu, 0x2a0803fau, 
        0x5400024bu, 0xf9401e68u, 0xf87adaa2u, 0x910033e0u, 0xaa1603e1u, 0xf9401503u, 
        0x946f8fd5u, 0x36f80140u, 0x937d7f48u, 0x11000749u, 0x5100075au, 0x6b14035fu, 
        0xf8686aa8u, 0xf829daa8u, 0x2a1a03e8u, 0x54fffe4au, 0x14000002u, 0x2a1a03e8u, 
        0x11000508u, 0xeb18033fu, 0xf828dab6u, 0x54fffcc1u, 0xa9444ff4u, 0xa94357f6u, 
        0xa9425ff8u, 0xa94167fau, 0xf84507feu, 0xd65f03c0u, 
    ];

    private static readonly uint[] DownHeap =
    [
        0xf81a0ffeu, 0xa9016ffcu, 0xa90267fau, 0xa9035ff8u, 0xa90457f6u, 0xa9054ff4u, 
        0xf9401ca8u, 0xaa0503f3u, 0x2a0303f4u, 0x2a0203f6u, 0x2a0103f7u, 0xaa0003f5u, 
        0x390033e4u, 0xb5000068u, 0xaa1303e0u, 0x97bb4b19u, 0x51000699u, 0x710002dfu, 
        0x0b170328u, 0x1a96a6c9u, 0x8b28cebcu, 0x13017d3au, 0xf9400398u, 0x6b17035fu, 
        0x540003ebu, 0x531f7afbu, 0xf9401e68u, 0x6b16037fu, 0x5400014au, 0x0b140369u, 
        0xf9401103u, 0x910033e0u, 0x5100052au, 0xf869daa2u, 0xf86adaa1u, 0x946f95ddu, 
        0xf9401e68u, 0x2a407f7bu, 0x0b1b0329u, 0xf9401103u, 0x910033e0u, 0x8b29cebcu, 
        0xaa1803e2u, 0xf9400381u, 0x946f95d4u, 0x37f80100u, 0xf9400388u, 0x0b170329u, 
        0x6b1a037fu, 0x2a1b03f7u, 0xf829daa8u, 0x54fffccdu, 0x14000003u, 0x0b170328u, 
        0x8b28cebcu, 0xf9000398u, 0xa9454ff4u, 0xa94457f6u, 0xa9435ff8u, 0xa94267fau, 
        0xa9416ffcu, 0xf84607feu, 0xd65f03c0u, 
    ];

    private static readonly uint[] Log2 =
    [
        0x34000180u, 0x2a0003e8u, 0xd2e86609u, 0xaa090108u, 0xd2f86609u, 0x9e670100u, 
        0x9e670121u, 0x1e612800u, 0x9e660008u, 0x9374fd08u, 0x510ffd00u, 0xd65f03c0u, 
        0x12800000u, 0xd65f03c0u, 
    ];
}
