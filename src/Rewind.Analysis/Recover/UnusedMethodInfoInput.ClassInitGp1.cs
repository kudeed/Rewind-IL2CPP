using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // Complete original bodies, with only BL displacements variable. Every
    // incoming-live BL below is rebound to its full body or raw ELF API identity;
    // calls after a real x1 kill remain opaque effects. Relative local branches,
    // loads/stores, exclusive loops and every x1 operand are literal instructions.
    private const string ClassInitGp1Body = "ff0302d1fe6704a9f85f05a9f65706a9f44f07a9f60300aac80e4eb8e8000034f44f47a9f65746a9f85f45a9fe6744a9ff030291c0035fd6f30300aaaffbff97989201d0085344f9949201d094822191979201d01f0008ebc01b0054f50300aae9031f2a88fe5f881f01096bc100005429050011897e0a888a0000352a008052030000145f3f03d5ea031f2a1f09007160000054e903082a6afeff3448010034590080524100805202008012e00314aa823e009488fe5f88997e0988c9ffff3528ffff35155304f928008052e8aa08b928008052c9fe5f883f05007161030054c8fe098889ffff35bf3b03d5e8aa48b9080500716bf9ff5421170054889201d0088122911f0100f91f0900b9887e5f889ffe0988c9ffff351f09007121f8ff54f44f47a9f65746a9f85f45a9fe6744a9809201d00080219121008052e2031f2aff030291733e00145f3f03d5bf3b03d5787203912800805209ff5f883f050071e103005408ff098889ffff35bf3b03d5e8aa48b9080500710b02005481130054889201d0088122911f0100f91f0900b9887e5f889ffe0988c9ffff351f090071c1000054809201d00080219121008052e2031f2a573e0094d9ddfe9769a2039128fd5fc81f0100eb610a005420fd0ac88affff3529008052510000145f3f03d5bf3b03d575a20391cdddfe97bffe5fc8a0fe08c8c8ffff35bf3b03d5280080521fff5f8808ff0988c9ffff35bf3b03d5e8aa48b9080500710b020054410e0054889201d0088122911f0100f91f0900b9887e5f889ffe0988c9ffff351f090071c1000054809201d00080219121008052e2031f2a2f3e0094e00313aaff1f00f942fffd97a00000b4e3e30091e1031faae2031faa81060094bffe5fc8bffe08c8c8ffff35bf3b03d5e81f40f9080600b460820091e8230091e1031f2af4230091a2eefe97e8234039e90f40f98a0240b21f0100724101899ae06dff9000843f91e8830091969cfe97e823403968000036e00f40f98bb2a994e8834039e90743a9ea8300914a0140b21f0100724001899a448cfe97e10300aae00313aabdf6fd97e8834039e8020036e01b40f97db2a994140000145f3f03d5e9031f2a3f010071bf3b03d50810889a1f0100eba0e7ff5428008052c9fe5f883f050071c1010054c8fe098889ffff350500001428008052dffe5f88c8fe0988c9ffff35bf3b03d560da40b9e0e5ff345542ff97e1031faa3389fe975f3f03d5bf3b03d5746203913500805288fe5f88080200359ffe0888a8ffff35bf3b03d520008052e1031f2a5dddfe97c8fe5f881f05007181000054d5fe088888ffff35e9ffff175f3f03d5bf3b03d5f0ffff175f3f03d5e4ffff17e8aa48b9080500113dffff17e8aa08b910ffff17e8aa08b99cffff17e8aa08b972ffff17e8234039f30300aa08010036e00f40f905000014e8834039f30300aa68000036e01b40f93ab2a994e00313aa62bc0194";
    private const string ClassInitHandleGp1Body = "fe0f1bf8fa6701a9f85f02a9f65703a9f44f04a908080012180500511f0f007169000054f4031faa53000014f403002a177c035382b80094199401b0288346f9139401b073023391169401b01f0008eb400a0054f50300aae9031f2a68fe5f881f01096bc100005429050011697e0a888a0000352a008052030000145f3f03d5ea031f2a1f09007160000054e903082a6afeff34480100345a0080524100805202008012e00313aa55fb009468fe5f887a7e0988c9ffff3528ffff35358306f928008052c982019029012f912a15188b4a1140b9c80a0db9ff020a6b820200540aeb7bd32a696af88b7e08534a596bb84a25d71aca0100362915188b2a514039290540f95f050071214d378b280400540000009000002091ae50fe97c80a4db91f0400b1f403809a02000014f4031faa080500710b02005461030054089401b0080134911f0100f91f0900b9687e5f887ffe0988c9ffff351f090071c1000054009401b00000339121008052e2031f2a39fb0094e00314aaf44f44a9f65743a9f85f42a9fa6741a9fe0745f8c0035fd6340040f9e7ffff17c80a4db908050011c9ffff17c80a0db9f3ffff17";
    private const string ClassInitMethodGp1Body = "08d8443968001037e0031faac0035fd6c172ffd0212031910200801203008152e4031faa75f6ff17";
    private const string ClassInitGp1Lsda = "ffff011700b8050000b80510f40700f005108808008006a4020000";

    private static bool CaptureClassInitGp1Closure(CleanupNativeBinding binding, ulong thunk)
    {
        ElfImage image = binding.Image;
        bool Tail(ulong at, out ulong target)
        {
            target = 0;
            if (!binding.Bind(at, 4) ||
                A64Decoder.Decode(image.U32(at), at) is not { Op: A64Op.B, Target: > 0 } branch ||
                branch.Target == at || !Arm64ReceiverProof.ExactDirectTransfer(image, at, branch.Target, true))
                return false;
            target = branch.Target; return true;
        }

        bool Body(ulong at, string profile, bool api, out Dictionary<int, ulong> calls)
        {
            calls = [];
            byte[] expected = Convert.FromHexString(profile);
            if (!binding.Bind(at, expected.Length, api)) return false;
            for (int index = 0; index < expected.Length / 4; index++)
            {
                ulong pc = at + (ulong)index * 4;
                uint word = image.U32(pc), original = BinaryPrimitives.ReadUInt32LittleEndian(expected.AsSpan(index * 4));
                if ((original & 0xFC000000) != 0x94000000)
                {
                    if (word != original) return false;
                    continue;
                }
                if (A64Decoder.Decode(word, pc) is not { Op: A64Op.Bl, Target: > 0 } call ||
                    call.Target >= at && call.Target < at + (ulong)expected.Length ||
                    !Arm64ReceiverProof.ExactDirectTransfer(image, pc, call.Target, false)) return false;
                calls.Add(index, call.Target);
            }
            return true;
        }

        if (!Tail(thunk, out ulong implementation) ||
            !Body(implementation, ClassInitGp1Body, true, out var calls) ||
            !binding.Header.TryFde(image, implementation, out ulong fde) ||
            !image.TrySpan(fde, 25, out var rawFde) || rawFde[16] != 8) return false;
        ulong lsda;
        try
        {
            long address = checked((long)fde + 17 + BinaryPrimitives.ReadInt64LittleEndian(rawFde[17..]));
            if (address <= 0) return false;
            lsda = (ulong)address;
        }
        catch (OverflowException) { return false; }
        byte[] lsdaProfile = Convert.FromHexString(ClassInitGp1Lsda);
        if (!NativeMetadataReadOnly(image, lsda, (ulong)lsdaProfile.Length) ||
            !image.TrySpan(lsda, lsdaProfile.Length, out var table) || !table.SequenceEqual(lsdaProfile)) return false;

        // At entry, x1 is neither copied nor saved. The literal normal-flow
        // graph can return with x1 unchanged; this never grants a physical kill.
        // Its only x1 overwrites while the incoming value is live are indexes
        // 41, 78, 107, 147, 155, 166, 219 and 231. Atomic retry loops touch
        // other registers only. Every remaining incoming-live call is listed:
        // pthread_self thunk (15), its alias (110/122), class method lookup
        // (152), and exception-handle lookup (218).
        // Raw LSDA rows +696..712 -> +1012 and +752..768 -> +1032 are cleanup
        // only, and both are strictly after the actual W1 kill at +664.
        // Thus no incoming-live path enters a landing pad; no EH edge is erased.
        if (!calls.TryGetValue(15, out ulong threadThunk) ||
            !calls.TryGetValue(110, out ulong alias) || calls.GetValueOrDefault(122) != alias ||
            !calls.TryGetValue(152, out ulong method) || !calls.TryGetValue(218, out ulong handle) ||
            !Tail(threadThunk, out ulong pthreadSelf) || !Tail(alias, out ulong aliasTarget) ||
            aliasTarget != threadThunk ||
            !Body(method, ClassInitMethodGp1Body, false, out var methodCalls) || methodCalls.Count != 0 ||
            !Body(handle, ClassInitHandleGp1Body, false, out var handleCalls) ||
            handleCalls.GetValueOrDefault(13) != threadThunk ||
            NativeCppExceptionImports.CaptureThreadSelf(binding.Program, binding.Header, pthreadSelf) is not { } imported)
            return false;

        // Method lookup is RET or ADRP X1 before its tail branch. Handle lookup
        // first calls the same pthread_self thunk at index 13; it then returns
        // without reading incoming x1 or overwrites it at 39, 66 or 90. In
        // particular, LDR X20,[X1] at 100 is dominated by ADD X1 at 66.
        // pthread_self(void) is a no-input ABI contract, not a clobber or purity
        // claim. Its PLT/GOT/dynsym/JUMP_SLOT and all metadata bytes are bound.
        binding.Add(imported);
        binding.Add(() => NativeMetadataReadOnly(image, lsda, (ulong)lsdaProfile.Length) &&
            image.TrySpan(lsda, lsdaProfile.Length, out var current) && current.SequenceEqual(lsdaProfile));
        return true;
    }
}
