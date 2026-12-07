using System.Buffers.Binary;
using System.Security.Cryptography;
using Rewind.Analysis.Arm64;

internal static class ScalarBankReceiverCases
{
    private const ulong Start = 0x1000;
    private const uint Kill = 0xD2800000u, Ret = 0xD65F03C0u, Read = 0xAA0003E1u;

    internal static int Run()
    {
        int failed = 0, positive = 0, negative = 0;
        void Check(bool accepted, string name)
        {
            if (accepted) return;
            Console.Error.WriteLine("scalar-bank receiver: " + name); failed++;
        }
        void Prove(string name, uint[] words, bool expected)
        {
            if (expected) positive++; else negative++;
            bool actual = Arm64ReceiverProof.IsUnused(new CodeImage(words), Start, Start + (ulong)words.Length * 4);
            Check(actual == expected, name + ": " + actual + " expected " + expected);
        }
        foreach (uint word in new[] { 0x7EA9D400u, 0x7EE9D400u })
        {
            A64Instruction instruction = A64Decoder.Decode(word, Start);
            Check(instruction.Op == A64Op.VecOp && instruction.Imm == (long)VecKind.FAbd &&
                instruction.Imm2 == 3 && instruction.Rd == 0 && instruction.Rn == 0 && instruction.Rm == 9 &&
                instruction.ElemSize == ((word & 0x400000u) == 0 ? 4 : 8),
                "exact scalar S/D FABD decoder contract");
            Prove("FABD before actual GP kill", [word, Kill, Ret], true);
            Prove("FP destination zero is not GP kill", [word, Ret], false);
            Prove("FABD cannot hide subsequent GP read", [word, Read, Kill, Ret], false);
            Prove("GP-to-FP x0 read remains a read", [word, 0x9E670008u, Kill, Ret], false);
            Prove("vector address still reads x0", [word, 0x3DC00008u, Kill, Ret], false);
        }
        Prove("vector FABD is outside the scalar permission", [0x6EA9D400u, Kill, Ret], false);
        Prove("other VecOp is not implicitly admitted", [0x6E681C00u, Kill, Ret], false);
        Prove("unknown vector operation remains refused", [0x4EE81C00u, Kill, Ret], false);

        foreach (uint word in new[] { 0x1A9FC7E0u, 0x9A9FC7E0u })
        {
            A64Instruction instruction = A64Decoder.Decode(word, Start);
            Check(instruction.Op == A64Op.Csinc && instruction.Rd == 0 && instruction.Rn == 31 &&
                instruction.Rm == 31 && instruction.Cond == 12 && instruction.Is64 == ((word >> 31) != 0),
                "exact W/X CSET decoder contract");
            Prove("CSET zero-register inputs completely overwrite x0", [word, Ret], true);
            Prove("read before CSET is still an observation", [Read, word, Ret], false);
            Prove("CSINC left source x0 is not CSET", [word & ~(31u << 5), Ret], false);
            Prove("CSINC right source x0 is not CSET", [word & ~(31u << 16), Ret], false);
            Prove("non-ZR source is outside the narrow CSET contract", [(word & ~(31u << 5)) | (1u << 5), Ret], false);
            Prove("general CSEL is outside the narrow CSET contract", [word & ~0x400u, Ret], false);
            Prove("AL condition is outside the CSET alias", [(word & ~0xF000u) | 0xE000u, Ret], false);
        }
        Prove("original CSET w8 is not x0 overwrite", [0x1A9FC7E8u, Ret], false);
        Prove("original two CSETs then AND w0 kill", [0x1A9FC7E8u, 0x1A9F47E9u, 0x0A080120u, Ret], true);
        Prove("ZR destination is not a discarded receiver proof", [0x1A9FC7FFu, Kill, Ret], false);

        // Byte-for-byte native bodies/closed paths from 1376's callees. Internal
        // branches retain their PC-relative offsets. The receiver proof stops
        // at real GP kills before any external metadata call, without executing
        // that call or relying on an ABI-clobber assumption.
        uint[] collision =
        [
        0x6DB93BEFu, 0x6D0133EDu, 0x6D022BEBu, 0x6D0323E9u, 0xF90023FEu, 0xA90557F6u, 0xA9064FF4u, 0xB900003Fu,
        0xB00174B4u, 0x4EA11C2Eu, 0x4EA01C0Fu, 0x1E260840u, 0x1E270861u, 0x395C6688u, 0x1E212800u, 0x1E2703E1u,
        0x1E212800u, 0xAA0103F3u, 0x4EA51CACu, 0x4EA41C8Du, 0x4EA31C6Au, 0x4EA21C4Bu, 0x1E20C009u, 0x2D091FE6u,
        0x350000C8u, 0xF0015C40u, 0xF9459800u, 0x97F8D68Bu, 0x52800028u, 0x391C6688u, 0xF0015C55u, 0xF9459AB5u,
        0x90FF60E9u, 0xBD4E7928u, 0x1E2E1000u, 0xF94002A8u, 0x1E241002u, 0x1E206923u, 0x1E280863u, 0xF9405D08u,
        0x7EA9D400u, 0xBD400101u, 0x1E220821u, 0x1E212060u, 0x1E21CC61u, 0x1E212000u, 0x54000884u, 0xB00174B6u,
        0x1E2F39ADu, 0x1E2E3989u, 0x395C76C8u, 0x1E2D0960u, 0x1E290941u, 0x1E212800u, 0x1E20096Bu, 0x1E20094Au,
        0x350000C8u, 0xF0015C00u, 0xF9411800u, 0x97F8D66Bu, 0x52800028u, 0x391C76C8u, 0xF0015C08u, 0xF9411908u,
        0x1E2D396Bu, 0x1E29394Au, 0xF9400100u, 0xB940E008u, 0x35000048u, 0x97F8D6BFu, 0x395C6688u, 0x1E2B0960u,
        0x1E2A0941u, 0x1E212800u, 0x1E21C00Cu, 0x350000C8u, 0xF0015C40u, 0xF9459800u, 0x97F8D658u, 0x52800028u,
        0x391C6688u, 0xF94002A8u, 0x1E20C181u, 0x1E2703E0u, 0x1E241003u, 0xF9405D08u, 0x1E206821u, 0x1E280824u,
        0xBD400102u, 0x1E230841u, 0x1E212080u, 0x1E21CC82u, 0x7EACD403u, 0x1E222060u, 0x54000244u, 0xBD404BE4u,
        0x1E2C1962u, 0x1E2C1943u, 0x1E220882u, 0xBD404FE4u, 0x1E230883u, 0x1E232842u, 0x1E20C043u, 0x1E206863u,
        0x1E280863u, 0x1E212060u, 0x1E21CC61u, 0x7EA2D400u, 0x1E212000u, 0x540000A4u, 0x1E221980u, 0xBD000260u,
        0x52800020u, 0x14000002u, 0x2A1F03E0u, 0xA9464FF4u, 0xA94557F6u, 0xF94023FEu, 0x6D4323E9u, 0x6D422BEBu,
        0x6D4133EDu, 0x6CC73BEFu, 0xD65F03C0u,
        ];
        uint[] getMin =
        [
        0x90FF60E8u, 0xBD4CC905u, 0x90FF60E8u, 0xBD4E0D07u, 0x1E212000u, 0x1E21CC04u, 0x1E20CC21u, 0x1E2238A0u,
        0x1E272845u, 0x1E202080u, 0x1E2703E6u, 0x54000244u, 0x1E252020u, 0x5400020Cu, 0x1E214046u, 0x1E262020u,
        0x1E20C071u, 0x1E26CC30u, 0x1E222080u, 0x1E224C86u, 0x1E272220u, 0x540000A5u, 0x1E262A02u, 0x1E2C1003u,
        0x1E230846u, 0x14000004u, 0x1E202068u, 0x5400004Du, 0x4EB01E06u, 0x1E252020u, 0x1A9FC7E8u, 0x1E202080u,
        0x1A9F47E9u, 0x0A080120u, 0xBD000026u, 0xD65F03C0u,
        ];
        void Original(string name, uint[] words, string expectedHash)
        {
            byte[] bytes = new byte[words.Length * 4];
            for (int index = 0; index < words.Length; index++)
                BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(index * 4), words[index]);
            Check(Convert.ToHexString(SHA256.HashData(bytes)).Equals(expectedHash, StringComparison.OrdinalIgnoreCase),
                name + ": original native slice hash");
            Prove(name, words, true);
        }
        Original("Collision 0x20F7CBC..0x20F7EA8", collision,
            "56df59364aa9c1a41cc389ea2fca0ea6730a247823e0a2e724ecbe55f78a4487");
        Original("GetMin 0x20F7EA8..RET 0x20F7F34", getMin,
            "c0f82051320195f2116eff642bbb13299d0d42ff48dfe0b21a1ea4fdc6fdcb0b");
        uint[] readCollision = [.. collision]; readCollision[(0x20F7D5C - 0x20F7CBC) / 4] = Read;
        Prove("original Collision fast path reads receiver", readCollision, false);
        uint[] readGetMin = [.. getMin]; readGetMin[(0x20F7F20 - 0x20F7EA8) / 4] &= ~(31u << 5);
        Prove("original GetMin CSET changed to receiver-dependent CSINC", readGetMin, false);
        Console.WriteLine($"SCALAR_BANK_RECEIVER_NATIVE_PROOF positive={positive} negative={negative} failed={failed}");
        return failed;
    }
}
