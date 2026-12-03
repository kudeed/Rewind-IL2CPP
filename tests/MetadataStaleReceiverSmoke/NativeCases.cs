using System.Buffers.Binary;
using System.Security.Cryptography;
using Rewind.Binary;

internal sealed record NativeCase(string Name, ulong Start, ulong End, ulong Call, bool Boolean, string Sha, uint[] Words);
internal static class NativeCases
{
    internal static readonly NativeCase FireEffect = new("FireEffect", 0x212BB80, 0x212BC44, 0x212BA1C, false,
        "e883aff4ae689033dd00e14f7c92ab5db9c0a5347931456f5405b564d852205d",
        [0xf81e0ffeu, 0xa9014ff4u, 0xb0017313u, 0x90015ab4u, 0x39625668u, 0xf943b294u, 0x370001e8u, 0x90015ac0u, 0xf9430c00u, 0x97f806ecu, 0xd0015aa0u, 0xf9465800u, 0x97f806e9u, 0x90015aa0u, 0xf943b000u, 0x97f806e6u, 0xb0015ac0u, 0xf9407800u, 0x97f806e3u, 0x52800028u, 0x39225668u, 0xf9400280u, 0xb940e008u, 0x35000048u, 0x97f8073bu, 0xaa1f03e0u, 0x947977b7u, 0xb40002a0u, 0xd0015aa8u, 0xf9465908u, 0xf9400101u, 0x941b2af9u, 0xb40001a0u, 0xb0015ac8u, 0xf9407908u, 0xaa0003f3u, 0xaa1f03e1u, 0xf9400100u, 0x9404b2e9u, 0xf9400e60u, 0xb4000100u, 0xa9414ff4u, 0xaa1f03e1u, 0xf84207feu, 0x17ff7a5du, 0xa9414ff4u, 0xf84207feu, 0xd65f03c0u, 0x97f8076bu]);
    internal static readonly NativeCase GameState = new("GameState", 0x212BDA8, 0x212BEAC, 0x212BAD8, true,
        "fffed906344fa9678fda4b3c4a5cdc1e61db9a731152e6f7158503642d6a2b5b",
        [0xa9bf4ffeu, 0xb0017313u, 0x39626a68u, 0x370001e8u, 0x90015a80u, 0xf9425c00u, 0x97f80665u, 0x90015ac0u, 0xf9430c00u, 0x97f80662u, 0xd0015aa0u, 0xf9465800u, 0x97f8065fu, 0x90015aa0u, 0xf943b000u, 0x97f8065cu, 0x52800028u, 0x39226a68u, 0xb0017313u, 0x39538a68u, 0x350000c8u, 0xb0015aa0u, 0xf942f000u, 0x97f80654u, 0x52800028u, 0x39138a68u, 0xb0015aa8u, 0xf942f108u, 0xf9400108u, 0xf9405d08u, 0xf9400108u, 0xb40003c8u, 0x90015aa8u, 0xf943b108u, 0xf9400100u, 0xb940e008u, 0x35000048u, 0x97f806a4u, 0xaa1f03e0u, 0x94797720u, 0xb4000300u, 0xd0015aa8u, 0xf9465908u, 0xf9400101u, 0x941b2a62u, 0xb4000200u, 0x90015a88u, 0xf9425d08u, 0xf9400c13u, 0xf9400108u, 0xb940e109u, 0x35000069u, 0xaa0803e0u, 0x97f80694u, 0xaa1303e0u, 0xaa1f03e1u, 0xaa1f03e2u, 0x9497a5deu, 0x2a2003e8u, 0x12000100u, 0x14000002u, 0x2a1f03e0u, 0xa8c14ffeu, 0xd65f03c0u, 0x97f806d1u]);
}
internal sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal CodeImage(NativeCase sample, string mutation)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = 0x212B900; Memory = new byte[0x600];
        byte[] original = new byte[sample.Words.Length * 4];
        for (int i = 0; i < sample.Words.Length; i++)
            BinaryPrimitives.WriteUInt32LittleEndian(original.AsSpan(i * 4), sample.Words[i]);
        if (Convert.ToHexStringLower(SHA256.HashData(original)) != sample.Sha)
            throw new Exception(sample.Name + " original native fixture hash mismatch");
        original.CopyTo(Memory.AsSpan((int)(sample.Start - MemoryBase)));
        Write(sample.Call, 0x94000000u | (uint)((sample.Start - sample.Call) / 4));
        if (mutation == "wrong-bl") Write(sample.Call, U32(sample.Call) + 1);
        if (mutation == "cold-read") Write(sample.Start + (sample.Boolean ? 4UL : 7UL) * 4, 0xd503201f);
        if (mutation == "warm-read") Write(sample.Start + (sample.Boolean ? 34UL : 21UL) * 4, 0xf9400000);
        if (mutation == "call-before-kill") Write(sample.Start, 0x94000000);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        FunctionTable.Add(new FunctionRange(sample.Start, sample.End, 0));
    }
    private void Write(ulong address, uint word) =>
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(address - MemoryBase)), word);
}
