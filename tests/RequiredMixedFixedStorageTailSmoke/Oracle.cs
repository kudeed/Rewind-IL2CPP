using System.Runtime.InteropServices;

namespace Unity.Collections
{
    [StructLayout(LayoutKind.Explicit, Size = 16)]
    public struct FixedBytes16Align8
    {
        [FieldOffset(0)] public ulong byte0000;
        [FieldOffset(8)] public ulong byte0008;
    }

    [StructLayout(LayoutKind.Explicit, Size = 512)]
    public struct FixedBytes512Align8
    {
        [FieldOffset(0)] public FixedBytes16Align8 offset0000;
        [FieldOffset(16)] public FixedBytes16Align8 offset0016;
        [FieldOffset(32)] public FixedBytes16Align8 offset0032;
        [FieldOffset(48)] public FixedBytes16Align8 offset0048;
        [FieldOffset(64)] public FixedBytes16Align8 offset0064;
        [FieldOffset(80)] public FixedBytes16Align8 offset0080;
        [FieldOffset(96)] public FixedBytes16Align8 offset0096;
        [FieldOffset(112)] public FixedBytes16Align8 offset0112;
        [FieldOffset(128)] public FixedBytes16Align8 offset0128;
        [FieldOffset(144)] public FixedBytes16Align8 offset0144;
        [FieldOffset(160)] public FixedBytes16Align8 offset0160;
        [FieldOffset(176)] public FixedBytes16Align8 offset0176;
        [FieldOffset(192)] public FixedBytes16Align8 offset0192;
        [FieldOffset(208)] public FixedBytes16Align8 offset0208;
        [FieldOffset(224)] public FixedBytes16Align8 offset0224;
        [FieldOffset(240)] public FixedBytes16Align8 offset0240;
        [FieldOffset(256)] public FixedBytes16Align8 offset0256;
        [FieldOffset(272)] public FixedBytes16Align8 offset0272;
        [FieldOffset(288)] public FixedBytes16Align8 offset0288;
        [FieldOffset(304)] public FixedBytes16Align8 offset0304;
        [FieldOffset(320)] public FixedBytes16Align8 offset0320;
        [FieldOffset(336)] public FixedBytes16Align8 offset0336;
        [FieldOffset(352)] public FixedBytes16Align8 offset0352;
        [FieldOffset(368)] public FixedBytes16Align8 offset0368;
        [FieldOffset(384)] public FixedBytes16Align8 offset0384;
        [FieldOffset(400)] public FixedBytes16Align8 offset0400;
        [FieldOffset(416)] public FixedBytes16Align8 offset0416;
        [FieldOffset(432)] public FixedBytes16Align8 offset0432;
        [FieldOffset(448)] public FixedBytes16Align8 offset0448;
        [FieldOffset(464)] public FixedBytes16Align8 offset0464;
        [FieldOffset(480)] public FixedBytes16Align8 offset0480;
        [FieldOffset(496)] public FixedBytes16Align8 offset0496;
    }

    [StructLayout(LayoutKind.Sequential)]
    public struct FixedList512Bytes<T> where T : unmanaged
    {
        public FixedBytes512Align8 data;
    }
}

namespace ManagedTail280
{
    [StructLayout(LayoutKind.Sequential)]
    public struct Float3 { public float x, y, z; }
    [StructLayout(LayoutKind.Sequential)]
    public struct Point { public Float3 localA, localB, localN; public float sep; }
    [StructLayout(LayoutKind.Sequential)]
    public struct Patch
    {
        public Unity.Collections.FixedList512Bytes<Point> points;
        public Float3 normal;
        public float depth;
    }

    public static class Oracle
    {
        // Independent ordinary managed byte operations. No Rewind types,
        // implementation helpers, inferred field partition or Unity calls.
        public static void Original(byte[] source, byte[] scratch, byte[] target, bool copied)
        {
            byte low = 0, high = 0;
            if (copied)
            {
                low = source[16]; high = source[17];
                Array.Copy(source, 18, scratch, 16, 526);
            }
            else Array.Clear(scratch, 16, 526);
            target[16] = low; target[17] = high;
            Array.Copy(scratch, 16, target, 18, 526);
        }
    }

    public unsafe delegate void TailOperation(void* source, void* scratch, void* target, bool copied);
}

namespace Unity.Collections.LowLevel.Unsafe
{
    // This fixture-owned managed stand-in executes byte operations only.
    // It is not Unity's NativeArray/SafetyHandle or a game implementation.
    public static unsafe class UnsafeUtility
    {
        public static readonly List<string> Trace = [];
        public static void MemCpy(void* destination, void* source, long bytes)
        {
            Trace.Add("C" + bytes);
            Buffer.MemoryCopy(source, destination, bytes, bytes);
        }
        public static void MemSet(void* destination, byte value, long bytes)
        {
            Trace.Add("Z" + bytes);
            new Span<byte>(destination, checked((int)bytes)).Fill(value);
        }
    }
}
