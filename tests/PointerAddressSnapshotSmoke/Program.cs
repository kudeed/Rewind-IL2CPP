using System.Buffers.Binary;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text.Json;
using Rewind.Analysis.Hir;

internal static class Program
{
    internal static int Checks;
    internal static int RuntimeCases;
    internal static void Check(bool ok, string label)
    {
        if (!ok) throw new InvalidOperationException(label);
        Checks++;
    }

    private static unsafe void Arithmetic(IndexShape shape)
    {
        var fixture = new Fixture(shape);
        HMethod body = fixture.Build();
        Check(body.Problems.Count == 0, shape + " HIR: " + string.Join("; ", body.Problems));
        using var emitted = new Emitted(fixture, body);
        object[] values = shape switch {
            IndexShape.Unsigned32 or IndexShape.UnsignedProduct32 =>
                new uint[] { 0, 1, 33554431, 33554432, 2147483648, uint.MaxValue }.Cast<object>().ToArray(),
            IndexShape.Signed64 =>
                new long[] { long.MinValue, -4294967296, -33554432, -1, 0, 1, 33554432, 4294967296, long.MaxValue }.Cast<object>().ToArray(),
            IndexShape.Unsigned64 =>
                new ulong[] { 0, 1, 33554432, 4294967296, 0x8000000000000000UL, ulong.MaxValue }.Cast<object>().ToArray(),
            _ => new int[] { int.MinValue, -33554433, -33554432, -1, 0, 1, 33554431, 33554432, 33554433, int.MaxValue }.Cast<object>().ToArray()
        };
        foreach (object index in values)
        {
            const ulong start = 0x10000000000;
            ulong bytes = shape switch {
                IndexShape.Unsigned32 => unchecked((ulong)(uint)index * 64),
                IndexShape.Signed32 => unchecked((ulong)((long)(int)index * 64)),
                IndexShape.Unsigned64 => unchecked((ulong)index * 64),
                IndexShape.Signed64 => unchecked((ulong)((long)index * 64)),
                IndexShape.UnsignedProduct32 => unchecked((uint)index * 64),
                _ => unchecked((ulong)(long)unchecked((int)index * 64))
            };
            ulong expected = unchecked(start + bytes);
            object pointer = Pointer.Box((void*)start, emitted.PacketType.MakePointerType());
            object result = emitted.Run.Invoke(null, [pointer, index])!;
            ulong actual = (ulong)Pointer.Unbox(result);
            Check(actual == expected, shape + " native-width byte address at " + index +
                ": got " + actual.ToString("X") + ", expected " + expected.ToString("X"));
            RuntimeCases++;
        }
        if (shape is IndexShape.Signed32 or IndexShape.Unsigned32)
        {
            int extension = Array.IndexOf(emitted.Opcodes, shape == IndexShape.Signed32 ? "conv.i8" : "conv.u8");
            int multiply = Array.IndexOf(emitted.Opcodes, "mul");
            Check(extension >= 0 && multiply > extension, shape + " widens before byte multiplication");
        }
        if (shape is IndexShape.SignedProduct32 or IndexShape.UnsignedProduct32)
        {
            int extension = Array.IndexOf(emitted.Opcodes,
                shape == IndexShape.SignedProduct32 ? "conv.i8" : "conv.u8");
            int multiply = Array.IndexOf(emitted.Opcodes, "mul");
            Check(multiply >= 0 && extension > multiply, shape + " keeps explicit native Int32 product wrapping");
        }
    }

    internal static unsafe void Snapshot(bool fresh, bool split = false)
    {
        var fixture = new Fixture(snapshot: true, fresh: fresh, split: split);
        HMethod body = fixture.Build();
        Check(body.Problems.Count == 0, "snapshot HIR: " + string.Join("; ", body.Problems));
        using var emitted = new Emitted(fixture, body);
        int captures = fresh ? 2 : 1;
        Check(emitted.PointerGetterCalls == captures && emitted.IndexGetterCalls == captures,
            "same SSA capture is reused; independently loaded addresses keep both producers");
        foreach (int index in new[] { -1, 0, 1 })
        {
            byte[] first = Enumerable.Range(0, 384).Select(i => (byte)(i * 17 + 3)).ToArray();
            byte[] second = Enumerable.Range(0, 384).Select(i => (byte)(i * 31 + 5)).ToArray();
            int original = 64 + index * 64, later = 64 + (index + 1) * 64;
            BinaryPrimitives.WriteInt32LittleEndian(first.AsSpan(original + 28), 41);
            BinaryPrimitives.WriteInt32LittleEndian(second.AsSpan(later + 28), 83);
            byte[] expectedFirst = (byte[])first.Clone(), expectedSecond = (byte[])second.Clone();
            BinaryPrimitives.WriteInt32LittleEndian(expectedFirst.AsSpan(original + 32), 100);
            if (fresh) BinaryPrimitives.WriteInt32LittleEndian(expectedSecond.AsSpan(later + 24), 90);
            else BinaryPrimitives.WriteInt32LittleEndian(expectedFirst.AsSpan(original + 24), 48);
            GCHandle a = GCHandle.Alloc(first, GCHandleType.Pinned), b = GCHandle.Alloc(second, GCHandleType.Pinned);
            try
            {
                void* firstBase = (void*)(a.AddrOfPinnedObject() + 64);
                void* secondBase = (void*)(b.AddrOfPinnedObject() + 64);
                object receiver = emitted.Carrier();
                emitted.Set(receiver, "<Pointer>k__BackingField", Pointer.Box(firstBase, emitted.PacketType.MakePointerType()));
                emitted.Set(receiver, "<Index>k__BackingField", index);
                emitted.Set(receiver, "NextPointer", Pointer.Box(secondBase, emitted.PacketType.MakePointerType()));
                object result = emitted.Run.Invoke(null, [receiver])!;
                Check((ulong)Pointer.Unbox(result) == unchecked((ulong)firstBase + (ulong)(long)(index * 64)),
                    "returned address remains the original native snapshot");
                Check(emitted.Counter(receiver, "PointerReads") == captures &&
                    emitted.Counter(receiver, "IndexReads") == captures && emitted.Counter(receiver, "Mutations") == 1,
                    "producer cardinality and callback occurrence preserved");
                Check(first.SequenceEqual(expectedFirst) && second.SequenceEqual(expectedSecond),
                    "all bytes preserve original pointer/index snapshot across mutating callback");
                RuntimeCases++;
            }
            finally { a.Free(); b.Free(); }
        }
    }

    private static void Main(string[] args)
    {
        if (args is ["--cross-block-only"])
        {
            CrossBlockCases.Run();
            Console.WriteLine(JsonSerializer.Serialize(new { checks = Checks, runtime_cases = RuntimeCases,
                actual_game_executed = false, native_arm64_executed = false }));
            return;
        }
        if (args is ["--phi-only"])
        {
            RuntimeCases = PhiCases.Run();
            Console.WriteLine(JsonSerializer.Serialize(new { checks = Checks, runtime_cases = RuntimeCases,
                actual_game_executed = false, native_arm64_executed = false }));
            return;
        }
        Check(Environment.Is64BitProcess, "native pointer runtime is 64-bit");
        foreach (IndexShape shape in Enum.GetValues<IndexShape>()) Arithmetic(shape);
        Snapshot(false);
        Snapshot(true);
        Snapshot(true, split: true);
        HMethod wrongStride = new Fixture(snapshot: true, stride: 32).Build();
        Check(wrongStride.Problems.Count != 0, "unproved element stride retains aggregate recovery gaps");
        RuntimeCases += PhiCases.Run();
        Console.WriteLine(JsonSerializer.Serialize(new { checks = Checks, runtime_cases = RuntimeCases,
            actual_game_executed = false, native_arm64_executed = false }));
    }
}
