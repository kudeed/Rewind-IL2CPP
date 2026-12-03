using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Case = UnaryRuntimeMethodInfoCases.Case;

internal static class CleanupOnlyRuntimeMethodInfoCases
{
    // Exact original class-init LSDA at 0xD0DCDC: four rows, two cleanup pads,
    // shortest multi-byte offsets, and the complete 1060-byte implementation.
    private static byte[] OriginalLsda() => Convert.FromHexString(
        "ffff011700b8050000b80510f40700f005108808008006a4020000");
    private static Case New(bool pair = true, bool alias = true) =>
        new(pair, alias, cpp: true, apiLsda: OriginalLsda(), implementationSize: 1060);

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (pair, alias) in new[] { (false,false), (false,true), (true,false), (true,true) })
        {
            var c = New(pair, alias); var f = c.F;
            Program.Check(c.Native.Image.FunctionTable.Count(r => r.Start == UnaryRuntimeElfFixture.Implementation &&
                r.End == UnaryRuntimeElfFixture.Implementation + 1060) == 1 &&
                Parsed(c) && !OldProfile(c),
                "real ELF binds the full original-size cleanup API; the prior typed-table parser remains unchanged");
            var (builder, before) = c.Build();
            Program.Check(before.Problems.Count != 0 && builder.TypedInterfaceSearchCollapses.Count == 0 &&
                Program.Expressions(before).OfType<HOpaque>().Any(o => o.Text == "unknown_call_return_x1"),
                "unmodified method still exposes the actual metadata capture before proof application");
            Program.Check(!Arm64ReceiverProof.IsKilledArgumentThroughCalls(f.Analysis.Context,
                UnaryRuntimeElfFixture.Consumer, UnaryRuntimeElfFixture.Consumer + 64, f.Analysis.RangeOf, 1,
                at => at == UnaryRuntimeElfFixture.Throw),
                "ordinary private-callee and root-kill policies do not inherit the cleanup API exception");
            Node[] inputs = c.Consumer.In.ToArray(); Node[]? observed = c.Observer?.In.ToArray();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && UnusedMethodInfoInput.Trim(f.Function, proofs) == 1,
                "complete cleanup API evidence permits exactly the proved metadata edge removal");
            Program.Check(c.Consumer.In.SequenceEqual(inputs[..^1]) && !c.Consumer.Dead && !f.Dispatch.Dead &&
                !f.Argument.In[0].Dead && (observed == null || c.Observer!.In.SequenceEqual(observed) &&
                    c.Low is { Dead: false } && c.High is { Dead: false }),
                "producer effects, receiver, real arguments and both genuine return lanes remain unchanged");
            Program.Check(UnusedMethodInfoInput.Trim(f.Function, proofs) == 0, "cleanup witness is consumed once");
            DeadCode.Run(f.Function); var (typed, _) = c.Build();
            Program.Check(f.Second.Dead && typed.TypedInterfaceSearchCollapses.Count == 1 &&
                TypedInterfaceSearchCollapse.Fold(f.Function, typed.TypedInterfaceSearchCollapses,
                    f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 1,
                "normal dead-code and full interface proof remove the now-unused lookup only");
            DeadCode.Run(f.Function); var (_, after) = c.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "complete method rebuild has no suppressed diagnostics");
            HCall[] calls = Program.Expressions(after).OfType<HCall>().ToArray();
            Program.Check(calls.Count(call => ReferenceEquals(call.Method, f.Stage)) == 1 &&
                calls.Count(call => ReferenceEquals(call.Method, f.Invoke)) == 1 &&
                calls.Count(call => ReferenceEquals(call.Method, c.ConsumerMethod)) == 1 &&
                (!pair || calls.Count(call => ReferenceEquals(call.Method, c.ObserverMethod)) == 1),
                "all original effectful managed calls survive once at their original evaluation positions");
            runtime += UnaryRuntimeMethodInfoRuntime.Verify(c, after); positive++;
        }
        foreach (var (name, raw) in InvalidTables())
        {
            var c = New(); var (builder, _) = c.Build();
            Program.Check(builder.PlanUnusedMethodInfoInputs().Count == 1, name + ": valid evidence primes original caches");
            Write(c, raw); string before = c.F.IrSnapshot();
            Program.Check(!Parsed(c) && !OldProfile(c), name + ": neither strict LSDA profile admits the invalid table");
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, builder.PlanUnusedMethodInfoInputs()) == 0 &&
                c.F.IrSnapshot() == before, name + ": fresh capture refuses despite prewarmed ELF and recovery caches");
            negative++;

            c = New(); (builder, _) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": complete cleanup witness was captured");
            Write(c, raw); before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && c.F.IrSnapshot() == before,
                name + ": stale raw LSDA cannot alter inputs or live return lanes"); negative++;
        }
        foreach (var (name, offset, value) in new (string, ulong, byte)[]
        {
            ("shorter valid first interval", 5, 0xB4), ("different valid cleanup pad", 12, 0xF0),
            ("new valid cleanup on first row", 7, 4), ("shorter valid final interval", 23, 0xA0),
        })
        {
            var c = New(); var (builder, _) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": original complete table captured");
            c.Native.Byte(UnaryRuntimeElfFixture.Lsda + offset, value); string before = c.F.IrSnapshot();
            Program.Check(Parsed(c), name + ": changed table is structurally valid, so this tests freshness independently");
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && c.F.IrSnapshot() == before,
                name + ": full raw table snapshot rejects changed but otherwise valid semantics"); negative++;
        }
        Console.WriteLine($"CLEANUP_ONLY_RUNTIME_METHODINFO_SMOKE positive={positive} negative={negative} whole_runtime={runtime} checks={Program.Checks - first}");
    }

    private static bool Parsed(Case c) => Invoke("CleanupOnlyApiLsdaBytes", c.Native.Image,
        UnaryRuntimeElfFixture.Lsda, c.F.Analysis.RangeOf(UnaryRuntimeElfFixture.Implementation) ??
            throw new InvalidOperationException("missing real ELF implementation range"), null);
    private static bool OldProfile(Case c) => Invoke("ApiLsdaBytes", c.Native.Image, UnaryRuntimeElfFixture.Lsda, null);
    private static bool Invoke(string method, params object?[] arguments) =>
        (bool)typeof(UnusedMethodInfoInput).GetMethod(method, BindingFlags.NonPublic | BindingFlags.Static)!.Invoke(null, arguments)!;
    private static void Write(Case c, byte[] bytes)
    {
        if (bytes.Length > OriginalLsda().Length) throw new InvalidOperationException("fixture mutation exceeds its original section");
        for (int i = 0; i < OriginalLsda().Length; i++) c.Native.Byte(UnaryRuntimeElfFixture.Lsda + (ulong)i, 0);
        for (int i = 0; i < bytes.Length; i++) c.Native.Byte(UnaryRuntimeElfFixture.Lsda + (ulong)i, bytes[i]);
    }
    private static byte[] U(uint value)
    {
        List<byte> bytes = [];
        do { byte part = (byte)(value & 127); value >>= 7; bytes.Add(value == 0 ? part : (byte)(part | 128)); } while (value != 0);
        return [.. bytes];
    }
    private static byte[] Row(uint start, uint span, uint landing, uint action) => [.. U(start), .. U(span), .. U(landing), .. U(action)];
    private static byte[] Table(params byte[][] rows)
    {
        byte[] contents = rows.SelectMany(row => row).ToArray();
        return [0xFF,0xFF,1,checked((byte)contents.Length),.. contents];
    }
    private static IEnumerable<(string Name, byte[] Raw)> InvalidTables()
    {
        yield return ("explicit LPStart is outside the profile", [0,0xFF,1,4,0,4,0,0]);
        yield return ("type table is not omitted", [0xFF,0,1,4,0,4,0,0]);
        yield return ("call-site fields are not ULEB", [0xFF,0xFF,3,4,0,4,0,0]);
        yield return ("empty call-site table", [0xFF,0xFF,1,0]);
        yield return ("nonminimal table length", [0xFF,0xFF,1,0x84,0,0,4,8,0]);
        yield return ("unterminated table length", [0xFF,0xFF,1,0x80,0x80,0x80,0x80,0x80]);
        yield return ("overflowing table length", [0xFF,0xFF,1,0xFF,0xFF,0xFF,0xFF,0x10]);
        yield return ("table exceeds the bounded profile", [0xFF,0xFF,1,0x80,0x80,4]);
        yield return ("table exceeds its read-only section", [0xFF,0xFF,1,24]);
        yield return ("truncated table entry", [0xFF,0xFF,1,1,0]);
        yield return ("nonzero action cannot use an omitted type table", Table(Row(0,4,8,1)));
        yield return ("empty protected interval", Table(Row(0,0,8,0)));
        yield return ("start outside full implementation", Table(Row(1060,4,0,0)));
        yield return ("interval crosses implementation end", Table(Row(1056,8,0,0)));
        yield return ("landing equals implementation end", Table(Row(0,4,1060,0)));
        yield return ("landing outside implementation", Table(Row(0,4,1064,0)));
        yield return ("unaligned interval start", Table(Row(1,4,8,0)));
        yield return ("unaligned interval extent", Table(Row(0,3,8,0)));
        yield return ("unaligned cleanup landing", Table(Row(0,4,9,0)));
        yield return ("unsorted intervals", Table(Row(4,4,0,0),Row(0,4,0,0)));
        yield return ("overlapping intervals", Table(Row(0,8,0,0),Row(4,4,0,0)));
        byte[] values = [0,4,8,0];
        for (int field = 0; field < values.Length; field++)
        {
            byte[][] parts = values.Select(value => new[] { value }).ToArray();
            parts[field] = [(byte)(values[field] | 128),0];
            yield return ($"field {field} nonminimal encoding", Table(parts.SelectMany(part => part).ToArray()));
            parts[field] = [0x80,0x80,0x80,0x80,0x10];
            yield return ($"field {field} UInt32 overflow", Table(parts.SelectMany(part => part).ToArray()));
            yield return ($"field {field} truncated continuation", Table(values.Take(field).Append((byte)0x80).ToArray()));
        }
    }
}
