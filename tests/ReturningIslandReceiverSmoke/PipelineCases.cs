using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;

internal static class PipelineCases
{
    private const ulong Island = 0x2800;
    private const uint Load = 0xF9425EB5u, VectorLoad = 0x3DC002A0u, ReadsX0 = 0xF9400015u;
    private const uint Kill = 0xD2800000u, Ret = 0xD65F03C0u;

    internal static void Run()
    {
        Guarded(Load, false);
        Guarded(ReadsX0, false);
        Guarded(Load, true);
        SameType(Load, false);
        SameType(VectorLoad, false);
        SameType(ReadsX0, false);
        SameType(Load, true);
    }

    private static void SetNative(ReceiverFixture fixture, uint load, bool wrongReturn)
    {
        Put(fixture.Image, ReceiverFixture.Target, 0xA9BF7BFDu);
        Put(fixture.Image, ReceiverFixture.Target + 4, ProofCases.B(ReceiverFixture.Target + 4, Island));
        Put(fixture.Image, Island, load);
        Put(fixture.Image, Island + 4, ProofCases.B(Island + 4,
            ReceiverFixture.Target + (wrongReturn ? 12UL : 8UL)));
        Put(fixture.Image, ReceiverFixture.Target + 8, Kill);
        Put(fixture.Image, ReceiverFixture.Target + 12, 0xA8C17BFDu);
        Put(fixture.Image, ReceiverFixture.Target + 16, Ret);
    }

    private static void Put(NativeImage image, ulong at, uint word)
    {
        byte[] memory = (byte[])typeof(NativeImage).GetField("Memory", ReceiverFixture.Private)!.GetValue(image)!;
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(checked((int)(at - image.MemoryStart)), 4), word);
    }

    private static void Guarded(uint load, bool wrongReturn)
    {
        bool accepted = load != ReadsX0 && !wrongReturn;
        var fixture = new ReceiverFixture(accepted ? Shape.Captured : Shape.CalleeReadsThis);
        SetNative(fixture, load, wrongReturn);
        Program.Check(!Arm64ReceiverProof.IsUnused(fixture.Image, ReceiverFixture.Target, ReceiverFixture.Target + 20),
            "legacy image-only proof still refuses an external transfer");
        Program.Check(Arm64ReceiverProof.IsUnused(fixture.Analysis.Context, ReceiverFixture.Target, ReceiverFixture.Target + 20) == accepted,
            "guarded island exact native x0 proof");
        for (int pass = 0; pass < 2; pass++)
        {
            fixture.Normalize();
            Program.Check(ReferenceEquals(fixture.Call.In[0], accepted ? fixture.Snapshot : fixture.Stale),
                "new island proof restores only the original guarded snapshot");
            if (!accepted)
                Program.Check(fixture.Branch.Op == Op.Branch && fixture.Guard.Succs.Contains(fixture.Failure),
                    "rejected island keeps the original null failure");
        }
        HMethod body = fixture.Build();
        var expressions = Program.Expressions(body);
        var calls = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, fixture.Callee)).ToArray();
        Program.Check(calls.Length == 1 && calls[0].ReceiverIndependentTarget == null,
            "guarded call keeps callvirt null semantics and one original target");
        Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Before)) == 1 &&
                      expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.After)) == 1,
            "guarded pipeline preserves both surrounding effects");
        Program.Check(body.Problems.Any(p => p.StartsWith("unproven instance receiver at ", StringComparison.Ordinal)) != accepted,
            $"only the proved island removes the incompatible receiver diagnostic load=0x{load:X8} wrongReturn={wrongReturn} accepted={accepted}; problems={string.Join(" | ", body.Problems)}; this={calls[0].This}");
        if (accepted)
        {
            Program.Check(body.Problems.Count == 0 && calls[0].This is HLocal local &&
                          ReferenceEquals(local.Type?.Definition, fixture.Owner),
                "guarded recovery uses the typed captured owner local");
        }
        else
            Program.Check(calls[0].This is HOpaque { Text: "unproven_receiver" },
                "rejected island never becomes a guessed receiver");
        using var emitted = new EmittedReceiver(fixture, body);
        Program.RuntimeCases += emitted.Run();
    }

    private static void SameType(uint load, bool wrongReturn)
    {
        bool accepted = load != ReadsX0 && !wrongReturn;
        var fixture = new ReceiverFixture(Shape.NoGuard);
        fixture.Callee.DeclaringType = fixture.StateMachine;
        fixture.StateMachine.Methods = [fixture.Caller, fixture.Before, fixture.After, fixture.Callee];
        fixture.Owner.Methods = [];
        fixture.Before.ReturnType = fixture.Owner.Sig;
        SetNative(fixture, load, wrongReturn);
        HMethod body = fixture.Build();
        var expressions = Program.Expressions(body);
        var calls = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, fixture.Callee)).ToArray();
        Program.Check(calls.Length == 1, "same-type island preserves one target");
        Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Before)) == 1 &&
                      expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.After)) == 1,
            "same-type island keeps stale producer and following effects");
        Program.Check(ReferenceEquals(fixture.Call.In[0], fixture.Stale), "same-type proof does not rewrite original SSA inputs");
        Program.Check(body.Problems.Any(p => p.StartsWith("unproven instance receiver at ", StringComparison.Ordinal)) != accepted,
            "same-type diagnostics require the strict island contract");
        if (!accepted)
        {
            Program.Check(calls[0].This is HOpaque { Text: "unproven_receiver" } && calls[0].ReceiverIndependentTarget == null,
                "read-x0 and wrong-resume fragments stay unresolved");
            return;
        }
        Program.Check(body.Problems.Count == 0 && calls[0].This is HArg { Index: -1 } &&
                      ReferenceEquals(calls[0].ReceiverIndependentTarget, fixture.Callee),
            "proved same-type receiver uses caller this with exact native independence permission");
        Program.Check(!expressions.OfType<HOpaque>().Any(), "accepted same-type island has no opaque substitute");
        using var emitted = new EmittedTransitiveReceiver(fixture, body);
        emitted.Run();
        Program.RuntimeCases += 8;
    }
}
