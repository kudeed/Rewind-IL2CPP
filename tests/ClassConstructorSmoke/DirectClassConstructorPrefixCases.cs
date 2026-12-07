using System.Collections;
using System.Collections.Concurrent;
using System.Text.Json;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class DirectClassConstructorGuardCases
{
    // These are real ARM64 caller bytes paired with the corresponding original
    // MIR, followed by the existing complete Normalize -> HIR -> emit/CLR route.
    // They are not reported as additional A64Lifter executions.
    private static void PrefixGuardCases(JsonElement frozen)
    {
        int checksBefore = _checks, positive = 0, negative = 0, freshness = 0, runtime = 0;
        foreach ((int register, bool reload, bool zeroBranch) in new[]
        {
            (8, false, false), (8, true, false), (12, true, true), (21, false, true),
        })
        {
            using var emitted = new ClassInitEmitted();
            foreach (string mode in new[] { "plain", "throwing" })
            {
                var graph = new GuardGraph(frozen, mode, zeroBranch);
                graph.NativePrefix(register, reload, zeroBranch);
                Node call = graph.Call; ulong pc = call.Addr;
                HMethod body = NormalizeAndBuild(graph.Fixture);
                AssertExplicit(graph.Fixture, body, $"prefix-x{register}-{reload}-{zeroBranch}-{mode}");
                Check(ReferenceEquals(call, graph.Fixture.ConstructorCalls.Single()) && call.Addr == pc &&
                    !body.Blocks.SelectMany(block => block.Statements).OfType<HBranch>().Any(),
                    "same original initializer and call PC survive the complete prefix route");
                Check(graph.RawClassRead.Dead && (!reload || graph.RawReload is { Dead: true }),
                    "the real original metadata loads are canonicalized by the production pass");
                emitted.Add(mode, graph.Fixture, body);
                positive++;
            }
            runtime += emitted.Run();
        }

        void Reject(string label, Action<GuardGraph> mutate, string mode = "plain")
        {
            var graph = new GuardGraph(frozen, mode, false);
            graph.NativePrefix(8, reload: true, zeroBranch: false);
            mutate(graph);
            Node[] branchInputs = graph.Branch.In.ToArray();
            Node call = graph.Call; ulong pc = call.Addr;
            new Normalizer(graph.Fixture.Analysis).Run(graph.Fixture.Function);
            Check(!graph.Flag.Dead && graph.Flag.Op == Op.Load && graph.Branch.Op == Op.Branch &&
                graph.Branch.In.SequenceEqual(branchInputs),
                label + ": unproved native prefix/reload keeps the original flag and control dependency");
            Check(!call.Dead && call.Op == Op.Call && call.Addr == pc &&
                graph.Fixture.Function.Blocks.Any(block => block.Nodes.Contains(call)),
                label + ": initialization and its possible exception remain explicit");
            negative++;
        }

        Reject("different source register", g => g.Image.Word(g.Cold.Start, 0xAA0703E0));
        Reject("32-bit copy truncates the class pointer", g => g.Image.Word(g.Cold.Start, 0x2A0803E0));
        Reject("arithmetic is not an authorized register copy", g => g.Image.Word(g.Cold.Start, 0x91000100));
        Reject("different flag base", g => g.Image.Word(g.Flag.Addr, 0xB940E0E9));
        Reject("reload has a different destination", g => g.Image.Word(g.RawReload!.Addr, 0xF94002EA));
        Reject("a SlotValue annotation is not a deleted original-load certificate", g =>
        {
            g.RawReload!.Op = Op.SlotValue; g.RawReload.In = []; g.RawReload.Imm = 0x5000;
        });
        Reject("different metadata slot", g => g.ChangeReloadSlot(0x5010, g.Fixture.Owner.Sig));
        Reject("ordinary memory is not a metadata reread", g => g.ChangeReloadSlot(0x6000, null));
        Reject("two MIR origins at one native PC are ambiguous", g => g.DuplicateReloadOrigin());
        Reject("same-PC metadata evidence from another CFG block", g =>
        {
            // Input SSA remains valid, but this is an intentionally invalid
            // native origin: the reload PC belongs to Cold, not to Head.
            Node read = g.RawReload!;
            g.Cold.Nodes.Remove(read); read.Block = g.Head;
            g.Head.Nodes.Insert(g.Head.Nodes.IndexOf(g.FlagOffset), read);
        });
        Reject("an extra call is not part of the prefix contract", _ => { }, "cold-extra-call");
        Reject("an ordinary store is not a private scalar capture", _ => { }, "cold-store");
        Reject("mutable metadata-read instruction", g => g.Image.Sections.Add(new ImageSection(
            "mutable-reread", g.RawReload!.Addr + 2, 1, SectionFlags.Read | SectionFlags.Write)));

        // Mutate the certificate produced by the actual canonicalization pass,
        // after it was used by the complete guard rule. Restore each original
        // object/value and require the same certificate to become current again.
        var currentGraph = new GuardGraph(frozen, "plain", false);
        currentGraph.NativePrefix(8, reload: true, zeroBranch: false);
        var normalizer = new Normalizer(currentGraph.Fixture.Analysis);
        normalizer.Run(currentGraph.Fixture.Function);
        Node read = currentGraph.RawReload ?? throw new InvalidOperationException("canonical reload is missing");
        Check(currentGraph.Flag.Dead && read.Dead,
            "freshness mutations start after a real successful guard and canonical reload");
        var map = (IDictionary)typeof(Normalizer).GetField("_runtimeClassSlotReads", Program.Private)!.GetValue(normalizer)!;
        object? recordedProof = map[read.Addr];
        Check(recordedProof != null, "the production pass recorded the exact reload native PC");
        object proof = recordedProof ?? throw new InvalidOperationException("canonical reload proof is missing");
        var current = proof.GetType().GetProperty("Current")?.GetValue(proof) as Func<bool>
            ?? throw new InvalidOperationException("canonical reload proof has no Current callback");
        void Stale(string label, Action mutate, Action restore)
        {
            Check(current(), label + ": original production certificate is current");
            mutate();
            try { Check(!current(), label + ": mutation is rejected"); }
            finally { restore(); }
            Check(current(), label + ": exact original evidence restores the certificate");
            freshness++;
        }
        Node[] inputs = read.In;
        Stale("input container", () => read.In = inputs.ToArray(), () => read.In = inputs);
        Node address = read.In[0]; long offset = address.Imm;
        Stale("original slot address", () => address.Imm += 8, () => address.Imm = offset);
        ulong readPc = read.Addr;
        Stale("original read PC", () => read.Addr += 4, () => read.Addr = readPc);
        Stale("canonicalization ownership", () => read.Dead = false, () => read.Dead = true);
        uint word = currentGraph.Image.U32(readPc);
        Stale("native read bytes", () => currentGraph.Image.Word(readPc, 0xF94002EA),
            () => currentGraph.Image.Word(readPc, word));
        var overlap = new ImageSection("changed-reread", readPc, 4, SectionFlags.Read | SectionFlags.Write);
        Stale("native section ownership", () => currentGraph.Image.Sections.Add(overlap),
            () => currentGraph.Image.Sections.Remove(overlap));
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
            .GetField("_usageCache", Program.Private)!.GetValue(currentGraph.Fixture.Model)!;
        MetadataUsage? usage = usages[0x5000];
        Stale("same TypeInfo identity", () => usages[0x5000] = new MetadataUsage(UsageKind.TypeInfo, 0)
            { Type = currentGraph.Fixture.Owner.Sig }, () => usages[0x5000] = usage);
        Console.WriteLine($"CLASS_CONSTRUCTOR_PREFIX_PASS positive={positive} refused={negative} " +
            $"current={freshness} clr={runtime} checks={_checks - checksBefore}");
    }

    private sealed partial class GuardGraph
    {
        internal Node RawClassRead => _klass;
        internal Node? RawReload { get; private set; }

        internal void NativePrefix(int register, bool reload, bool zeroBranch)
        {
            Check(register is > 0 and < 31 && register != 9 && register != 23,
                "fixture class, flag and metadata-address registers are distinct");
            Function fn = Fixture.Function;
            Node slot = fn.NewNode(Op.Const, VT.I64, Head); slot.Imm = 0x5000; slot.Addr = Start + 4;
            Head.Nodes.Insert(Head.Nodes.IndexOf(_klass), slot);
            _klass.Op = Op.Load; _klass.Imm = 0; _klass.In = [slot];
            _klass.Addr = Start + 8;
            ulong callAt = Cold.Start + 4;
            Node[] extras = Cold.Nodes.Where(n => !ReferenceEquals(n, Call) && n.Op is Op.Call or Op.Store).ToArray();
            ulong after = callAt + 4 + (reload ? 4UL : 0);
            Cold.End = after + (ulong)extras.Length * 4 + 4;
            if (!zeroBranch) { Join.Start = Cold.End; Join.End = Join.Start + 8; }
            foreach (Node node in Cold.Nodes) node.Addr = callAt;
            Call.Addr = callAt;
            for (int i = 0; i < extras.Length; i++) extras[i].Addr = after + (ulong)i * 4;
            Cold.Nodes[^1].Addr = Cold.End - 4;
            foreach (Node node in Join.Nodes) node.Addr = Join.Start;
            Join.Nodes[^1].Addr = Join.Start + 4;
            if (reload)
            {
                RawReload = fn.NewNode(Op.Load, VT.I64, Cold, [slot]); RawReload.Addr = callAt + 4;
                Cold.Nodes.Insert(Cold.Nodes.IndexOf(Call) + 1, RawReload);
                // Canonicalization must prove these two original loads equal;
                // choosing the cold arm cannot manufacture a new incoming value.
                Node phi = fn.NewNode(Op.Phi, VT.I64, Join, [_klass, RawReload]);
                phi.Addr = Join.Start; Join.Phis.Add(phi);
            }
            fn.End = Math.Max(Cold.End, Join.End);
            uint[] words = Enumerable.Repeat(0xD503201FU, checked((int)(fn.End - Start) / 4)).ToArray();
            void Word(ulong pc, uint value) => words[checked((int)(pc - Start) / 4)] = value;
            Word(Start, Program.Branch(Start, Fixture.Before.Address, link: true));
            Word(Start + 4, Adrp(Start + 4, 0x5000, 23));
            Word(Start + 8, 0xF94002E0U | (uint)register); // LDR Xklass,[X23].
            Word(Flag.Addr, 0xB940E009U | ((uint)register << 5)); // LDR W9,[Xklass,#224].
            Word(Branch.Addr, CompareBranch(Branch.Addr, zeroBranch ? Cold.Start : Join.Start, zeroBranch) + 1);
            Word(Cold.Start, 0xAA0003E0U | ((uint)register << 16));
            Word(Call.Addr, Program.Branch(Call.Addr, Program.Tail, link: true));
            if (reload) Word(RawReload!.Addr, 0xF94002E0U | (uint)register);
            foreach (Node extra in extras) Word(extra.Addr, extra.Op == Op.Call
                ? Program.Branch(extra.Addr, Fixture.Before.Address, link: true) : 0xB90003FFU);
            Word(Cold.End - 4, Program.Branch(Cold.End - 4, Join.Start));
            Word(Join.Start, Program.Branch(Join.Start, Fixture.After.Address, link: true));
            Word(Join.Start + 4, 0xD65F03C0);
            Check(Image.FunctionTable.RemoveAll(range => range.Start == Start) == 1 &&
                Image.Sections.RemoveAll(section => section.Va == Start) == 1,
                "replace only this fixture caller's original extent and readonly section");
            Image.Add(Start, words);
        }

        internal void ChangeReloadSlot(ulong slot, TypeSig? type)
        {
            var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", Program.Private)!.GetValue(Fixture.Model)!;
            usages[slot] = type == null ? null : new MetadataUsage(UsageKind.TypeInfo, 0) { Type = type };
            Node address = Fixture.Function.NewNode(Op.Const, VT.I64, Head);
            address.Imm = unchecked((long)slot); address.Addr = Start + 4;
            Head.Nodes.Insert(Head.Nodes.IndexOf(_klass), address);
            RawReload!.In = [address];
            // Keep the real memory operand consistent with this new metadata
            // address. X23 still contains 0x5000 in the unchanged entry prefix.
            Image.Word(RawReload.Addr, 0xF94002E8U | ((uint)((slot - 0x5000) / 8) << 10));
        }

        internal void DuplicateReloadOrigin()
        {
            Node clone = Fixture.Function.NewNode(Op.Load, VT.I64, Cold, RawReload!.In.ToArray());
            clone.Addr = RawReload.Addr;
            Cold.Nodes.Insert(Cold.Nodes.IndexOf(RawReload) + 1, clone);
        }
    }
}
