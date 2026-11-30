using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;

// Include this file in the affected native runner and invoke Observe from its
// existing RecoveryInspection201.Observer. It inspects the same recovery and
// builds only detached clones for rejection tests: zero additional Lift/Recover.
public static class ProvenGenericCallChecks
{
    private static readonly ConcurrentDictionary<int, string> Passed = new();
    [ThreadStatic] private static bool _inside;
    private static readonly BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private static readonly MethodInfo Bounds = typeof(HirBuilder).GetMethod("ProvenRuntimeFrameUses", Hidden)!;
    private static readonly MethodInfo TrimInterface = typeof(HirBuilder).GetMethod("TrimProvenInterfaceInputs", Hidden)!;
    private static readonly MethodInfo CopyFunction = typeof(LeaveTargets).GetMethod("Copy", BindingFlags.Static | BindingFlags.NonPublic)!;

    private static void Check(bool condition, string reason)
    {
        if (!condition) throw new InvalidDataException("Original generic call contract: " + reason);
    }

    private static Dictionary<(Node User, int Input), int> FrameBounds(HirBuilder builder) =>
        (Dictionary<(Node, int), int>)Bounds.Invoke(builder, null)!;

    private static (LiftedMethod Lifted, HirBuilder Builder, Dictionary<Node, Node> Nodes) Clone(ProgramAnalysis program, LiftedMethod original, HirBuilder known)
    {
        Check(original.Function.TryRegions.Count == 0, "fixture clone requires the original no-handler body");
        var fn = (Function)CopyFunction.Invoke(null, [original.Function])!;
        fn.Regs = original.Function.Regs;
        fn.Problems = [.. original.Function.Problems];
        // Native IDs are data and need not be unique for synthesized nodes.
        // The existing graph copier preserves list order and node identity.
        var nodes = new Dictionary<Node, Node>(ReferenceEqualityComparer.Instance);
        foreach (var (before, after) in original.Function.Blocks.Zip(fn.Blocks))
        {
            foreach (var (a, b) in before.Phis.Zip(after.Phis)) nodes[a] = b;
            foreach (var (a, b) in before.Nodes.Zip(after.Nodes)) nodes[a] = b;
        }
        foreach (var pair in original.Function.Params) nodes[pair.Value] = fn.Params[pair.Key];
        Check(original.Normalization.Casts.Count == 0, "original fixture scopes must have no external cast graph");
        var lifted = new LiftedMethod
        {
            Method = original.Method, ClassArguments = original.ClassArguments, MethodArguments = original.MethodArguments,
            Abi = original.Abi, Function = fn, Normalization = original.Normalization,
            Frame = original.Frame.Select(f => new FrameObject { Offset = f.Offset, Size = f.Size }).ToList(),
        };
        var builder = new HirBuilder(program, lifted,
            known.PhiTypes.ToDictionary(p => nodes[p.Key], p => p.Value), known.RefinedFrameTypes,
            known.DispatchPhis.ToDictionary(p => nodes[p.Key], p => p.Value));
        _ = builder.Build(deferFrameValidation: true);
        return (lifted, builder, nodes);
    }

    private static Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    private static Node Append(Function fn, Block block, Op op, VT type, params Node[] inputs)
    {
        Node node = fn.NewNode(op, type, block, inputs);
        int at = block.Terminator is { } terminator ? block.Nodes.IndexOf(terminator) : block.Nodes.Count;
        block.Nodes.Insert(at, node);
        return node;
    }

    public static void Observe(ProgramAnalysis program, LiftedMethod lifted, HirBuilder original, HMethod body)
    {
        int index = lifted.Method.Index;
        if (_inside || index is not (28311 or 28411 or 28413) || Passed.ContainsKey(index)) return;
        _inside = true;
        try
        {
            string untouched = lifted.Function.Dump();
            if (index == 28311)
            {
                // Native 28311 is ICollection<T>.get_Count through its actual
                // interface slot. Existing strict metadata/init proofs remain.
                var call = lifted.Function.Blocks.SelectMany(b => b.Nodes).SingleOrDefault(n =>
                    !n.Dead && n.Aux is CallInfo { Indirect: true } &&
                    original.ChosenCalls.TryGetValue(n, out var chosen) && chosen.Method.Name == "get_Count");
                if (call == null) return;
                foreach (string mode in new[] { "actual-extra-capture", "different-receiver", "missing-methodinfo" })
                {
                    var (candidate, checkedBuilder, mapped) = Clone(program, lifted, original);
                    Node current = mapped[call];
                    var info = (CallInfo)current.Aux!;
                    var retained = current.In.ToArray();
                    var oldSlots = info.Slots.ToArray();
                    Check(!info.Slots.Contains(new ArgSlot(ArgSlotKind.IntReg, 7)), "original get_Count must not take x7");
                    current.In = [.. current.In, C(0x1234)];
                    info.Slots.Add(new ArgSlot(ArgSlotKind.IntReg, 7));
                    if (mode == "different-receiver") current.In[info.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, 0))] = C(0);
                    if (mode == "missing-methodinfo")
                    {
                        int at = info.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, 1));
                        Check(at >= 0, "original Count MethodInfo x1 must be retained");
                        current.In = current.In.Where((_, i) => i != at).ToArray();
                        info.Slots.RemoveAt(at);
                    }
                    Node[] before = current.In.ToArray();
                    ArgSlot[] beforeSlots = info.Slots.ToArray();
                    int removed = (int)TrimInterface.Invoke(checkedBuilder, null)!;
                    if (mode == "actual-extra-capture")
                        Check(removed == 1 && current.In.SequenceEqual(retained) && info.Slots.SequenceEqual(oldSlots),
                            "exact interface ABI must remove only the extra capture and preserve all original input identities");
                    else Check(removed == 0 && current.In.SequenceEqual(before) && info.Slots.SequenceEqual(beforeSlots),
                        "unproven interface inputs must remain unchanged: " + mode);
                }
                Passed[index] = "same-original-interface=1 negatives=2";
            }
            else
            {
                if (FrameBounds(original).Count == 0) return;
                foreach (string mode in new[] { "actual", "unknown-pointer-call", "untyped-temporary-load", "argument-table-read", "source-address-escape", "changed-invoker-receiver", "changed-copy-size" })
                {
                    var (candidate, builder, _) = Clone(program, lifted, original);
                    Function fn = candidate.Function;
                    var proof = FrameBounds(builder);
                    Check(proof.Count == 2, "detached original graph must prove exactly its dynamic-base and reference-spill extents");
                    Node allocation = proof.Keys.Single(k => k.User.Op == Op.Sub).User;
                    Node source = proof.Keys.Single(k => k.User.Op == Op.Select).User;
                    Node invocation = fn.Blocks.SelectMany(b => b.Nodes).Single(n => !n.Dead && n.Aux is CallInfo { Indirect: true });
                    var info = (CallInfo)invocation.Aux!;
                    Check(info.Slots.Count == 6 && info.Slots.Count(s => s.Kind == ArgSlotKind.Target) == 1 &&
                        Enumerable.Range(0, 5).All(i => info.Slots.Contains(new ArgSlot(ArgSlotKind.IntReg, i))),
                        "actual invoker retains target plus all five original native parameters");
                    Node table = invocation.In[info.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, 3))];
                    if (mode == "unknown-pointer-call")
                    {
                        Node escaping = Append(fn, allocation.Block!, Op.Call, VT.None, allocation);
                        escaping.Aux = new CallInfo { Target = 0xffffd000, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
                    }
                    if (mode == "untyped-temporary-load") _ = Append(fn, allocation.Block!, Op.Load, VT.I64, allocation);
                    if (mode == "argument-table-read") _ = Append(fn, invocation.Block!, Op.Load, VT.I64, table);
                    if (mode == "source-address-escape") _ = Append(fn, source.Block!, Op.Store, VT.None, C(0xffffd000), source);
                    if (mode == "changed-invoker-receiver") invocation.In[info.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, 2))] = C(0);
                    if (mode == "changed-copy-size")
                    {
                        Node copy = fn.Blocks.SelectMany(b => b.Nodes).Single(n => !n.Dead && n.Op == Op.Call && n.In.Contains(allocation));
                        var copyInfo = (CallInfo)copy.Aux!;
                        copy.In[copyInfo.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, 2))] = C(8);
                    }
                    Check(FrameBounds(builder).Count == (mode == "actual" ? 2 : 0),
                        "runtime stack proof must reject altered original pointer contracts: " + mode);
                }
                Passed[index] = "same-original-runtime-stack=1 negatives=6";
            }
            Check(lifted.Function.Dump() == untouched, "fixture changed the actual recovery graph");
        }
        finally { _inside = false; }
    }

    public static string AssertComplete()
    {
        Check(new[] { 28311, 28411, 28413 }.All(Passed.ContainsKey), "same-batch observer did not exercise all three original proofs");
        return "PROVEN_GENERIC_CALL_INPUTS_PASS " + string.Join("; ", Passed.OrderBy(p => p.Key).Select(p => p.Key + ": " + p.Value)) +
            "; additionalLift=0 additionalRecover=0 originalGraphWrites=0";
    }
}
