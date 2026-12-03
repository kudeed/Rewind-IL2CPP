using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// A bounded second route for numeric copies with too few metadata anchors for NearCopyFinder. References
/// only nominate a pair. Admission requires independent physical-entry/return/preserved-state checks and
/// complete typed graph equality, modulo private, non-escaping, initialized frame objects.
/// </summary>
internal static partial class StrictNativeAliases
{
    internal const int MaxPairs = 16, MaxBlocks = 64, MaxNodes = 4096, MaxInstructions = 1024;

    internal sealed record Candidate(ulong Address, string Key, int Instructions);
    private sealed record NativeIdentity(ulong Start, ulong End, string Sha256);
    private sealed record Prepared(Function Function, List<FrameObject> Frame, List<AliasInitialization> Initialization, NativeIdentity Native);
    private enum ProofOutcome { Unknown, Match, DefinitiveMismatch }
    private sealed class ProofRun
    {
        public int Lifts;
        public NativeIdentity? Original, Candidate;
        public object? Details;
        public ProofOutcome Outcome;
        public readonly List<object> Observations = [];
        public void Observe(object observation) { if (Observations.Count < 24) Observations.Add(observation); }
    }
    private sealed record Contract(HashSet<int> Inputs, int[] Returns);

    internal static bool TryProve(ProgramAnalysis program, MethodDef method, ulong candidate, out string why) =>
        TryProveCore(program, method, candidate, new ProofRun(), out why);

    private static bool TryProveCore(ProgramAnalysis program, MethodDef method, ulong candidate, ProofRun run, out string why)
    {
        why = "unproved numeric signature";
        Contract? contract = ContractOf(program, method);
        if (contract == null || !program.Model.MethodsByAddress.TryGetValue(method.Address, out List<MethodDef>? defs) ||
            defs.Count != 1 || !ReferenceEquals(defs[0], method) || program.Context.IsManaged(candidate))
            return false;
        try
        {
            Prepared? own = Prepare(program, method.Address, contract, run, original: true, out why);
            if (own == null) return false;
            Prepared? copy = Prepare(program, candidate, contract, run, original: false, out why);
            if (copy == null) return false;
            if (!own.Initialization.SequenceEqual(copy.Initialization))
            {
                why = "initialization identity/order differs";
                run.Outcome = ProofOutcome.DefinitiveMismatch;
                return false;
            }
            run.Outcome = GraphOutcome(own.Function, copy.Function, own.Frame, copy.Frame, out why);
            bool equal = run.Outcome == ProofOutcome.Match;
            run.Details = new
            {
                abi_inputs = contract.Inputs.Order().ToArray(), return_lanes = contract.Returns,
                original = DescribeProofBody(own), candidate = DescribeProofBody(copy),
                comparison_complete = run.Outcome != ProofOutcome.Unknown, complete_graph_equal = equal,
            };
            return equal;
        }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
        {
            run.Outcome = ProofOutcome.Unknown;
            why = "proof rejected: " + e.GetType().Name;
            return false;
        }
    }

    private static Contract? ContractOf(ProgramAnalysis program, MethodDef method)
    {
        if (!method.IsStatic || method.GenericParameters.Length != 0 || method.DeclaringType.GenericParameters.Length != 0 ||
            method.Parameters.Length is < 1 or > 4 || !NumericType(program, method.ReturnType, 0) ||
            method.Parameters.Any(p => !NumericType(program, p.Type, 0))) return null;
        MethodAbi abi = program.Abi.For(method, [], []);
        if (!abi.Known || abi.ReturnBuffer != null) return null;
        var inputs = new HashSet<int>();
        foreach (AbiParam p in abi.Params)
        {
            if (p.Role == ParamRole.MethodInfo) continue; // It must remain unused in the actual body.
            if (p.Role != ParamRole.Argument || p.Position < 0 || p.Position >= 24 || p.Count is < 1 or > 4 ||
                p.Pass == PassKind.Indirect) return null;
            if (p.Pass is PassKind.Float or PassKind.FloatAggregate)
            {
                int first = program.Abi.Regs.FloatRegisterOf(p.Position);
                int count = p.Pass == PassKind.Float ? 1 : p.Count;
                if (first < 0 || first + count > 8) return null;
                for (int v = first; v < first + count; v++)
                {
                    if (!inputs.Add(A64Lifter.VarV + v * 4)) return null;
                    if (p.IsDouble && !inputs.Add(A64Lifter.VarV + v * 4 + 1)) return null;
                }
            }
            else if (p.Pass is PassKind.Integer or PassKind.IntegerPair)
            {
                int first = program.Abi.Regs.IntRegisterOf(p.Position);
                int count = p.Pass == PassKind.Integer ? 1 : p.Count;
                if (first < 0 || first + count > 8) return null;
                for (int v = first; v < first + count; v++) if (!inputs.Add(v)) return null;
            }
            else return null;
        }
        int[] returns;
        switch (abi.Return)
        {
            case ReturnKind.Integer or ReturnKind.StructInRegister: returns = [0]; break;
            case ReturnKind.StructInRegisterPair: returns = [0, 3]; break;
            case ReturnKind.Float: returns = [1]; break;
            case ReturnKind.Double: returns = [1, 2]; break;
            case ReturnKind.FloatAggregate:
                if (abi.ReturnCount is < 1 or > 4) return null;
                int[] low = [1, 4, 6, 8], high = [2, 5, 7, 9];
                returns = Enumerable.Range(0, abi.ReturnCount)
                    .SelectMany(v => abi.ReturnIsDouble ? new[] { low[v], high[v] } : new[] { low[v] }).ToArray();
                break;
            default: return null;
        }
        return new Contract(inputs, returns);
    }

    private static bool NumericType(ProgramAnalysis program, TypeSig type, int depth)
    {
        if (depth > 4 || type.ContainsGenericParameter) return false;
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type is not TypeDefSig { Definition: { IsValueType: true } def } || def.GenericParameters.Length != 0)
            return false;
        if (def.IsEnum) return def.EnumUnderlyingType != null && NumericType(program, def.EnumUnderlyingType, depth + 1);
        var layout = program.Layouts.Of(type);
        if (!layout.Known || layout.Size is < 1 or > 16 || layout.Fields.Length == 0) return false;
        int covered = 0;
        foreach (var field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Offset != covered || field.Size <= 0 || !NumericType(program, field.Type, depth + 1)) return false;
            covered += field.Size;
        }
        return covered == layout.Size;
    }

    private static Prepared? Prepare(ProgramAnalysis program, ulong address, Contract contract, ProofRun run,
        bool original, out string why)
    {
        why = "native boundary/ABI preflight";
        string body = original ? "original" : "candidate";
        if (!NativePreflight(program, address, out Dictionary<ulong, long>? stackAt, out NativePreflightTrace preflight))
        {
            why = "native preflight: " + preflight.reason;
            run.Observe(new { body, stage = "native preflight", address = $"0x{address:X}", passed = false, preflight });
            return null;
        }
        run.Observe(new { body, stage = "native preflight", address = $"0x{address:X}", passed = true, preflight });
        ModelCodeContext context = program.Context.Fork();
        context.ShapeProvider = program.ShapeOf;
        // Nothing is inlined into an alias proof. The complete original call is an observable effect.
        var lifter = new A64Lifter(context, captureAbiState: true);
        run.Lifts++;
        Function fn = lifter.Lift(address);
        var native = new NativeIdentity(address, fn.End,
            Convert.ToHexStringLower(System.Security.Cryptography.SHA256.HashData(program.Model.Image.Span(address, (int)(fn.End - address)))));
        if (original) run.Original = native; else run.Candidate = native;
        run.Observe(new { body, stage = "raw lift", address = $"0x{address:X}", end = $"0x{fn.End:X}",
            blocks = fn.Blocks.Count, nodes = fn.Blocks.Sum(b => b.Nodes.Count + b.Phis.Count),
            abi_inputs = contract.Inputs.Order().ToArray(), return_lanes = contract.Returns,
            physical_entry = fn.Params.Keys.Order().ToArray(), problems = fn.Problems.Take(8).ToArray(),
            unsupported = lifter.UnsupportedCounts.Take(8).Select(p => new { instruction = p.Key.ToString(), count = p.Value }).ToArray() });
        if (!ValidGraph(fn, allowUndefined: true) || lifter.UnsupportedCounts.Count != 0)
        {
            why = "raw graph has a problem, unknown auxiliary data or incomplete CFG";
            run.Observe(new { body, stage = "raw graph validation", passed = false,
                suspicious_nodes = fn.Blocks.SelectMany(b => b.Nodes.Concat(b.Phis)).Where(n => !n.Dead &&
                    (n.Block == null || n.Aux != null && n.Aux is not CallInfo)).Take(8).Select(DescribeNode).ToArray() });
            return null;
        }
        // Snapshot all raw loads before DCE. DCE treats an unused load as pure, which alone is not enough
        // for an alias proof: an unproved address may fault or refer to externally observable memory.
        var rawLoads = fn.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.Op == Op.Load)
            .Select(n => (Node: n, Safe: SafeRawLoad(program, fn, n, stackAt!))).ToArray();
        // The signature selects observations, never constructs input values or erases a memory/call effect.
        // Raw physical register reads are preserved independently and checked against the declared inputs.
        foreach (Block block in fn.Blocks)
        {
            if (block.Terminator is not { Op: Op.Return } ret) continue;
            if (ret.In.Length != 10 + A64Lifter.AbiPreservedVariables.Length) return null;
            ret.In = [..contract.Returns.Select(i => ret.In[i]), ..ret.In.Skip(10)];
        }
        DeadCode.Run(fn);
        // Unobserved caller-saved return lanes have now been sliced away. A still-live undefined value
        // must not disappear merely because an initializer guard is later normalized to its ready edge.
        if (!ValidGraph(fn, allowUndefined: false))
        {
            why = "observable raw graph is incomplete or reads an undefined value before initialization normalization";
            run.Observe(new { body, stage = "observable raw graph validation", passed = false });
            return null;
        }
        foreach (Block block in fn.Blocks)
            foreach (Node n in block.Nodes)
                if (!n.Dead && n.Op == Op.Call && !KnownCall(program, n, allowInitialization: true))
                {
                    why = "unknown call effect or incomplete ABI slots";
                    run.Observe(new { body, stage = "call ABI/effects", node = DescribeNode(n), passed = false });
                    return null;
                }
        run.Observe(new { body, stage = "initialization inputs", evidence = DescribeInitializationInputs(program,
            rawLoads.Select(load => load.Node)) });
        var normalizer = new Normalizer(program);
        var initializationReads = new HashSet<Node>();
        List<AliasInitialization>? initialization = normalizer.NormalizeAliasInitialization(fn, initializationReads);
        if (initialization == null)
        {
            why = "initialization has no complete matching proof";
            run.Observe(new { body, stage = "initialization", passed = false });
            return null;
        }
        run.Observe(new { body, stage = "initialization identities", passed = true,
            identities = initialization.Select(i => new { kind = i.Kind.ToString(), target = $"0x{i.Target:X}", slot = $"0x{i.Slot:X}" }).ToArray(),
            claimed_raw_reads = initializationReads.Count });
        if (rawLoads.Any(load => !load.Safe && !initializationReads.Contains(load.Node)))
        {
            why = "raw load is outside private memory and the exact initialization proof";
            run.Observe(new { body, stage = "raw read accounting", passed = false,
                unproved = rawLoads.Where(load => !load.Safe && !initializationReads.Contains(load.Node))
                    .Take(8).Select(load => DescribeNode(load.Node)).ToArray() });
            return null;
        }
        DeadCode.Run(fn);
        if (!PrivateMemory(program, fn, stackAt!, out why))
        {
            run.Observe(new { body, stage = "private memory before promotion", passed = false });
            return null;
        }
        List<FrameObject> frame = StackPromotion.Run(fn, (n, i) => ModfExtent(program, n, i));
        DeadCode.Run(fn);
        normalizer.Cleanup(fn);
        foreach (Block block in fn.Blocks)
        {
            if (block.Terminator is not { Op: Op.Return } ret) continue;
            if (ret.In.Length != contract.Returns.Length + A64Lifter.AbiPreservedVariables.Length) return null;
            for (int i = 0; i < A64Lifter.AbiPreservedVariables.Length; i++)
            {
                int variable = A64Lifter.AbiPreservedVariables[i];
                if (!fn.Params.TryGetValue(variable, out Node? incoming) ||
                    !SameIncoming(ret.In[contract.Returns.Length + i], incoming, []))
                {
                    why = $"callee state v{variable} not restored on every return";
                    run.Observe(new { body, stage = "preserved exit state", variable, passed = false,
                        value = DescribeNode(ret.In[contract.Returns.Length + i]) });
                    return null;
                }
            }
            ret.In = ret.In.Take(contract.Returns.Length).ToArray();
        }
        DeadCode.Run(fn);
        normalizer.Cleanup(fn);
        if (!ValidGraph(fn, allowUndefined: false))
        {
            why = "prepared graph has incomplete typed ownership, CFG or undefined values";
            run.Observe(new { body, stage = "prepared graph validation", passed = false });
            return null;
        }
        if (!PrivateMemory(program, fn, stackAt!, out why))
        {
            run.Observe(new { body, stage = "private memory after promotion", passed = false });
            return null;
        }
        var used = DeadCode.Uses(fn);
        if (fn.StackParams.Any(p => used.ContainsKey(p.Value)))
        {
            why = "unproved incoming stack argument";
            return null;
        }
        if (!FrameIsPrivateAndInitialized(program, fn, frame, out why))
        {
            run.Observe(new { body, stage = "frame initialization/escape", passed = false,
                frame = frame.Select(f => new { offset = f.Offset, size = f.Size }).ToArray() });
            return null;
        }
        foreach (var (variable, parameter) in fn.Params)
            if (used.ContainsKey(parameter) && variable != A64Lifter.VarSp && !contract.Inputs.Contains(variable))
            {
                why = $"live physical input v{variable} is outside the registered ABI";
                // The complete independently prepared candidate observes a physical input this registered
                // signature cannot supply. Unsupported preparation remains Unknown, never a mismatch.
                if (!original) run.Outcome = ProofOutcome.DefinitiveMismatch;
                run.Observe(new { body, stage = "physical input compatibility", variable, passed = false,
                    allowed = contract.Inputs.Order().ToArray(), live = fn.Params.Where(p => used.ContainsKey(p.Value)).Select(p => p.Key).Order().ToArray() });
                return null;
            }
        run.Observe(new { body, stage = "body prepared", passed = true,
            frame = frame.Select(f => new { offset = f.Offset, size = f.Size }).ToArray() });
        why = "";
        return new Prepared(fn, frame, initialization, native);
    }

    private static object DescribeInitializationInputs(ProgramAnalysis program, IEnumerable<Node> rawLoads)
    {
        var slots = new List<object>();
        foreach (ulong slot in rawLoads.Where(n => n.Type == VT.I64 && n.In.Length == 1 &&
                n.In[0] is { Op: Op.Const, Type: VT.I64 }).Select(n => n.In[0].UImm).Distinct().Take(8))
        {
            try
            {
                var usage = program.Model.ResolveUsageSlot(slot);
                program.Defaults.Slots.TryGetValue(slot, out var known);
                slots.Add(new { slot = $"0x{slot:X}", usage_kind = usage?.Kind.ToString(), usage_type = usage?.Type?.ToString(),
                    default_type_index = known?.Index, default_type_name = known?.FullName });
            }
            catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
            {
                slots.Add(new { slot = $"0x{slot:X}", observation_error = e.GetType().Name });
            }
        }
        return new { cctor_finished_offset = program.Klass.CctorFinished, bitflags_offset = program.Klass.Bitflags, slots };
    }

    private static object DescribeNode(Node node) => new
    {
        id = node.Id, address = $"0x{node.Addr:X}", operation = node.Op.ToString(), type = node.Type.ToString(), immediate = node.Imm,
        inputs = node.In.Take(8).Select(n => new { id = n.Id, operation = n.Op.ToString(), type = n.Type.ToString(), immediate = n.Imm }).ToArray(),
        call = node.Aux is CallInfo ci ? new { target = $"0x{ci.Target:X}", ci.Indirect, ci.Intrinsic, ci.NoReturn,
            slots = ci.Slots.Select(s => new { kind = s.Kind.ToString(), index = s.Index }).ToArray() } : null,
    };

    private static string FileHash(string path) =>
        Convert.ToHexStringLower(System.Security.Cryptography.SHA256.HashData(File.ReadAllBytes(path)));

    private static object DescribeProofBody(Prepared body) => new
    {
        start = $"0x{body.Native.Start:X}", end = $"0x{body.Native.End:X}", native_sha256 = body.Native.Sha256,
        blocks = body.Function.Blocks.Count,
        live_nodes = body.Function.Blocks.Sum(b => b.Phis.Count(n => !n.Dead) + b.Nodes.Count(n => !n.Dead)),
        live_inputs = body.Function.Params.Where(p => DeadCode.Uses(body.Function).ContainsKey(p.Value)).Select(p => p.Key).Order().ToArray(),
        initialization = body.Initialization.Select(i => new { kind = i.Kind.ToString(), target = $"0x{i.Target:X}", slot = $"0x{i.Slot:X}" }).ToArray(),
        frame = body.Frame.Select(f => new { offset = f.Offset, size = f.Size }).ToArray(),
        preserved_exit_state = "proved SP, x19..x30 and low 64 bits of v8..v15 on every return",
    };

    private static bool SameIncoming(Node node, Node expected, HashSet<Node> open)
    {
        if (ReferenceEquals(node, expected)) return true;
        if (node.Type != expected.Type || node.Aux != null || open.Count >= 64 || !open.Add(node)) return false;
        try
        {
            if (node.Op == Op.Phi && node.In.Length != 0)
                return node.In.All(n => SameIncoming(n, expected, open));
            // Stack promotion can expose the exact halves of a saved scalar FP register after the initial
            // IrBuilder construction. Recognize only these two bit identities; never infer restoration from
            // a shared source address, a partial-width load, arbitrary arithmetic or a merely similar lane.
            if (node is not { Op: Op.Trunc, Type: VT.I32, In.Length: 1 }) return false;
            Node bits = node.In[0];
            int lane = 1;
            if (bits is { Op: Op.ShrU, Type: VT.I64, In.Length: 2 } shifted)
            {
                if (shifted.In[1] is not { Op: Op.Const, Type: VT.I8, Imm: 32 }) return false;
                bits = shifted.In[0]; lane = 0;
            }
            return bits is { Op: Op.Concat, Type: VT.I64, In.Length: 2 } &&
                bits.In.All(n => n.Type == VT.I32) && SameIncoming(bits.In[lane], expected, open);
        }
        finally { open.Remove(node); }
    }

    private static bool KnownCall(ProgramAnalysis program, Node node, bool allowInitialization)
    {
        if (node.Op != Op.Call || node.Aux is not CallInfo { Indirect: false, NoReturn: false } call) return false;
        if (call.Intrinsic != null)
            return call.Target == 0 && call.Slots.Count == 0 && (node.Type is VT.F32 or VT.F64) &&
                (call.Intrinsic is "math.Ceiling" or "math.Floor" or "math.Round" or "math.Truncate") &&
                node.In.Length == 1 && node.In[0].Type == node.Type;
        HelperInfo? helper = program.Helpers.At(call.Target);
        if (helper == null || helper.NoReturn || helper.BufferFirst || call.Slots.Count != node.In.Length ||
            call.Slots.Distinct().Count() != call.Slots.Count) return false;
        if (helper.Kind == HelperKind.Modf)
        {
            int pointer = call.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, 0));
            return ModfExtent(program, node, pointer) > 0;
        }
        if (helper.Kind == HelperKind.MathFunction && helper.FloatArgs is >= 1 and <= 2 && helper.ReturnsValue)
        {
            int lanes = helper.IsDouble ? 2 : 1;
            if (node.In.Length != helper.FloatArgs * lanes) return false;
            return Enumerable.Range(0, helper.FloatArgs).SelectMany(r => Enumerable.Range(0, lanes).Select(l =>
                new ArgSlot(ArgSlotKind.FloatReg, r * 4 + l))).SequenceEqual(call.Slots) &&
                node.In.All(n => n.Type == VT.I32);
        }
        return allowInitialization && InitializationHelperContract(helper) && node.In.Length == 1 && node.In[0].Type == VT.I64 &&
            call.Slots.SequenceEqual([new ArgSlot(ArgSlotKind.IntReg, 0)]);
    }

    private static bool InitializationHelperContract(HelperInfo helper) =>
        (helper.Kind is HelperKind.MetadataInit or HelperKind.MetadataInitInline or HelperKind.ClassInit or HelperKind.ClassInitSlow) &&
        helper.IntArgs == 1 && helper.FloatArgs == 0 && !helper.IsDouble && !helper.NoReturn && !helper.BufferFirst &&
        helper.ReturnsValue == (helper.Kind is HelperKind.MetadataInitInline or HelperKind.ClassInitSlow);

    private static int ModfExtent(ProgramAnalysis program, Node node, int input)
    {
        if (node.Op != Op.Call || node.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } call ||
            program.Helpers.At(call.Target) is not { Kind: HelperKind.Modf, FloatArgs: 1, IntArgs: 2,
                ReturnsValue: true, NoReturn: false, BufferFirst: false } helper ||
            input < 0 || input >= node.In.Length || call.Slots.Count != node.In.Length ||
            call.Slots[input] != new ArgSlot(ArgSlotKind.IntReg, 0) || node.In[input].Type != VT.I64)
            return -1;
        int lanes = helper.IsDouble ? 2 : 1, seen = 0;
        if (node.In.Length != lanes + 1) return -1;
        for (int i = 0; i < node.In.Length; i++)
        {
            if (i == input) continue;
            ArgSlot slot = call.Slots[i];
            if (slot.Kind != ArgSlotKind.FloatReg || slot.Index < 0 || slot.Index >= lanes ||
                node.In[i].Type != VT.I32 || (seen & (1 << slot.Index)) != 0) return -1;
            seen |= 1 << slot.Index;
        }
        return seen == (1 << lanes) - 1 ? lanes * 4 : -1;
    }
}
