using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Binary;

internal static class StackAllocationProof29472
{
    private static void Need(bool condition, string message)
    { if (!condition) throw new InvalidDataException("29472 stack-allocation proof: " + message); }

    private static HExpr Strip(HExpr value)
    { while (value is HConv convert) value = convert.Operand; return value; }
    private static bool Constant(HExpr? value, long expected) => value != null &&
        Strip(value) is HConst constant && constant.Value != null && Convert.ToInt64(constant.Value) == expected;
    private static bool Local(HExpr value, HVar variable) => Strip(value) is HLocal local &&
        ReferenceEquals(local.Variable, variable);

    public static object Check(HMethod body, MethodDefinition emitted, NativeImage native, string[] traces)
    {
        Need(body.Method.Index == 29472 && body.TryRegions.Count == 0, "unexpected method or EH");
        ulong[] definitions = [0x25f0ba8, 0x25f0f20];
        ulong[] clears = [0x25f0bbc, 0x25f0f34];
        var statements = body.Blocks.SelectMany(block => block.Statements).ToArray();
        var allocations = new List<HAssign>();
        foreach (ulong address in definitions)
        {
            Need(native.U32(address) == 0xd10803f8u && native.U32(address + 4) == 0x9100031fu,
                "original SUB X24,SP,#512 / MOV SP,X24 differs");
            var found = statements.OfType<HAssign>().Where(statement => statement.Address == address &&
                statement.Value is HTypeExpr { Op: HTypeOp.StackAlloc }).ToArray();
            Need(found.Length == 1 && found[0].Target is HLocal &&
                found[0].Value is HTypeExpr allocation && Constant(allocation.Operand, 512),
                "original allocation address or 512-byte extent was lost");
            allocations.Add(found[0]);
        }
        HVar pointer = ((HLocal)allocations[0].Target).Variable;
        Need(Local(allocations[1].Target, pointer), "exclusive native definitions still use different locals");
        foreach (ulong address in clears)
        {
            uint instruction = native.U32(address);
            long displacement = ((long)(instruction & 0x03ffffffu) << 38) >> 36;
            Need((instruction & 0xfc000000u) == 0x94000000u &&
                unchecked((ulong)((long)address + displacement)) == 0x4f516f0UL,
                "original memset call target differs");
            var found = statements.OfType<HEval>().Where(statement => statement.Address == address &&
                statement.Expression is HCall).ToArray();
            Need(found.Length == 1 && found[0].Expression is HCall call && call.Method.Name == "MemSet" &&
                call.Arguments.Length == 3 && Local(call.Arguments[0], pointer) &&
                Constant(call.Arguments[1], 0) && Constant(call.Arguments[2], 512),
                "original clear call/local/byte count changed");
        }
        Need(native.U32(0x25f0f60UL) == 0xb900031fu, "original STR WZR,[X24] differs");
        var joined = statements.OfType<HAssign>().Where(statement => statement.Address == 0x25f0f60UL &&
            statement.Target is HDeref dereference && Local(dereference.Pointer, pointer) && Constant(statement.Value, 0)).ToArray();
        Need(joined.Length == 1, "join store no longer uses the shared allocated storage");
        Need(traces.Any(trace => trace.Contains("native-exclusive-allocation offset=-1184 bytes=512", StringComparison.Ordinal) &&
            trace.Contains("same-entry-sp=true pairwise-exclusive=true all-uses-assigned=true original-allocations-retained=true", StringComparison.Ordinal)),
            "generic same-SP/exclusion/all-path certificate absent");
        object il = CheckEmittedFlow(emitted);
        return new
        {
            complete = true, index = 29472, nativeAllocationAddresses = definitions.Select(address => $"0x{address:x}").ToArray(),
            originalClearAddresses = clears.Select(address => $"0x{address:x}").ToArray(), bytesPerAllocation = 512,
            sharedHirLocal = pointer.Name, originalNativePairsVerified = true, originalClearCallsRetained = true,
            joinStoreAddress = "0x25f0f60", sameEntryStackStorage = true, allEmittedReadsDefinitelyAllocated = true,
            il, wholeMethodBehaviorTested = false, wholeGameRevalidated = false
        };
    }

    private static int StoredLocal(Instruction instruction) => instruction.OpCode.Code switch
    {
        Code.Stloc_0 => 0, Code.Stloc_1 => 1, Code.Stloc_2 => 2, Code.Stloc_3 => 3,
        Code.Stloc or Code.Stloc_S when instruction.Operand is VariableDefinition variable => variable.Index,
        _ => -1
    };
    private static int LoadedLocal(Instruction instruction) => instruction.OpCode.Code switch
    {
        Code.Ldloc_0 => 0, Code.Ldloc_1 => 1, Code.Ldloc_2 => 2, Code.Ldloc_3 => 3,
        Code.Ldloc or Code.Ldloc_S or Code.Ldloca or Code.Ldloca_S when instruction.Operand is VariableDefinition variable => variable.Index,
        _ => -1
    };

    private static object CheckEmittedFlow(MethodDefinition method)
    {
        Need(method.HasBody && method.Body.ExceptionHandlers.Count == 0, "actual emitted IL/EH differs");
        Instruction[] code = method.Body.Instructions.ToArray();
        var at = code.Select((instruction, index) => (instruction, index)).ToDictionary(pair => pair.instruction, pair => pair.index);
        var allocations = code.Where(instruction => instruction.OpCode.Code == Code.Localloc).ToArray();
        Need(allocations.Length == 3 && allocations.All(instruction => instruction.Next != null && StoredLocal(instruction.Next) >= 0),
            "expected frame allocation plus two original native locallocs");
        var groups = allocations.GroupBy(instruction => StoredLocal(instruction.Next)).Where(group => group.Count() == 2).ToArray();
        Need(groups.Length == 1, "actual IL did not store both native locallocs in one variable");
        int variable = groups[0].Key;
        Need(method.Body.Variables[variable].VariableType is PointerType, "shared IL local is not a native pointer");
        var definitions = groups[0].Select(instruction => at[instruction.Next]).ToHashSet();
        var successors = new List<int>[code.Length];
        var predecessors = Enumerable.Range(0, code.Length).Select(_ => new List<int>()).ToArray();
        for (int i = 0; i < code.Length; i++)
        {
            successors[i] = [];
            Instruction instruction = code[i];
            switch (instruction.OpCode.FlowControl)
            {
                case FlowControl.Branch:
                    Need(instruction.Operand is Instruction, "unsupported branch operand");
                    successors[i].Add(at[(Instruction)instruction.Operand]);
                    break;
                case FlowControl.Cond_Branch:
                    if (instruction.Operand is Instruction target) successors[i].Add(at[target]);
                    else if (instruction.Operand is Instruction[] targets) successors[i].AddRange(targets.Select(target => at[target]));
                    else Need(false, "unsupported conditional operand");
                    if (i + 1 < code.Length) successors[i].Add(i + 1);
                    break;
                case FlowControl.Return:
                case FlowControl.Throw:
                    break;
                default:
                    if (i + 1 < code.Length) successors[i].Add(i + 1);
                    break;
            }
            foreach (int successor in successors[i]) predecessors[successor].Add(i);
        }
        var reachable = new HashSet<int>(); var queue = new Stack<int>(); queue.Push(0);
        while (queue.TryPop(out int i)) if (reachable.Add(i)) foreach (int next in successors[i]) queue.Push(next);
        foreach (int definition in definitions)
        {
            var seen = new HashSet<int>(); queue = new Stack<int>(successors[definition]);
            while (queue.TryPop(out int i))
            {
                Need(!definitions.Contains(i), "both allocations can execute in one invocation");
                if (seen.Add(i)) foreach (int next in successors[i]) queue.Push(next);
            }
        }
        bool[] before = Enumerable.Repeat(true, code.Length).ToArray();
        bool[] after = Enumerable.Repeat(true, code.Length).ToArray();
        bool changed;
        do
        {
            changed = false;
            foreach (int i in reachable.Order())
            {
                bool incoming = i != 0 && predecessors[i].Any(reachable.Contains) &&
                    predecessors[i].Where(reachable.Contains).All(predecessor => after[predecessor]);
                bool outgoing = StoredLocal(code[i]) == variable ? definitions.Contains(i) : incoming;
                if (incoming != before[i] || outgoing != after[i]) changed = true;
                before[i] = incoming; after[i] = outgoing;
            }
        } while (changed);
        int[] loads = reachable.Where(i => LoadedLocal(code[i]) == variable).ToArray();
        Need(loads.Length >= 7 && loads.All(i => before[i]), "emitted native pointer read before either original allocation");
        Need(loads.All(i => code[i].OpCode.Code is not (Code.Ldloca or Code.Ldloca_S)), "shared pointer local escapes by address");
        return new { method = method.FullName, sharedLocal = variable, locallocCount = allocations.Length,
            nativeLocallocCount = definitions.Count, sharedPointerReadCount = loads.Length,
            allReadsCoveredByOriginalAllocations = true, definitionsMutuallyExclusive = true };
    }
}
