using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// These are focused IR pass boundaries, not extra native lifts. The original
// public-read entry still runs all eight native callers and their CLR oracle.
internal static class PairEntryValuesCases
{
    private static int _checks, _routes, _kept, _removed;
    private static readonly MethodInfo Leftovers = typeof(MethodPipeline).GetMethod("Leftovers",
        BindingFlags.Static | BindingFlags.NonPublic, null, [typeof(Function), typeof(MethodAbi)], null)!;

    private static void Check(bool value, string message)
    {
        if (!value) throw new InvalidOperationException("paired entry values: " + message);
        _checks++;
    }

    internal static void Run()
    {
        _checks = _routes = _kept = _removed = 0;
        // Construct only the existing fixture metadata; Build/Lift is not called.
        var f = new ManagedReadRouteFixture(false, build: false);
        CallingConvention arm = f.Analysis.Abi;
        TypeSig integer = f.Integer;
        TypeSig floating = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4);
        TypeSig wide = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        TypeDef hfa = Struct(f, "FloatPair", 8, floating, floating);
        TypeDef large = Struct(f, "LargeResult", 24, wide, wide, wide);
        MethodDef Method(string name, TypeSig result, params TypeSig[] parameters) => new()
        {
            Name = name, DeclaringType = f.Host, Flags = (ushort)(6 | MethodDef.Static), ReturnType = result,
            Parameters = parameters.Select((type, index) => new ParamDef { Position = index, Type = type }).ToArray(),
        };
        MethodAbi Abi(string name, params TypeSig[] parameters) => arm.For(Method(name, integer, parameters), [], []);
        void Pair(MethodAbi abi, int argument, int position)
        {
            AbiParam parameter = abi.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == argument);
            Check(abi.Known && parameter.Pass == PassKind.IntegerPair && parameter.Count == 2 &&
                parameter.Size == 16 && parameter.Position == position,
                "real AAPCS64 classifies the complete two-register argument at " + position);
        }

        MethodAbi first = Abi("PairFirst", f.Wrapper.Sig, integer, f.Boolean);
        Pair(first, 0, 0);
        Route("pair at x0/x1", arm.Regs, first, [0, 1, 2, 3, 4]);

        MethodAbi shifted = Abi("PairAfterScalars", integer, integer, f.Wrapper.Sig);
        Pair(shifted, 2, 2);
        Route("pair at x2/x3", arm.Regs, shifted, [0, 1, 2, 3, 4]);

        TypeSig[] six = Enumerable.Repeat(integer, 6).Append(f.Wrapper.Sig).ToArray();
        MethodAbi last = Abi("LastRegisterPair", six);
        Pair(last, 6, 6);
        Check(last.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == arm.Regs.FirstStackPosition,
            "the trailing method pointer moves to the stack after x6/x7");
        Route("last pair at x6/x7", arm.Regs, last, [0, 1, 2, 3, 4, 5, 6, 7]);

        MethodAbi stacked = Abi("PairDoesNotFit", Enumerable.Repeat(integer, 7).Append(f.Wrapper.Sig).ToArray());
        Pair(stacked, 7, arm.Regs.FirstStackPosition);
        Check(stacked.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == arm.Regs.FirstStackPosition + 2,
            "the pair occupies two stack slots, not x7 plus x8");
        Route("pair entirely on stack", arm.Regs, stacked, [0, 1, 2, 3, 4, 5, 6], stackPair: true);

        MethodAbi mixed = Abi("SeparateFloatingBank", floating, hfa.Sig, f.Wrapper.Sig);
        Pair(mixed, 2, 0);
        Check(mixed.Params[0] is { Pass: PassKind.Float, Position: 16 } &&
            mixed.Params[1] is { Pass: PassKind.FloatAggregate, Position: 17, Count: 2 },
            "scalar and homogeneous floating arguments have their independent register bank");
        Route("float/HFA slots do not claim GP indices", arm.Regs, mixed, [0, 1, 2], floatRegisters: [0, 1, 2]);

        MethodAbi buffered = arm.For(Method("SeparateResultBuffer", large.Sig, f.Wrapper.Sig), [], []);
        Pair(buffered, 0, 0);
        Check(buffered.Return == ReturnKind.Buffer && buffered.ReturnBuffer is { Position: 8 },
            "x8 is the separately occupied native result-buffer register");
        Route("x8 return buffer remains live", arm.Regs, buffered, [0, 1, 2, 8]);

        MethodAbi unknown = Abi("UnknownAbi", f.Wrapper.Sig);
        unknown.Known = false;
        Route("unknown ABI cannot erase unclaimed argument registers", arm.Regs, unknown, [0, 1, 2, 3, 4, 5, 6, 7, 8]);

        MethodAbi malformed = Abi("UnrepresentableSlots", f.Wrapper.Sig);
        int at = malformed.Params.FindIndex(p => p.Role == ParamRole.Argument);
        malformed.Params[at] = malformed.Params[at] with { Position = arm.Regs.IntArgs.Length - 1 };
        // A deliberately corrupted ABI claim would require a nonexistent x9
        // argument slot. It is not evidence for deleting every other GP input.
        Route("unrepresentable slot set stays conservative", arm.Regs, malformed, [0, 1, 2, 3, 4, 5, 6, 7, 8]);

        var win = new Win64Abi(f.Model, f.Analysis.Layouts);
        MethodAbi windows = win.For(Method("ExistingWin64Path", integer, f.Wrapper.Sig, integer, floating), [], []);
        Check(windows.Known && windows.Params[0].Pass == PassKind.Indirect && windows.Params[0].Position == 0 &&
            windows.Params[2].Pass == PassKind.Float && windows.Params[2].Position == 2,
            "Win64 keeps its one-slot indirect aggregate and shared float positions");
        Route("unchanged Win64 branch", win.Regs, windows, [0, 1, 3], floatRegisters: [2]);

        Console.WriteLine($"PAIRED_ENTRY_VALUES_PASS abi_routes={_routes} kept_stores={_kept} removed_stores={_removed} checks={_checks}");
    }

    private static TypeDef Struct(ManagedReadRouteFixture f, string name, int size, params TypeSig[] fields)
    {
        var definition = new TypeDef
        {
            Index = f.Model.Types.Length, Token = (uint)(0x02000001 + f.Model.Types.Length), Name = name,
            Namespace = "PairEntryFixture", Assembly = f.Host.Assembly, IsValueType = true,
            Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed | TypeDef.BeforeFieldInit,
            BaseType = f.ValueType.Sig, Sizes = new RawTypeSizes((uint)(size + 16), size, 0, 0),
        };
        definition.Sig = f.Model.Sigs.TypeDef(definition);
        int offset = 16;
        definition.Fields = fields.Select((type, index) =>
        {
            var field = new FieldDef
            {
                Index = f.Model.Fields.Length + index, Token = (uint)(0x04000001 + f.Model.Fields.Length + index),
                Name = "Value" + index, DeclaringType = definition, Type = type, Offset = offset, Attrs = 6,
            };
            offset += f.Analysis.Layouts.SizeOf(type).Size;
            return field;
        }).ToArray();
        f.Model.Types = [.. f.Model.Types, definition];
        f.Model.Fields = [.. f.Model.Fields, .. definition.Fields];
        definition.Assembly.Types.Add(definition);
        return definition;
    }

    private static void Route(string name, RegisterModel regs, MethodAbi abi, int[] liveGpPositions,
        bool stackPair = false, int[]? floatRegisters = null)
    {
        var block = new Block { Id = 0, Start = 0x7000, End = 0x7800 };
        var function = new Function { Regs = regs, Blocks = [block] };
        Node Parameter(int variable, VT type = VT.I64)
        {
            if (function.Params.TryGetValue(variable, out Node? found)) return found;
            Node result = function.NewNode(Op.Param, type, null); result.Imm = variable;
            function.Params.Add(variable, result); return result;
        }
        Node Add(Op operation, VT type, params Node[] inputs)
        {
            Node result = function.NewNode(operation, type, block, inputs);
            result.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(result); return result;
        }
        Node stack = Parameter(regs.StackPointer);
        Node Address(int displacement)
        {
            Node constant = function.NewNode(Op.Const, VT.I64, null); constant.Imm = displacement;
            return Add(Op.Add, VT.I64, stack, constant);
        }
        var writes = new List<(Node Store, Node Address, Node Value, ulong Pc, bool Keep)>();
        void Store(Node value, bool keep)
        {
            Node address = Address(-0x400 + writes.Count * 8);
            Node store = Add(Op.Store, VT.None, address, value);
            writes.Add((store, address, value, store.Addr, keep));
        }
        for (int position = 0; position < regs.IntArgs.Length; position++)
            Store(Parameter(regs.IntArgs[position]), liveGpPositions.Contains(position));
        int[] scratch = regs.SharedPositions ? [0, 10, 11] : [9, 18, 30];
        foreach (int variable in scratch) Store(Parameter(variable), false);
        foreach (int register in floatRegisters ?? [])
            Store(Parameter(regs.FloatLane(register, 0), VT.I32), true);
        var stackInputs = new List<Node>();
        if (stackPair)
            for (int word = 0; word < 2; word++)
            {
                Node load = Add(Op.Load, VT.I64, Address(word * 8));
                stackInputs.Add(load); Store(load, true);
            }
        Node originalTaken = Parameter(regs.IntArgs[liveGpPositions[0]]);
        Node originalScratch = Parameter(scratch[0]);
        Node call = Add(Op.Call, VT.None, originalTaken, originalScratch);
        call.Aux = new CallInfo { Target = 0x8000, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };

        var classify = (Func<Node, bool>)Leftovers.Invoke(null, [function, abi])!;
        Check(writes.Where(w => w.Value.Op == Op.Param).All(w => classify(w.Value) == !w.Keep),
            name + ": real pipeline entry predicate covers every original register");
        Check(UndefinedValues.Run(function, classify, deadArguments: !regs.SharedPositions),
            name + ": real undefined-value pass executes its deletion path");
        Check(block.Nodes.Where(n => n.Op == Op.Store).SequenceEqual(writes.Where(w => w.Keep).Select(w => w.Store)),
            name + ": retained stores are the original nodes in their original order");
        foreach (var write in writes)
        {
            Check(write.Store.Dead == !write.Keep && write.Store.Op == Op.Store && write.Store.Addr == write.Pc &&
                write.Store.In.Length == 2 && ReferenceEquals(write.Store.In[0], write.Address) &&
                ReferenceEquals(write.Store.In[1], write.Value), name + ": exact original store identity/value/PC retained");
            if (write.Keep) _kept++; else _removed++;
        }
        Check(stackInputs.All(n => !n.Dead && block.Nodes.Contains(n)), name + ": incoming stack lanes are not undefined GP values");
        Check(!call.Dead && block.Nodes.Contains(call) && ReferenceEquals(call.In[0], originalTaken) &&
            (regs.SharedPositions ? ReferenceEquals(call.In[1], originalScratch) : call.In[1].IsConstValue(0)),
            name + ": the existing call-argument leftover policy is unchanged");
        _routes++;
    }
}
