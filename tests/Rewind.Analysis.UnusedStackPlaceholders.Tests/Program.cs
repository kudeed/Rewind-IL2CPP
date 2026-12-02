using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private const BindingFlags Static = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
    private static int assertions;
    private static readonly List<string> cases = [];
    private static object Get(object target, string field) =>
        target.GetType().GetField(field, Instance)!.GetValue(target)!;
    private static void Set(object target, string field, object? value) =>
        target.GetType().GetField(field, Instance)!.SetValue(target, value);
    private static object? Invoke(object target, string method, params object?[] args) =>
        target.GetType().GetMethod(method, Instance)!.Invoke(target, args);
    private static Type MeaningType(string name) =>
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!;
    private static object Meaning(string name, params object?[] args) =>
        Activator.CreateInstance(MeaningType(name), Instance, null, args, null)!;
    private static object Junk => MeaningType("SJunk").GetField("Instance", Static)!.GetValue(null)!;
    private static void Check(bool condition, string reason)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(reason);
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000;
            Memory = new byte[0x2000];
            Sections.Add(new ImageSection("fixture", MemoryBase, (ulong)Memory.Length,
                SectionFlags.Read | SectionFlags.Execute));
            for (ulong at = 0x1000; at < 0x3000; at += 4) Word(at, 0xD503201F);
            Word(0x1000, 0x94000400); // exact BL to 0x2000
            Word(0x103C, 0xD65F03C0);
            Word(0x201C, 0xD65F03C0);
            FunctionTable.Add(new FunctionRange(0x1000, 0x1040, 0));
            FunctionTable.Add(new FunctionRange(0x2000, 0x2020, 0));
        }
        public void Word(ulong at, uint word) =>
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(at - MemoryBase), 4), word);
        public void SetArch(CpuArch arch) => Arch = arch;
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly HirBuilder Builder;
        public readonly MethodDef Caller, Callee;
        public readonly MethodAbi OwnAbi, CalleeAbi;
        public AbiParam Parameter;
        public readonly TypeSig I8;
        public readonly Function Function = new() { Address = 0x1000, End = 0x1040, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1040 };
        public readonly Function Raw = new() { Address = 0x2000, End = 0x2020, Regs = RegisterModel.Arm64 };
        public readonly Block RawEntry = new() { Id = 0, Start = 0x2000, End = 0x2020 };
        public readonly Node Placeholder, Call, StackPointer, RawReturn;
        public Node? Value;
        public CallInfo Info => (CallInfo)Call.Aux!;
        public IDictionary Semantics => (IDictionary)Get(Builder, "_sem");
        public IDictionary Decisions => (IDictionary)Get(Builder, "_unusedStackArguments");

        public Fixture(Il2CppTypeEnum scalar = Il2CppTypeEnum.I8)
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "UnusedStackFixture", ImageName = "UnusedStackFixture.dll" };
            var owner = new TypeDef { Index = 0, Token = 0x02000001, Assembly = assembly,
                Namespace = "Fixture", Name = "ScalarCalls", Flags = 1 };
            owner.Sig = Model.Sigs.TypeDef(owner); assembly.Types.Add(owner);
            I8 = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            TypeSig result = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            Caller = new MethodDef { Index = 0, Token = 0x06000001, Name = "Caller", DeclaringType = owner,
                Address = Function.Address, ReturnType = result, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot };
            Callee = new MethodDef { Index = 1, Token = 0x06000002, Name = "ConsumesEight",
                DeclaringType = owner, Address = Raw.Address, ReturnType = result,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
                Parameters = Enumerable.Range(0, 9).Select(index => new ParamDef
                {
                    Index = index, Position = index, Name = "a" + index,
                    Type = index == 8 ? Model.Sigs.Primitive(scalar) : I8
                }).ToArray() };
            owner.Methods = [Caller, Callee];
            Model.Assemblies = [assembly]; Model.Types = [owner]; Model.Methods = [Caller, Callee];
            Model.MethodsByAddress[Caller.Address] = [Caller];
            Model.MethodsByAddress[Callee.Address] = [Callee];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            OwnAbi = Analysis.Abi.For(Caller, [], []);
            CalleeAbi = Analysis.Abi.For(Callee, [], []);
            Parameter = CalleeAbi.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 8);
            Function.Blocks.Add(Entry);
            Placeholder = Function.NewNode(Op.Param, VT.I64, null);
            Placeholder.Imm = Function.StackParamBase - 64;
            Function.StackParams[-64] = Placeholder;
            Value = Placeholder;
            var inputs = new List<Node>();
            var slots = new List<ArgSlot>();
            foreach (AbiParam p in CalleeAbi.Params)
            {
                inputs.Add(ReferenceEquals(p, Parameter) ? Placeholder : Constant(Function, 0));
                slots.Add(Function.Regs.IsStackPosition(p.Position)
                    ? new ArgSlot(ArgSlotKind.Stack, Function.Regs.StackSlotOf(p.Position))
                    : new ArgSlot(ArgSlotKind.IntReg, Function.Regs.IntArgs[Function.Regs.IntRegisterOf(p.Position)]));
            }
            Call = Function.NewNode(Op.Call, VT.None, Entry, inputs.ToArray());
            Call.Addr = 0x1000; Call.Aux = new CallInfo { Target = Callee.Address, Slots = slots };
            Entry.Nodes.Add(Call);
            Node end = Function.NewNode(Op.Return, VT.None, Entry); end.Addr = 0x103C; Entry.Nodes.Add(end);
            Raw.Blocks.Add(RawEntry);
            StackPointer = Raw.NewNode(Op.Param, VT.I64, null);
            StackPointer.Imm = Raw.Regs.StackPointer; Raw.Params[Raw.Regs.StackPointer] = StackPointer;
            RawReturn = Raw.NewNode(Op.Return, VT.None, RawEntry);
            RawReturn.Addr = 0x201C; RawEntry.Nodes.Add(RawReturn);
            Builder = new HirBuilder(Analysis, new LiftedMethod { Function = Function, Method = Caller,
                ClassArguments = [], MethodArguments = [], Normalization = new NormalizeResult(), Abi = OwnAbi });
            Set(Builder, "_cfg", new Cfg(Function));
            // Supply a complete raw body as an existing cache entry. Never populate the Boolean
            // decision cache: the real production full-body byte/escape proof must still run.
            ((IDictionary)Get(Builder, "_unusedArgumentBodies"))[Callee.Address] = Raw;
        }

        public static Node Constant(Function function, long value)
        {
            Node node = function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node;
        }
        public void Offset(int offset)
        {
            Function.StackParams.Clear();
            Placeholder.Imm = Function.StackParamBase + offset;
            Function.StackParams[offset] = Placeholder;
        }
        public void Replace(Node? value)
        {
            var wanted = new ArgSlot(ArgSlotKind.Stack, Function.Regs.StackSlotOf(Parameter.Position));
            int at = Info.Slots.IndexOf(wanted);
            Value = value;
            if (value != null) Call.In[at] = value;
            else
            {
                Info.Slots.RemoveAt(at);
                Call.In = Call.In.Where((_, index) => index != at).ToArray();
            }
        }
        public Node RawNode(Op op, VT type, params Node[] inputs)
        {
            Node node = Raw.NewNode(op, type, RawEntry, inputs);
            node.Addr = RawEntry.Start + (ulong)(RawEntry.Nodes.Count - 1) * 4;
            RawEntry.Nodes.Insert(RawEntry.Nodes.Count - 1, node);
            return node;
        }
        public Node Address(long offset) => offset == 0 ? StackPointer :
            RawNode(Op.Add, VT.I64, StackPointer, Constant(Raw, offset));
        public void Load(long offset)
        {
            Node address = Address(offset);
            Node read = RawNode(Op.Load, VT.I64, address);
            // A genuine A64 stack read accompanies the synthetic raw memory node.
            if (offset >= 0 && offset % 8 == 0 && offset < 32768)
                Image.Word(read.Addr, 0xF94003E0 | ((uint)(offset / 8) << 10));
        }
        public HExpr? Recover() => (HExpr?)Invoke(Builder, "UnusedStackArgument", Call, Callee, CalleeAbi, Parameter, Value);
        public bool? Decision()
        {
            var key = (Callee.Address, Function.Regs.StackOffsetOf(Parameter.Position), Parameter.Size);
            return Decisions.Contains(key) ? (bool)Decisions[key]! : null;
        }
    }

    private static void Positive(string name, Action<Fixture>? change = null, Il2CppTypeEnum scalar = Il2CppTypeEnum.I8)
    {
        var f = new Fixture(scalar); change?.Invoke(f);
        string caller = f.Function.Dump(), body = f.Raw.Dump();
        int meanings = f.Semantics.Count;
        HExpr? result = f.Recover();
        Check(result is HConst { Value: int or long } constant &&
            Convert.ToInt64(constant.Value) == 0 && ReferenceEquals(result.Type, f.Parameter.Type),
            name + " returns a typed representative only after the complete callee proof");
        Check(f.Decision() == true, name + " must actually run and cache the full callee proof");
        Check(f.Function.Dump() == caller && f.Raw.Dump() == body,
            name + " preserves the caller, raw callee, original inputs and call shape");
        Check(f.Semantics.Count == meanings, name + " does not give the placeholder a fabricated global meaning");
        cases.Add(name);
    }

    private static void Reject(string name, Action<Fixture> change, bool fullProof = false)
    {
        var f = new Fixture(); change(f);
        string caller = f.Function.Dump(), body = f.Raw.Dump();
        Check(f.Recover() == null, name + " must remain unresolved");
        Check(fullProof ? f.Decision() == false : f.Decisions.Count == 0,
            name + (fullProof ? " fails the real complete callee proof" : " never reaches a callee decision"));
        Check(f.Function.Dump() == caller && f.Raw.Dump() == body,
            name + " leaves all original evidence intact");
        cases.Add(name);
    }

    private static void Main()
    {
        Positive("canonical_private_entry");
        Positive("fresh_complete_native_lift", f =>
            ((IDictionary)Get(f.Builder, "_unusedArgumentBodies")).Clear());
        Positive("fresh_native_lift_disjoint_stack_read", f =>
        {
            f.Load(8);
            ((IDictionary)Get(f.Builder, "_unusedArgumentBodies")).Clear();
        });
        Positive("private_range_ends_at_entry_sp", f => f.Offset(-8));
        Positive("exact_unbound_junk_cache", f => f.Semantics[f.Placeholder] = Junk);
        Positive("narrow_formal_keeps_full_native_private_cell", scalar: Il2CppTypeEnum.I4);
        Positive("existing_missing_value", f => f.Replace(null));
        Positive("existing_undefined_value", f => f.Replace(f.Function.NewNode(Op.Undef, VT.I64, null)));
        Positive("callee_disjoint_stack_word", f => f.Load(8));

        Reject("incoming_stack_parameter", f => f.Offset(0));
        Reject("private_word_crosses_into_incoming_area", f => f.Offset(-4));
        Reject("negative_parameter_without_stack_entry", f => f.Function.StackParams.Clear());
        Reject("mismatched_stack_entry_identity", f =>
            f.Function.StackParams[-64] = f.Function.NewNode(Op.Param, VT.I64, null));
        Reject("mismatched_stack_parameter_offset", f => f.Placeholder.Imm--);
        Reject("same_node_in_two_entry_cells", f => f.Function.StackParams[-72] = f.Placeholder);
        Reject("also_owned_by_a_register", f => f.Function.Params[0] = f.Placeholder);
        Reject("real_managed_argument", f => f.Semantics[f.Placeholder] =
            Meaning("SVal", new HArg(0) { Type = f.I8 }));
        Reject("noncanonical_junk_meaning", f => f.Semantics[f.Placeholder] = Meaning("SJunk"));
        Reject("constrained_metadata_meaning", f => f.Semantics[f.Placeholder] =
            Meaning("SConstrained", f.I8, null));
        Reject("held_problem", f => ((IDictionary)Get(f.Builder, "_heldProblems"))[f.Placeholder] =
            new List<string> { "pending evidence" });
        Reject("held_dependency", f => ((IDictionary)Get(f.Builder, "_heldUnder"))[f.Placeholder] =
            new List<Node> { f.Placeholder });
        Reject("planned_materialization", f => ((ISet<Node>)Get(f.Builder, "_materialize")).Add(f.Placeholder));
        Reject("nonentry_definition", f => f.Placeholder.Block = f.Entry);
        Reject("dead_placeholder", f => f.Placeholder.Dead = true);
        Reject("annotated_placeholder", f => f.Placeholder.Aux = new object());
        Reject("placeholder_with_input", f => f.Placeholder.In = [Fixture.Constant(f.Function, 0)]);
        Reject("insufficient_native_width", f => f.Placeholder.Type = VT.I32);
        Reject("floating_placeholder", f => f.Placeholder.Type = VT.F64);
        Reject("real_constant_value", f => f.Replace(Fixture.Constant(f.Function, 37)));
        Reject("unregistered_runtime_parameter", f => f.Replace(f.Function.NewNode(Op.Param, VT.I64, null)));
        Reject("unknown_own_abi", f => f.OwnAbi.Known = false);
        Reject("fully_shared_own_abi", f => f.OwnAbi.UsesFullySharedRuntime = true);
        Reject("different_architecture", f => f.Image.SetArch(CpuArch.X64));
        Reject("different_register_model", f => f.Function.Regs = RegisterModel.Win64);
        Reject("formal_byref", f => f.Parameter = f.Parameter with { Type = f.Model.Sigs.ByRef(f.I8) });
        Reject("formal_aggregate", f => f.Parameter = f.Parameter with { Pass = PassKind.IntegerPair, Count = 2 });
        Reject("hidden_context", f => f.Parameter = f.Parameter with { Role = ParamRole.MethodInfo });
        Reject("nonstack_formal", f => f.Parameter = f.Parameter with { Position = 0 });
        Reject("unknown_callee_abi", f => f.CalleeAbi.Known = false);
        Reject("fully_shared_own_return_buffer", f => f.OwnAbi.UsesFullySharedReturnBuffer = true);
        Reject("fully_shared_callee_return_buffer", f => f.CalleeAbi.UsesFullySharedReturnBuffer = true);
        Reject("fully_shared_callee_abi", f => f.CalleeAbi.UsesFullySharedRuntime = true);
        Reject("noncall_native_encoding", f => f.Image.Word(f.Call.Addr, 0xD503201F));
        Reject("different_native_target", f => f.Image.Word(f.Call.Addr, 0x94000401));
        Reject("indirect_call", f => f.Info.Indirect = true);
        Reject("intrinsic_call", f => f.Info.Intrinsic = "atomic");
        Reject("different_direct_target", f => f.Info.Target += 4);
        Reject("virtual_target", f => f.Callee.Flags |= MethodDef.Virtual);
        Reject("abstract_target", f => f.Callee.Flags |= MethodDef.Abstract);
        Reject("ambiguous_registered_target", f => f.Model.MethodsByAddress[f.Callee.Address].Add(f.Caller));
        Reject("formal_capture_is_a_different_value", f =>
            f.Call.In[f.Info.Slots.IndexOf(new ArgSlot(ArgSlotKind.Stack, 0))] = Fixture.Constant(f.Function, 12));
        Reject("duplicate_physical_capture", f =>
        {
            f.Info.Slots.Add(new ArgSlot(ArgSlotKind.Stack, 0));
            f.Call.In = [.. f.Call.In, f.Placeholder];
        });

        Reject("fresh_native_lift_reads_formal_bytes", f =>
        {
            f.Load(0);
            ((IDictionary)Get(f.Builder, "_unusedArgumentBodies")).Clear();
        }, fullProof: true);
        Reject("callee_authenticated_return", f => f.Image.Word(0x201C, 0xD65F0BFF), fullProof: true);
        Reject("callee_overwrites_return_address", f => f.Image.Word(0x2000, 0xAA0003FE), fullProof: true);
        Reject("callee_unrepresented_hint_inputs", f => f.Image.Word(0x2000, 0xD503233F), fullProof: true);
        Reject("callee_reads_the_formal_bytes", f => f.Load(0), fullProof: true);
        Reject("callee_writes_the_formal_bytes", f =>
        {
            f.RawNode(Op.Store, VT.None, f.StackPointer, Fixture.Constant(f.Raw, 1));
            f.Image.Word(0x2000, 0xF90003E0);
        }, fullProof: true);
        Reject("callee_overlapping_memory_access", f => f.RawNode(Op.Load, VT.I64, f.Address(4)), fullProof: true);
        Reject("callee_stack_pointer_passed_to_call", f =>
        {
            Node call = f.RawNode(Op.Call, VT.None, f.StackPointer);
            call.Aux = new CallInfo { Target = 0x2800, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
        }, fullProof: true);
        Reject("callee_stack_pointer_stored_elsewhere", f =>
            f.RawNode(Op.Store, VT.None, Fixture.Constant(f.Raw, 0x2800), f.StackPointer), fullProof: true);
        Reject("callee_stack_pointer_returned", f => f.RawReturn.In = [f.StackPointer], fullProof: true);
        Reject("callee_dynamic_stack_address", f =>
            f.RawNode(Op.Add, VT.I64, f.StackPointer, f.Raw.NewNode(Op.Param, VT.I64, null)), fullProof: true);
        Reject("callee_stack_pointer_phi_escape", f =>
        {
            Node phi = f.Raw.NewNode(Op.Phi, VT.I64, f.RawEntry, f.StackPointer);
            f.RawEntry.Phis.Add(phi);
        }, fullProof: true);
        Reject("callee_incomplete_extent", f => f.Raw.End -= 4, fullProof: true);
        Reject("callee_reported_problem", f => f.Raw.Problems.Add("incomplete instruction"), fullProof: true);
        Reject("callee_exception_region", f => f.Raw.TryRegions.Add(new TryRegionInfo()), fullProof: true);
        Reject("callee_nonstandard_return_control", f => f.Image.Word(0x201C, 0xD65F0000), fullProof: true);
        Reject("callee_without_exact_range", f =>
        {
            f.Image.FunctionTable.Clear(); Set(f.Analysis, "_ranges", null);
        }, fullProof: true);

        Console.WriteLine(JsonSerializer.Serialize(new
        {
            passed = true, group = "unused-stack-placeholders", assertions, cases,
            scope = "canonical unbound private stack entries admitted only to the unchanged complete callee byte-read and pointer-escape proof; no native batch acceptance asserted"
        }));
    }
}
