using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private const int Slot = -48;
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static void Check(bool ok, string why)
    {
        assertions++;
        if (!ok) throw new InvalidOperationException(why);
    }
    private static object Get(object target, string name) => target.GetType().GetField(name, All)!.GetValue(target)!;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x904, SectionFlags.Read | SectionFlags.Execute));
            uint[] caller =
            [
                0xA9BC7BFD, // stp x29,x30,[sp,#-64]!
                0xD2800000, // mov x0,#0 (MakeLarge's MethodInfo)
                0x910043E8, // add x8,sp,#16 (24-byte return buffer)
                0x940001FD, // bl 0x1800
                0xB94013E9, // ldr w9,[sp,#16] (old Large.a)
                0xB94027EA, // ldr w10,[sp,#36] (old Large.f)
                0x0B0A0129, // add w9,w9,w10
                0xB90033E9, // str w9,[sp,#48] (outside the reused object)
                0xA9017FFF, // stp xzr,xzr,[sp,#16] (all 16 bytes of the new Small)
                0x910043E0, // add x0,sp,#16
                0x52800061, // mov w1,#3
                0x528000A2, // mov w2,#5
                0x528000E3, // mov w3,#7
                0x52800164, // mov w4,#11
                0xD2800005, // mov x5,#0 (constructor's MethodInfo)
                0x94000231, // bl 0x1900
                0xB94033E9, // ldr w9,[sp,#48]
                0xB9401FEA, // ldr w10,[sp,#28] (new Small.d)
                0x0B0A0120, // add w0,w9,w10
                0xA8C47BFD, // ldp x29,x30,[sp],#64
                0xD65F03C0, // ret
            ];
            for (int i = 0; i < caller.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i * 4), caller[i]);
            // Calls are kept as known opaque callees. Independent managed bodies below supply their behavior.
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(0x800), 0xD4200000);
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(0x900), 0xD4200000);
        }
    }
    private sealed class Fixture
    {
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner, Large, Small, Envelope;
        public readonly TypeSig SmallType;
        public readonly MethodDef Run, MakeLarge, Constructor;
        public readonly FieldDef Source, MakeCalls, ConstructorCalls, BeforeConstructor;
        public readonly ProgramAnalysis Analysis;
        public readonly bool Generic;
        private readonly List<TypeDef> types = [];
        private int fieldIndex;
        public Fixture(bool generic)
        {
            Generic = generic;
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            string name = "FrameReceiverFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" }; Model.Assemblies = [Assembly];
            Owner = NewType("Operations", false); Large = NewType("Large", true);
            Small = NewType(generic ? "Small`1" : "Small", true); Envelope = NewType("Envelope", true);
            TypeSig i4 = Primitive(Il2CppTypeEnum.I4), first = i4;
            if (generic)
            {
                var parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Small };
                Small.GenericParameters = [parameter]; first = Model.Sigs.GenericParam(parameter);
            }
            SmallType = generic ? Model.Sigs.GenericInst(Small, [i4]) : Small.Sig;
            foreach (var (namePart, index) in new[] { "a", "b", "c", "d", "e", "f" }.Select((n, i) => (n, i)))
                AddField(Large, namePart, i4, index * 4);
            AddField(Small, "a", first, 0); AddField(Small, "b", i4, 4);
            AddField(Small, "c", i4, 8); AddField(Small, "d", i4, 12);
            AddField(Envelope, "prefix", Primitive(Il2CppTypeEnum.I8), 0); AddField(Envelope, "inner", SmallType, 8);
            Source = AddField(Owner, "Source", Large.Sig, 0, 0x16);
            MakeCalls = AddField(Owner, "MakeCalls", i4, 24, 0x16);
            ConstructorCalls = AddField(Owner, "ConstructorCalls", i4, 28, 0x16);
            BeforeConstructor = AddField(Owner, "BeforeConstructor", i4, 32, 0x16);
            Run = Method(0, Owner, "Run", 0x1000, i4, true);
            MakeLarge = Method(1, Owner, "MakeLarge", 0x1800, Large.Sig, true);
            Constructor = Method(2, Small, ".ctor", generic ? 0UL : 0x1900UL, Primitive(Il2CppTypeEnum.Void), false);
            Constructor.Flags |= MethodDef.SpecialName | MethodDef.RtSpecialName;
            Constructor.Parameters = new[] { first, i4, i4, i4 }.Select((t, i) =>
                new ParamDef { Index = i, Position = i, Name = "v" + i, Type = t }).ToArray();
            Owner.Methods = [Run, MakeLarge]; Small.Methods = [Constructor];
            Model.Types = types.ToArray(); Model.Methods = [Run, MakeLarge, Constructor];
            Model.MethodsByAddress[Run.Address] = [Run]; Model.MethodsByAddress[MakeLarge.Address] = [MakeLarge];
            if (generic)
            {
                var instance = new MethodInst { SpecIndex = 0, Method = Constructor, ClassArguments = [i4], Address = 0x1900 };
                Model.MethodInsts = [instance]; Model.InstsByAddress[instance.Address] = [instance];
            }
            else Model.MethodsByAddress[Constructor.Address] = [Constructor];
            Analysis = new ProgramAnalysis(Model, new Helpers());
        }
        public TypeSig Primitive(Il2CppTypeEnum type) => Model.Sigs.Primitive(type);
        private TypeDef NewType(string name, bool value)
        {
            var type = new TypeDef { Index = types.Count, Assembly = Assembly, Name = name, Namespace = "Fixture",
                Token = 0x02000001U + (uint)types.Count, IsValueType = value,
                Flags = value ? TypeDef.SequentialLayout | TypeDef.Sealed | 1 : TypeDef.Sealed | 1 };
            type.Sig = Model.Sigs.TypeDef(type); types.Add(type); Assembly.Types.Add(type); return type;
        }
        private FieldDef AddField(TypeDef owner, string name, TypeSig type, int offset, ushort attrs = 6)
        {
            var field = new FieldDef { Index = fieldIndex, DeclaringType = owner, Name = name, Type = type,
                Token = 0x04000001U + (uint)fieldIndex++, Offset = offset + (owner.IsValueType ? 16 : 0), Attrs = attrs };
            owner.Fields = [.. owner.Fields, field]; return field;
        }
        private static MethodDef Method(int index, TypeDef owner, string name, ulong address, TypeSig result, bool isStatic) =>
            new() { Index = index, DeclaringType = owner, Name = name, Address = address, ReturnType = result,
                Token = 0x06000001U + (uint)index, Flags = (ushort)(6 | (isStatic ? MethodDef.Static : 0)),
                Slot = MethodDef.InvalidSlot, ImplFlags = 8 };
        public (HirBuilder Builder, HMethod Hir, HCall Call) Direct(string shape = "mismatch")
        {
            var function = new Function { Address = Run.Address, End = Run.Address + 4, Regs = RegisterModel.Arm64 };
            var block = new Block { Id = 0, Start = Run.Address, End = Run.Address + 4 };
            function.Blocks.Add(block); block.Nodes.Add(function.NewNode(Op.Return, VT.None, block));
            var builder = new HirBuilder(Analysis, new LiftedMethod { Function = function, Method = Run,
                Abi = Analysis.Abi.For(Run, [], []), Normalization = new NormalizeResult() });
            var hir = (HMethod)Get(builder, "_h");
            TypeSig held = shape == "same" ? SmallType : shape == "field" ? Envelope.Sig : Large.Sig;
            var variable = new HVar { Index = 0, Name = "slot", Type = held, AddressTaken = true };
            hir.Locals.Add(variable);
            ((Dictionary<(int, string), HVar>)Get(builder, "_frameVars"))[(Slot, held.Key)] = variable;
            HExpr receiver = new HLocal(variable) { Type = held };
            if (shape == "field") receiver = new HField { Object = receiver, Field = Envelope.Fields[1], Type = SmallType };
            if (shape == "address") receiver = new HAddressOf(receiver) { Type = Model.Sigs.ByRef(SmallType) };
            TypeSig? declaring = Generic ? SmallType : null;
            if (shape == "open") declaring = Model.Sigs.GenericInst(Small, [Model.Sigs.GenericParam(Small.GenericParameters[0])]);
            if (shape == "bare") declaring = null;
            if (shape == "stale") declaring = Envelope.Sig;
            if (shape == "instance") Constructor.Name = "Change";
            var call = new HCall { Method = Constructor, DeclaringType = declaring, This = receiver,
                Type = Constructor.ReturnType,
                Arguments = new[] { 3, 5, 7, 11 }.Select(v => (HExpr)new HConst(v, Primitive(Il2CppTypeEnum.I4))).ToArray() };
            if (shape == "missing-argument") call.Arguments = [];
            hir.Blocks.Add(new HBlock { Id = 0, Statements = [new HEval(call)] });
            typeof(HirBuilder).GetMethod("CheckStructAssignments", All)!.Invoke(builder, null);
            return (builder, hir, call);
        }
    }

    private static void FrameReceiverClr()
    {
        foreach (bool generic in new[] { false, true })
        {
            var f = new Fixture(generic);
            Check(f.Analysis.Abi.For(f.MakeLarge, [], []).Return == ReturnKind.Buffer,
                "The large value uses the real hidden-buffer ABI");
            HMethod hir = new MethodPipeline(f.Analysis).Recover(f.Run);
            Check(hir.Problems.Count == 0, "Full recovery separates receiver lifetimes: " + string.Join("; ", hir.Problems));
            var emitter = new AssemblyEmitter(f.Model); emitter.Build();
            foreach (TypeDef type in f.Model.Types)
                emitter[type].BaseType = emitter[type].Module.ImportReference(type.IsValueType ? typeof(ValueType) : typeof(object));
        using var coreLibrary = EmissionCoreLibrary.Attach(f.Model, emitter);
            string? issue = new BodyEmitter(emitter, f.Model).Emit(f.Run, hir);
            Check(issue == null, "BodyEmitter accepts the recovered receiver types: " + issue);
            Check(emitter[f.Run].Body.Instructions.Count(i => (i.OpCode.Code is Code.Call or Code.Newobj) &&
                i.Operand is Mono.Cecil.MethodReference m && m.Name == ".ctor") == 1,
                "The constructor remains exactly one effectful operation");
            void Increment(ILProcessor il, FieldDef field)
            {
                il.Append(il.Create(OpCodes.Ldsfld, emitter[field])); il.Append(il.Create(OpCodes.Ldc_I4_1));
                il.Append(il.Create(OpCodes.Add)); il.Append(il.Create(OpCodes.Stsfld, emitter[field]));
            }
            var makeBody = new Mono.Cecil.Cil.MethodBody(emitter[f.MakeLarge]);
            emitter[f.MakeLarge].Body = makeBody;
            var make = makeBody.GetILProcessor(); Increment(make, f.MakeCalls);
            make.Append(make.Create(OpCodes.Ldsfld, emitter[f.Source])); make.Append(make.Create(OpCodes.Ret));
            var constructorBody = new Mono.Cecil.Cil.MethodBody(emitter[f.Constructor]);
            emitter[f.Constructor].Body = constructorBody;
            var ctor = constructorBody.GetILProcessor(); Increment(ctor, f.ConstructorCalls);
            // Fields in the synthetic generic body belong to Small<T>, not the bare generic definition.
            // A FieldDef token alone can bind its non-generic fields using the shared reference-type layout.
            Mono.Cecil.TypeReference constructorOwner = emitter[f.Small];
            if (generic)
            {
                var self = new Mono.Cecil.GenericInstanceType(constructorOwner);
                foreach (var parameter in emitter[f.Small].GenericParameters) self.GenericArguments.Add(parameter);
                constructorOwner = self;
            }
            Mono.Cecil.FieldReference ConstructorField(FieldDef field) => generic
                ? new Mono.Cecil.FieldReference(field.Name, emitter[field].FieldType, constructorOwner) : emitter[field];
            // The constructor deliberately reads its incoming receiver. Its name and arity do not prove write-only.
            ctor.Append(ctor.Create(OpCodes.Ldarg_0)); ctor.Append(ctor.Create(OpCodes.Ldfld, ConstructorField(f.Small.Fields[3])));
            ctor.Append(ctor.Create(OpCodes.Stsfld, emitter[f.BeforeConstructor]));
            for (int i = 0; i < f.Small.Fields.Length; i++)
            {
                ctor.Append(ctor.Create(OpCodes.Ldarg_0)); ctor.Append(ctor.Create(OpCodes.Ldarg, emitter[f.Constructor].Parameters[i]));
                ctor.Append(ctor.Create(OpCodes.Stfld, ConstructorField(f.Small.Fields[i])));
            }
            ctor.Append(ctor.Create(OpCodes.Ret));
            using var stream = new MemoryStream(); emitter.Assemblies[f.Assembly].Write(stream);
            var assembly = System.Reflection.Assembly.Load(stream.ToArray());
            Type owner = assembly.GetType("Fixture.Operations", true)!, large = assembly.GetType("Fixture.Large", true)!;
            MethodInfo run = owner.GetMethod("Run")!;
            Type small = assembly.GetType(generic ? "Fixture.Small`1" : "Fixture.Small", true)!;
            if (generic) small = small.MakeGenericType(typeof(int));
            object independentlyConstructed = Activator.CreateInstance(small, new object[] { 3, 5, 7, 11 })!;
            Check(f.Small.Fields.Select(field => (int)small.GetField(field.Name)!.GetValue(independentlyConstructed)!)
                .SequenceEqual(new[] { 3, 5, 7, 11 }), "The independent managed callee binds every field to its actual generic instance");
            int[] samples = [0, 1, -1, int.MinValue, int.MaxValue, unchecked((int)0x87654321), 123456789, -987654321];
            foreach (int first in samples)
            foreach (int last in new[] { -1, 0, 17 })
            {
                object source = Activator.CreateInstance(large)!;
                int[] fields = [first, 101, -203, 307, -409, last];
                for (int i = 0; i < fields.Length; i++) large.GetField(f.Large.Fields[i].Name)!.SetValue(source, fields[i]);
                owner.GetField("Source")!.SetValue(null, source); owner.GetField("MakeCalls")!.SetValue(null, 0);
                owner.GetField("ConstructorCalls")!.SetValue(null, 0); owner.GetField("BeforeConstructor")!.SetValue(null, -1);
                int actual = (int)run.Invoke(null, null)!, expected = unchecked(first + last + 11);
                if (actual != expected)
                {
                    Console.Error.WriteLine($"Receiver case generic={generic}, first={first}, last={last}, actual={actual}, expected={expected}");
                    Console.Error.WriteLine(HirPrinter.Print(hir));
                    foreach (var instruction in emitter[f.Run].Body.Instructions) Console.Error.WriteLine(instruction);
                    foreach (var instruction in constructorBody.Instructions) Console.Error.WriteLine(instruction);
                }
                Check(actual == expected,
                    $"The old large value is observed before the new small receiver overwrites its bytes (generic={generic}, actual={actual}, expected={expected})");
                Check((int)owner.GetField("BeforeConstructor")!.GetValue(null)! == 0,
                    "The explicit complete zero initialization reaches the read/write constructor");
                Check((int)owner.GetField("MakeCalls")!.GetValue(null)! == 1 &&
                    (int)owner.GetField("ConstructorCalls")!.GetValue(null)! == 1,
                    "Both native call effects occur exactly once");
            }
        }
    }

    private sealed record SplitCase(Function Function, Node Producer, Node Observe, Node Constructor,
        Node LowZero, Node? HighZero, Node Result, Node? ObserveAfter, Node? Escape);
    private static SplitCase Flow(string shape)
    {
        var fn = new Function { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        var block = new Block { Id = 0, Start = fn.Address, End = fn.End }; fn.Blocks.Add(block);
        Node sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
        Node Const(long value) { Node c = fn.NewNode(Op.Const, VT.I64, null); c.Imm = value; return c; }
        Node Add(Op op, VT type, params Node[] inputs)
        {
            Node n = fn.NewNode(op, type, block, inputs); block.Nodes.Add(n); return n;
        }
        Node Address(int offset) => Add(Op.Add, VT.I64, sp, Const(offset));
        Node Call(ulong target, Node address)
        {
            Node call = Add(Op.Call, VT.None, address);
            call.Aux = new CallInfo { Target = target, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] }; return call;
        }
        Node slot = Address(Slot), producer = Call(0x1800, slot), observe = Call(0x1A00, slot);
        Node? escape = null;
        if (shape == "alias")
        {
            Node external = fn.NewNode(Op.Param, VT.I64, null); external.Imm = 0; fn.Params[0] = external;
            escape = Add(Op.Store, VT.None, external, slot);
        }
        Node low = Add(Op.Store, VT.None, slot, Const(0));
        Node? high = shape == "partial" ? null : Add(Op.Store, VT.None, Address(Slot + 8), Const(0));
        Node constructor = Call(0x1900, slot), result = Add(Op.Load, VT.I32, Address(Slot + 12));
        Node? after = shape == "old-read" ? Call(0x1A00, slot) : null;
        Add(Op.Return, VT.None, result);
        return new SplitCase(fn, producer, observe, constructor, low, high, result, after, escape);
    }
    private static int Offset(Node address) => address.Op == Op.Add && address.In[1].IsConst
        ? checked((int)IrBuilder.SImm(address.In[1])) : throw new InvalidOperationException("Expected an exact frame address");
    private static void ReceiverBoundaries()
    {
        foreach (bool generic in new[] { false, true })
        {
            foreach (string shape in new[] { "mismatch", "address", "instance", "missing-argument" })
            {
                var direct = new Fixture(generic).Direct(shape);
                Check(direct.Builder.FrameConflicts.SetEquals([Slot]) && direct.Builder.ScalarSlotConflicts.SetEquals([Slot]),
                    "A known closed receiver mismatch identifies only its actual frame slot: " + shape);
                Check(direct.Hir.Problems.Count == 1 && direct.Hir.Problems[0].Contains("receiver"),
                    "An unseparated incompatible receiver remains an explicit diagnostic");
            }
            foreach (string shape in generic ? new[] { "same", "field", "open", "bare", "stale" } : new[] { "same", "field", "stale" })
            {
                var direct = new Fixture(generic).Direct(shape);
                Check(direct.Builder.FrameConflicts.Count == 0 && direct.Builder.ScalarSlotConflicts.Count == 0 &&
                    direct.Hir.Problems.Count == 0, "Compatible or unproved receiver types add no speculative conflict: " + shape);
            }
            foreach (string shape in new[] { "complete", "partial", "alias", "old-read" })
            {
                var direct = new Fixture(generic).Direct();
                SplitCase flow = Flow(shape);
                int moves = StackSplitting.Run(flow.Function, direct.Builder.FrameConflicts,
                    (call, _) => ReferenceEquals(call, flow.Constructor) ? 16 : 24,
                    (call, _) => ReferenceEquals(call, flow.Producer),
                    (call, _) => ReferenceEquals(call, flow.Observe) || ReferenceEquals(call, flow.ObserveAfter),
                    reach: _ => 24, lenient: direct.Builder.ScalarSlotConflicts);
                if (shape == "complete")
                {
                    Check(moves > 0 && Offset(flow.Producer.In[0]) != Offset(flow.Constructor.In[0]),
                        "Complete initialization separates the two types through the existing reaching-definition proof");
                    Check(Offset(flow.Producer.In[0]) == Offset(flow.Observe.In[0]) &&
                        Offset(flow.LowZero.In[0]) == Offset(flow.Constructor.In[0]) &&
                        Offset(flow.HighZero!.In[0]) == Offset(flow.Constructor.In[0]) + 8 &&
                        Offset(flow.Result.In[0]) == Offset(flow.Constructor.In[0]) + 12,
                        "Every old read, complete initialization, receiver call, and new read follows its proved lifetime");
                }
                else
                {
                    Check(moves == 0 && Offset(flow.Producer.In[0]) == Slot && Offset(flow.Constructor.In[0]) == Slot,
                        "No split without proof when " + shape);
                    Check(direct.Hir.Problems.Count == 1, "A rejected split cannot silently convert the receiver mismatch to clean");
                }
                Check(!flow.Producer.Dead && !flow.Constructor.Dead && !flow.LowZero.Dead &&
                    flow.HighZero is not { Dead: true } && flow.ObserveAfter is not { Dead: true } && flow.Escape is not { Dead: true },
                    "The splitter retains observable calls, zero stores, live aliases, and old-value reads");
            }
        }
    }

    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group <frame-receiver-clr|receiver-boundaries|all> and/or --report <file>.");
        }
        var groups = new Dictionary<string, Action> { ["frame-receiver-clr"] = FrameReceiverClr, ["receiver-boundaries"] = ReceiverBoundaries };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception e) { failed.Add(name + ": " + e.Message); Console.Error.WriteLine(e); }
        }
        string json = JsonSerializer.Serialize(new { suite = "frame-value-type-receivers", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "Only new receiver groups. ARM64 lifting/recovery, BodyEmitter and CLR for nongeneric/closed generic stack reuse; receiver conflicts and existing reaching-definition/alias boundaries." },
            new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
