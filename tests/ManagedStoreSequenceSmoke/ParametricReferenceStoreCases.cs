using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Prepared source only for the central v11 stage2 run. This file does not claim
// that the recovered original method, an exported DLL or Android execution passed.
internal static class ParametricReferenceStoreCases
{
    internal static void Run()
    {
        int checks = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); checks++; }
        foreach (bool constructed in new[] { false, true })
        foreach (bool callback in new[] { false, true })
        {
            var f = new ParametricReferenceProofFixture(constructed, callback);
            Node[] nodes = f.Block.Nodes.ToArray(); HStmt[] statements = f.Hir.Statements.ToArray();
            Check(f.Match(), "exact parameter-independent generic owner reference store");
            Check(nodes.SequenceEqual(f.Block.Nodes) && statements.SequenceEqual(f.Hir.Statements),
                "source and assignment are observed without evaluation or replacement");
        }
        var fixedBase = new ParametricReferenceProofFixture(); fixedBase.GenericBase(false); fixedBase.Record();
        Check(fixedBase.Match(), "array<T> in generic base retains a parameter-independent size");
        var paddedBase = new ParametricReferenceProofFixture(); paddedBase.TailPaddedBase(); paddedBase.Record();
        Check(paddedBase.Match(), "Android Itanium base tail padding retains the exact recorded scalar sibling");
        paddedBase.Witness!.Layouts.ReuseBaseTailPadding = false;
        Check(!paddedBase.Match(), "a desktop base-size policy cannot reinterpret the recorded Android tail padding");
        var packed = new ParametricReferenceProofFixture(constructed: true); packed.Data.Owner.PackingSize = 8; packed.Record();
        Check(packed.Match(), "explicit Pack=8 retains aligned reference slots");
        void Reject(string label, Action<ParametricReferenceProofFixture> change, bool rebuild = false)
        {
            var f = new ParametricReferenceProofFixture(); change(f); if (rebuild) f.Record();
            Check(!f.Match(), label);
        }
        Reject("bare T is not an invariant width, even in shared reference context", f =>
            f.Data.Owner.Fields[0].Type = f.Data.Parameter, true);
        Reject("parameter-dependent generic base remains open", f => f.GenericBase(true), true);
        Reject("a generic value field with bare T remains variable", f =>
        {
            var value = f.Data.Base.Task;
            f.Data.Owner.Fields[0].Type = f.Data.Model.Sigs.GenericInst(value, [f.Data.Parameter]);
        }, true);
        Reject("explicit or overlapping layout remains open", f =>
            f.Data.Owner.Flags = (f.Data.Owner.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout, true);
        Reject("unrecorded instance field is not ignored", f =>
            f.Data.Owner.Fields[0].Offset = -1, true);
        var unaligned = new ParametricReferenceProofFixture(constructed: true);
        unaligned.Data.Owner.PackingSize = 1;
        unaligned.Data.Owner.Fields[0].Type = unaligned.Data.Model.Sigs.Primitive(Il2CppTypeEnum.U1);
        unaligned.Record(); Check(!unaligned.Match(), "Pack=1 unaligned reference field stays outside the rule");
        Reject("field type annotation is not a substitution proof", f => f.Target.Type = f.Data.Callback, true);
        Reject("target is an instance field, not a static-storage alias", f =>
            f.Target.Field.Attrs |= FieldDef.Static, true);
        Reject("declaring generic owner must be exact", f => f.Target.DeclaringType = f.Data.Base.State.Sig, true);
        Reject("different native slot remains open", f => f.Call.In[0] = f.At(f.NativeRoot, 32));
        Reject("only the exact retained assignment witnesses the effect", f => f.Hir.Statements.Clear());
        Reject("effect between store and marker remains", f => f.Insert(new Node
            { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x9000 } }));
        Reject("load between store and marker remains", f => f.Insert(new Node
            { Op = Op.Load, Type = VT.I64, In = [f.Store.In[0]] }));
        Reject("a class-init/control-flow edge cannot be crossed", f => f.Insert(new Node { Op = Op.Jump }));
        Reject("another managed effect remains", f => f.Hir.Statements.Add(new HEval(new HOpaque("effect"))));
        Reject("source native width stays pointer-sized", f => f.Store.In[1].Type = VT.I32, true);
        Reject("receiver native producer mutation invalidates the witness", f =>
            f.NativeRoot.Op = Op.Phi);
        Reject("receiver native operands remain the captured SSA value", f =>
            f.NativeRoot.In = [new Node { Op = Op.Param, Type = VT.I64 }]);
        Reject("source native producer mutation invalidates the witness", f =>
            f.Store.In[1].Op = Op.Load);
        Reject("receiver managed binding cannot be substituted", f =>
            f.Target.Object = new HArg(4) { Type = f.Root.Type });
        Reject("an opaque source cannot become a reference", f =>
            f.Assignment.Value = f.Binding = new HOpaque("unresolved") { Type = f.Data.Text }, true);
        Reject("a different saved local is not the retained source", f =>
            f.Binding = new HLocal(new HVar { Type = f.Data.Text }) { Type = f.Data.Text }, true);
        Reject("non-void tail cannot consume a physical return", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("a live return projection in another block remains " + lane, f =>
            {
                var projection = new Node { Op = Op.Proj, Type = VT.I64, Imm = lane, In = [f.Call], Block = f.Other };
                f.Other.Nodes.Add(projection); f.Used.Add(projection);
            });
        var call = new ParametricReferenceProofFixture(); call.CallSource(); call.Record();
        Check(call.Match(), "exact retained managed call result with integer reference ABI");
        call.Abi!.Return = ReturnKind.StructInRegister;
        Check(!call.Match(), "aggregate return cannot authorize a reference store");
        call = new ParametricReferenceProofFixture(); call.CallSource(); call.Record();
        ((HCall)call.Assignment.Value).MethodArguments = [call.Data.Parameter];
        Check(!call.Match(), "changed generic call arguments invalidate the retained source");

        var siblings = new ParametricReferenceProofFixture(); siblings.ScalarSiblings();
        Check(siblings.Match(), "same-owner Int32 and Int64 parameter stores retain the earlier reference barrier proof");
        siblings.Hir.Statements.RemoveAt(1);
        Check(!siblings.Match(), "missing intermediate managed sibling store invalidates the chain");
        siblings = new ParametricReferenceProofFixture(); siblings.ScalarSiblings();
        siblings.Call.In[0] = siblings.At(siblings.NativeRoot, 32);
        Check(!siblings.Match(), "a scalar sibling cannot itself authorize a GC marker");
        siblings = new ParametricReferenceProofFixture(); siblings.ScalarSiblings();
        siblings.Block.Nodes.Insert(1, new Node { Op = Op.Load, Type = VT.I64, Block = siblings.Block,
            In = [siblings.Store.In[0]] });
        Check(!siblings.Match(), "unretained native read between sibling stores stops the proof");

        foreach (bool callback in new[] { false, true })
        {
            var native = new ParametricReferenceNativeFixture(callback);
            Check(Convert.ToHexString(SHA256.HashData(Convert.FromHexString(native.Fragment))).ToLowerInvariant() == native.FragmentSha,
                "frozen original pre-index store and marker bytes");
            HMethod hir = native.Build();
            Check(hir.Problems.Count == 0, "original store fragment recovers without an opaque barrier: " + string.Join("; ", hir.Problems));
            Check(hir.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a => a.Target is HField field &&
                ReferenceEquals(field.Field, native.Data.Owner.Fields[callback ? 0 : 1])), "the original typed field store survives");
            Check(new ParametricReferenceNativeFixture(callback, proved: false).Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "the helper's native mark-only contract is still required");
            Check(new ParametricReferenceNativeFixture(callback, wrongSlot: true).Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "same generic metadata cannot hide a different native marker address");
            if (!callback) CheckEmitted(native, hir, Check);
        }
        Console.WriteLine($"PARAMETRIC_REFERENCE_STORE_SMOKE_PASS checks={checks}");
    }

    private static void CheckEmitted(ParametricReferenceNativeFixture fixture, HMethod hir, Action<bool, string> check)
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        string name = "ParametricReference_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", flags)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", flags)!.GetValue(emitter)!;
        var parameters = (Dictionary<Rewind.Model.GenericParam, GenericParameter>)typeof(AssemblyEmitter).GetField("_genericParams", flags)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType model in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(model, core.MainModule.GetType(model.ReflectionName) ?? throw new InvalidOperationException(model.ReflectionName));
        var owner = new TypeDefinition("ParametricFixture", "Owner`1", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        module.Types.Add(owner); types.Add(fixture.Data.Owner, owner);
        var generic = new GenericParameter("T", owner); owner.GenericParameters.Add(generic);
        parameters.Add(fixture.Data.Generic, generic);
        foreach (FieldDef field in fixture.Data.Owner.Fields)
        {
            var emitted = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, emitter.Import(module, field.Type));
            owner.Fields.Add(emitted); fields.Add(field, emitted);
        }
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Void);
        run.Parameters.Add(new ParameterDefinition("source", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.String)); owner.Methods.Add(run);
        ((Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", flags)!.GetValue(emitter)!).Add(fixture.Caller, run);
        check(new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Caller, hir) == null, "generic typed field store emits valid CIL");
        check(run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stfld) == 1 &&
            !run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "CIL retains exactly the original stfld and no opaque replacement");
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type definition = System.Reflection.Assembly.Load(stream.ToArray()).GetType("ParametricFixture.Owner`1", true)!;
        foreach (Type argument in new[] { typeof(string), typeof(int) })
        foreach (string? value in new string?[] { "original reference", null })
        {
            Type closed = definition.MakeGenericType(argument);
            object instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(closed);
            closed.GetField("SavePath")!.SetValue(instance, "unchanged sibling");
            closed.GetMethod("Run")!.Invoke(instance, [value]);
            check(ReferenceEquals(closed.GetField("CloudSaveKey")!.GetValue(instance), value),
                "reference identity and null survive both value and reference generic instantiations");
            check((string?)closed.GetField("SavePath")!.GetValue(instance) == "unchanged sibling", "neighboring field is unchanged");
        }
    }
}

internal sealed class ParametricReferenceMetadata
{
    internal readonly ClosedAggregateCopyMetadata Base;
    internal Il2CppModel Model => Base.Model;
    internal readonly ModelType Owner;
    internal readonly GenericParam Generic;
    internal readonly TypeSig Text, Callback, Parameter;
    internal ParametricReferenceMetadata(NativeImage? image = null)
    {
        Base = new(false, image); Text = Model.Sigs.Primitive(Il2CppTypeEnum.String);
        ModelType objectType = Model.Types.Single(t => t.ReflectionName == "System.Object");
        Owner = new ModelType { Index = 6, Name = "Owner`1", Namespace = "ParametricFixture", Flags = 1,
            Assembly = Base.State.Assembly, BaseType = objectType.Sig, Sizes = new RawTypeSizes(48, 48, 0, 0) };
        Generic = new GenericParam { Index = 20, Position = 0, Name = "T", OwnerType = Owner };
        Owner.GenericParameters = [Generic]; Owner.Sig = Model.Sigs.TypeDef(Owner); Parameter = Model.Sigs.GenericParam(Generic);
        var callback = new ModelType { Index = 7, Name = "Func`1", Namespace = "System", Flags = 1,
            IsDelegate = true, Assembly = objectType.Assembly, BaseType = objectType.Sig };
        callback.GenericParameters = [new GenericParam { Index = 21, Position = 0, Name = "T", OwnerType = callback }];
        callback.Sig = Model.Sigs.TypeDef(callback); Callback = Model.Sigs.GenericInst(callback, [Parameter]);
        Owner.Fields = new[] { ("Getter", Callback), ("CloudSaveKey", Text), ("SavePath", Text), ("RelativeFileName", Text) }
            .Select((v, i) => new FieldDef { Index = 30 + i, Name = v.Item1, Type = v.Item2, DeclaringType = Owner,
                Offset = 16 + 8 * i, Attrs = 6 }).ToArray();
        Model.Types = [.. Model.Types, Owner, callback]; Model.Fields = [.. Model.Fields, .. Owner.Fields];
    }
}

internal sealed class ParametricReferenceProofFixture
{
    internal readonly ParametricReferenceMetadata Data = new();
    internal readonly Block Block = new(), Other = new();
    internal readonly HBlock Hir = new();
    internal readonly Node NativeRoot = new() { Op = Op.Param, Type = VT.I64 };
    internal readonly HArg Root;
    internal readonly HField Target;
    internal HExpr Binding;
    internal readonly HAssign Assignment;
    internal readonly Node Store, Call;
    internal readonly HashSet<Node> Used = [];
    internal bool ManagedVoid = true;
    internal MethodAbi? Abi;
    internal ManagedParametricReferenceStoreBarrierProof.Witness? Witness;
    internal ParametricReferenceProofFixture(bool constructed = false, bool callback = false)
    {
        TypeSig owner = constructed ? Data.Model.Sigs.GenericInst(Data.Owner, [Data.Parameter]) : Data.Owner.Sig;
        Root = new HArg(-1) { Type = owner };
        FieldDef field = Data.Owner.Fields[callback ? 0 : 1];
        Target = new HField { Object = Root, DeclaringType = owner, Field = field, Type = field.Type };
        Binding = new HArg(0) { Type = field.Type }; Assignment = new HAssign(Target, Binding) { Address = 0x1010 };
        Store = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = 0x1010,
            In = [At(NativeRoot, field.Offset), new Node { Op = Op.Param, Type = VT.I64 }] };
        Call = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1014,
            In = [At(NativeRoot, field.Offset)], Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.AddRange([Store, Call]); Hir.Statements.Add(Assignment); Record();
    }
    internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64,
        In = [root, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
    internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
    internal void Record() => Witness = ManagedParametricReferenceStoreBarrierProof.Record(Store, Assignment,
        Binding, Root, Root, NativeRoot, 0, new LayoutCalculator(Data.Model) { ReferenceParameters = [Data.Generic] },
        Data.Model.Sigs, [Block, Other], Abi);
    internal bool Match() => Witness != null && ManagedParametricReferenceStoreBarrierProof.CanElide(
        Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
    internal void CallSource()
    {
        var method = new MethodDef { DeclaringType = Data.Owner, Name = "GetText", Flags = MethodDef.Static | 6,
            ReturnType = Data.Text };
        Assignment.Value = Binding = new HCall { Method = method, DeclaringType = Root.Type, Type = Data.Text };
        var producer = new Node { Op = Op.Call, Type = VT.None, Addr = 0x1008, Block = Block, Aux = new CallInfo { Target = 0x9000 } };
        var projection = new Node { Op = Op.Proj, Type = VT.I64, Addr = 0x1008, Block = Block,
            In = [producer], Imm = CallResult.IntReturn };
        Block.Nodes.InsertRange(0, [producer, projection]); Store.In[1] = projection;
        Abi = new MethodAbi { Return = ReturnKind.Integer, ReturnSize = 8, ReturnType = Data.Text };
    }
    internal void GenericBase(bool dependent)
    {
        var parent = new ModelType { Index = 20, Name = "GenericBase`1", Flags = 1, Assembly = Data.Owner.Assembly,
            BaseType = Data.Owner.BaseType, Sizes = new RawTypeSizes(24, 24, 0, 0) };
        var parameter = new GenericParam { Index = 22, Position = 0, Name = "T", OwnerType = parent };
        parent.GenericParameters = [parameter]; parent.Sig = Data.Model.Sigs.TypeDef(parent);
        TypeSig open = Data.Model.Sigs.GenericParam(parameter);
        parent.Fields = [new FieldDef { Index = 40, Name = "BaseValue", DeclaringType = parent, Offset = 16,
            Type = dependent ? open : Data.Model.Sigs.SzArray(open), Attrs = 6 }];
        Data.Owner.BaseType = Data.Model.Sigs.GenericInst(parent, [Data.Parameter]);
        Data.Owner.Sizes = new RawTypeSizes(56, 56, 0, 0);
        foreach (FieldDef field in Data.Owner.Fields) field.Offset += 8;
        Store.In[0] = At(NativeRoot, Target.Field.Offset); Call.In[0] = At(NativeRoot, Target.Field.Offset);
    }
    internal void TailPaddedBase()
    {
        var parent = new ModelType { Index = 20, Name = "TailPaddedBase", Flags = 1, Assembly = Data.Owner.Assembly,
            BaseType = Data.Owner.BaseType, Sizes = new RawTypeSizes(24, 24, 0, 0) };
        parent.Sig = Data.Model.Sigs.TypeDef(parent);
        TypeSig integer = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        parent.Fields = [new FieldDef { Index = 40, Name = "Count", DeclaringType = parent, Offset = 16, Type = integer, Attrs = 6 }];
        Data.Owner.BaseType = parent.Sig; Data.Owner.Fields[0].Type = integer; Data.Owner.Fields[0].Offset = 20;
    }
    internal void ScalarSiblings()
    {
        Data.Owner.Fields[2].Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        Data.Owner.Fields[3].Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8); Record();
        for (int index = 2; index < 4; index++)
        {
            FieldDef field = Data.Owner.Fields[index];
            var target = new HField { Object = Root, DeclaringType = Root.Type, Field = field, Type = field.Type };
            var source = new HArg(index) { Type = field.Type };
            ulong address = 0x1010UL + (ulong)(index - 1) * 4;
            var store = new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = address,
                In = [At(NativeRoot, field.Offset), new Node { Op = Op.Param, Type = index == 2 ? VT.I32 : VT.I64 }] };
            var assignment = new HAssign(target, source) { Address = address };
            Block.Nodes.Insert(Block.Nodes.IndexOf(Call), store); Hir.Statements.Add(assignment);
            Witness = ManagedParametricReferenceStoreBarrierProof.Record(store, assignment, source, Root, Root, NativeRoot, 0,
                new LayoutCalculator(Data.Model) { ReferenceParameters = [Data.Generic] }, Data.Model.Sigs,
                [Block, Other], null, Witness);
        }
        Call.Addr = 0x101c;
    }
}

internal sealed class ParametricReferenceNativeFixture
{
    internal readonly ParametricReferenceMetadata Data;
    internal readonly string Fragment, FragmentSha;
    internal readonly MethodDef Caller;
    internal readonly ProgramAnalysis Analysis;
    internal readonly Function Function;
    internal ParametricReferenceNativeFixture(bool callback, bool proved = true, bool wrongSlot = false)
    {
        ulong start = callback ? 0x3389880UL : 0x3389870UL;
        Fragment = callback ? "150c01f8e10315aa9c8fae97" : "168c01f8e10316aaa08fae97";
        FragmentSha = callback ? "685c6ebffdb4f956d31415002bda310d6547913fc9060ca9092378fc8a4a3fb6" :
            "ab0dd847d7f820527de6014bc70bc0ac14f91ccd736dfa9010902d04e46f9bf8";
        // Prefix supplies typed arguments; the original three instructions are unchanged.
        byte[] memory = new byte[24];
        BinaryPrimitives.WriteUInt32LittleEndian(memory, callback ? 0xAA0103F5u : 0xAA0103F6u);
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(4), 0xD503201Fu);
        Convert.FromHexString(Fragment).CopyTo(memory, 8);
        if (wrongSlot) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(12), 0x91002000u); // add x0,x0,#8
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(20), 0xD65F03C0u);
        var image = new ClosedAggregateCopyImage(memory, start - 8); Data = new(image);
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "original proved mark-only helper")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Data.Model, helpers);
        Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Data.Owner, Flags = 6,
            ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Name = "source", Type = callback ? Data.Callback : Data.Text }] };
        Data.Model.Methods = [Caller]; Data.Owner.Methods = [Caller];
        var lifter = new A64Lifter(new Context(image)); Function = lifter.Lift(image.MemoryStart);
        if (lifter.UnsupportedCounts.Count != 0 || Function.Problems.Count != 0)
            throw new InvalidOperationException("original parametric store fragment did not lift");
        foreach (Node ret in Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [];
        ParkedAddresses.Canonicalize(Function); DeadCode.Run(Function);
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
    private sealed class Context(NativeImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == HirFixture.Barrier;
        public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => target == HirFixture.Barrier ? new CallShape
        { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4], Returns = CallReturn.Void,
            Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } : null;
        public CallReturn ReturnOf(ulong target) => CallReturn.Void;
    }
}
