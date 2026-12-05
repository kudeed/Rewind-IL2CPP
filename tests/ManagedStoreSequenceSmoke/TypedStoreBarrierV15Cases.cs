using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using MType = Rewind.Model.TypeDef;
using MMethod = Rewind.Model.MethodDef;
using StaticPath = Rewind.Analysis.Recover.MetadataStaticStoreBarrierProof.Path;

internal static class TypedStoreBarrierV15Cases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        var copy = new ByRefCopy();
        var proof = copy.Record();
        Check(proof != null && copy.Match(proof), "closed generic static value copied completely to original managed byref");
        void RejectCopy(string label, Action<ByRefCopy> change)
        {
            var f = new ByRefCopy(); var p = f.Record(); Check(p != null && f.Match(p), label + ": baseline");
            change(f); Check(!f.Match(p!), label); _negative++;
        }
        RejectCopy("native pointer is not managed byref", f => f.Pointer.Type = f.Data.Model.Sigs.Pointer(f.Data.AwaiterType));
        RejectCopy("different original argument", f => f.Pointer.Index = 1);
        RejectCopy("lost original parameter registration", f => f.Function.Params.Clear());
        RejectCopy("only one physical word retained", f => f.Block.Nodes.Remove(f.Stores[0]));
        RejectCopy("wrong destination word", f => f.Stores[1].In[0] = f.At(f.Destination, 16));
        RejectCopy("scalar slot does not witness reference", f => f.Call.In[0] = f.At(f.Destination, 8));
        RejectCopy("foreign source metadata path", f => f.PathValid = false);
        RejectCopy("narrowed source word", f => f.Loads[1].Type = VT.I32);
        RejectCopy("annotated native memory semantics", f => f.Loads[0].Aux = "volatile");
        RejectCopy("incomplete physical copy", f => f.Stores[1].In[1] = f.Constant(0));
        RejectCopy("unknown effect between source read and copy", f => f.Block.Nodes.Insert(
            f.Block.Nodes.IndexOf(f.Stores[0]), new Node { Op = Op.Call, Block = f.Block, Aux = new CallInfo { Target = 123 } }));
        RejectCopy("unknown effect after copy", f => f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Call),
            new Node { Op = Op.Load, Type = VT.I64, Block = f.Block, In = [f.Destination] }));
        RejectCopy("changed typed value source", f => f.Assignment.Value = new HTypeExpr(HTypeOp.Default, f.Data.AwaiterType, null)
            { Type = f.Data.AwaiterType });
        RejectCopy("changed generic argument invalidates layout", f => ((GenericInstSig)f.Data.AwaiterType).Arguments[0] = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object));
        RejectCopy("changed nested field invalidates cached layout", f => f.Data.Task.Fields[0].Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        RejectCopy("native return lane used", f => f.Project(CallResult.IntReturn2));
        RejectCopy("nonvoid tail cannot disappear", f => f.Call.Op = Op.TailCall);
        RejectCopy("extra managed effect remains", f => f.Hir.Statements.Add(new HEval(new HOpaque("effect"))));
        var doubleCopy = new ByRefCopy(twoReferences: true);
        var doubleProof = doubleCopy.Record();
        Check(doubleProof != null && doubleCopy.Match(doubleProof), "original handle shape has two reference slots in one 16-byte copy");
        var bounds = new WideArray();
        Check(bounds.Match(), "unsigned original length guard proves full Int64 reference-array index");
        var nullablePhi = new WideArray();
        var declaredIndex = new HVar { Type = nullablePhi.Long };
        nullablePhi.Target.Index = new HLocal(declaredIndex); // DeclarePhis: declared IL type, null expression annotation.
        Check(nullablePhi.Match(declaredIndex), "declared Int64 local accepts absent expression annotation");
        nullablePhi.Target.Index.Type = nullablePhi.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        Check(!nullablePhi.Match(declaredIndex), "conflicting local annotation cannot replace the declared Int64 type"); _negative++;
        var loopPhi = new WideArray(loopPhi: true);
        HLocal declaredPhi = loopPhi.ObserveDeclaredLoopPhi();
        Check(loopPhi.Guard.Phis.Contains(loopPhi.Index) && !loopPhi.Guard.Nodes.Contains(loopPhi.Index) &&
            declaredPhi is { Type: null, Variable.Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 } },
            "real DeclarePhis creates a null annotation with an Int64 IL local declaration");
        Check(ManagedWideArrayStoreBarrierProof.StableType(declaredPhi) == loopPhi.Long,
            "actual DeclarePhis output keeps its declared index type in the array proof");
        HMethod loopBody = loopPhi.Build(); _graphs++;
        Check(loopBody.Problems.Count == 0, "nullable loop phi real HirBuilder: " + string.Join("; ", loopBody.Problems));
        Check(loopBody.Notes.Any(n => n.Contains("original unsigned Int64 bounds guard")),
            "actual loop phi retains same-array unsigned proof and removes its redundant barrier");
        void RejectArray(string label, Action<WideArray> change)
        {
            var f = new WideArray(); Check(f.Match(), label + ": baseline"); change(f);
            Check(!f.Match(), label); _negative++;
        }
        RejectArray("signed upper bound does not exclude negative Int64", f => f.Condition.Op = Op.CmpLtS);
        RejectArray("low-word bound does not prove Int64", f => f.Condition.In[0] = new Node
            { Op = Op.Trunc, Type = VT.I32, In = [f.Index] });
        RejectArray("different array length is not this array bound", f => f.Length.In[0] = f.At(new Node { Op = Op.Param, Type = VT.I64 }, 24));
        RejectArray("wrong metadata header offset", f => f.Length.In[0] = f.At(f.Array, 16));
        RejectArray("failed guard rejoining store is a bypass", f => { f.Rejected.Succs.Add(f.StoreBlock); f.StoreBlock.Preds.Add(f.Rejected); });
        RejectArray("raw native address mismatch", f => f.Call.In[0] = f.At(f.Store.In[0], 8));
        RejectArray("changed managed index identity", f => f.Target.Index = new HArg(3) { Type = f.Long });
        RejectArray("coerced index local is not Int64", f => f.Target.Index = new HLocal(new HVar
            { Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I4) }) { Type = f.Long });
        RejectArray("address-taken array index is not stable", f => f.Target.Index = new HLocal(new HVar
            { Type = f.Long, AddressTaken = true }) { Type = f.Long });
        RejectArray("unretained managed guard is not evidence", f => f.GuardRetained = false);
        RejectArray("semantic binding changed", f => f.Bound = false);
        RejectArray("narrow native store", f => f.Store.In[1].Type = VT.I32);
        RejectArray("unknown native helper semantics", f => ((CallInfo)f.Call.Aux!).Intrinsic = "unknown");
        RejectArray("intervening native read", f => f.StoreBlock.Nodes.Insert(f.StoreBlock.Nodes.IndexOf(f.Call),
            new Node { Op = Op.Load, Type = VT.I64, Block = f.StoreBlock, In = [f.Array] }));
        RejectArray("live secondary return", f => f.Project(CallResult.IntReturn2));
        RejectArray("unconstrained generic array remains outside scope", f =>
        { var generic = new GenericParamSig(new Rewind.Model.GenericParam { Name = "T", Position = 0 });
          f.Target.Array.Type = f.Data.Model.Sigs.SzArray(generic); f.Target.Type = generic; });

        // The original 10AF path is the two-reference field-copy case before StructFolding.
        foreach (bool twoReferences in new[] { true })
        foreach (bool sourceNull in new[] { false, true })
        {
            var f = new ByRefCopy(twoReferences: twoReferences); HMethod body = f.Build(); _graphs++;
            Check(body.Problems.Count == 0, "byref copy real HirBuilder: " + string.Join("; ", body.Problems));
            Check(body.Notes.Any(n => n.Contains("managed byref aggregate copy barrier")), "new byref proof was selected");
            RunByRef(f, body, sourceNull);
        }
        var arrayFixture = new WideArray(); HMethod arrayBody = arrayFixture.Build(); _graphs++;
        Check(arrayBody.Problems.Count == 0, "wide array real HirBuilder: " + string.Join("; ", arrayBody.Problems));
        Check(arrayBody.Notes.Any(n => n.Contains("original unsigned Int64 bounds guard")), "new guarded array proof was selected");
        RunArray(arrayFixture, arrayBody);
        foreach (bool byref in new[] { false, true })
        {
            HMethod body = byref ? new ByRefCopy(proved: false).Build() : new WideArray(proved: false).Build(); _graphs++;
            Check(body.Problems.Any(p => p.Contains("WriteBarrier")), "uncertified runtime helper remains opaque");
        }
        Console.WriteLine($"TYPED_STORE_BARRIER_V15_SMOKE_PASS checks={_checks} negative={_negative} hir_graphs={_graphs} runtime={_runtime}");
    }

    private static Helpers Helpers(bool proved)
    {
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "separately certified mark-only test helper")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        return helpers;
    }

    private sealed class ByRefCopy
    {
        internal readonly ClosedAggregateCopyMetadata Data;
        internal readonly bool TwoReferences;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
        internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x2000 };
        internal readonly HBlock Hir = new();
        internal readonly MType Owner;
        internal readonly FieldDef Field;
        internal readonly MMethod Caller;
        internal readonly Node Destination, Root, Statics, Call;
        internal readonly Node[] Loads, Stores;
        internal readonly HArg Pointer;
        internal readonly HField Source;
        internal readonly HAssign Assignment;
        internal readonly HashSet<Node> Used = [];
        internal bool PathValid = true;
        internal ByRefCopy(bool proved = true, bool twoReferences = false)
        {
            TwoReferences = twoReferences; Data = new ClosedAggregateCopyMetadata(twoReferences);
            if (twoReferences) Data.Task.Fields = Data.Task.Fields.Take(2).ToArray();
            Owner = new MType { Index = 6, Name = "StaticSource", Namespace = "ClosedCopyFixture", Flags = 1,
                Assembly = Data.Task.Assembly };
            Owner.Sig = Data.Model.Sigs.TypeDef(Owner);
            Field = new FieldDef { Index = 10, Name = "Value", DeclaringType = Owner,
                Type = Data.AwaiterType, Attrs = FieldDef.Static | 6, Offset = 8 };
            Owner.Fields = [new FieldDef { Index = 11, Name = "Address", DeclaringType = Owner,
                Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.String), Attrs = FieldDef.Static | 6, Offset = 0 }, Field];
            TypeSig byref = Data.Model.Sigs.ByRef(Data.AwaiterType);
            Caller = new MMethod { Index = 0, Name = "Run", DeclaringType = Owner, Flags = MMethod.Static | 6,
                ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean),
                Parameters = [new ParamDef { Position = 0, Name = "destination", Type = byref }] };
            Owner.Methods = [Caller]; Data.Model.Methods = [Caller];
            Data.Model.Types = [.. Data.Model.Types, Owner]; Data.Model.Fields = [.. Data.Model.Fields, .. Owner.Fields];
            ((Dictionary<string, MType>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Data.Model)!).Add(Owner.ReflectionName, Owner);
            Analysis = new ProgramAnalysis(Data.Model, Helpers(proved));
            Analysis.Defaults.Slots[0x8000] = Owner; Function.Blocks.Add(Block);
            Destination = Function.NewNode(Op.Param, VT.I64, null); Destination.Imm = 0; Function.Params[0] = Destination;
            Root = Add(Op.SlotValue, VT.I64); Root.Imm = 0x8000;
            Statics = Add(Op.Load, VT.I64, At(Root, Analysis.Klass.StaticFields));
            Loads = [Add(Op.Load, VT.I64, At(Statics, 8)), Add(Op.Load, VT.I64, At(Statics, 16))];
            Stores = [Add(Op.Store, VT.None, Destination, Loads[0]), Add(Op.Store, VT.None, At(Destination, 8), Loads[1])];
            Call = Add(Op.Call, VT.None, Destination); Call.Aux = new CallInfo
                { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node success = Add(Op.Const, VT.I32); success.Imm = 1; Add(Op.Return, VT.None, success);
            Pointer = new HArg(0) { Type = byref };
            Source = new HField { Field = Field, DeclaringType = Owner.Sig, Type = Data.AwaiterType };
            Assignment = new HAssign(new HDeref(Pointer) { Type = Data.AwaiterType }, Source) { Address = Stores[^1].Addr };
            Hir.Statements.Add(Assignment);
        }
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
        private Node Add(Op op, VT type, params Node[] input)
        { Node n = Function.NewNode(op, type, Block, input); n.Addr = 0x1000 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(n); return n; }
        private StaticPath? Path(Node address)
        {
            if (!PathValid || !ManagedArrayAggregateStoreBarrierProof.Terms(address, null, out long offset, out var terms) ||
                terms.Length != 1 || !ReferenceEquals(terms[0].Node, Statics) || terms[0].Scale != 1) return null;
            return new StaticPath(Root, MetadataStaticStoreBarrierProof.Capture(Root), "TypeInfo:" + Owner.Sig.Key,
                [new(Statics, MetadataStaticStoreBarrierProof.Capture(Statics), Analysis.Klass.StaticFields, "Il2CppClass.static_fields", Owner.Sig.Key)],
                Owner.Sig, (int)offset);
        }
        internal ManagedByRefAggregateCopyBarrierProof.Witness? Record() =>
            ManagedByRefAggregateCopyBarrierProof.Record(Function, Hir, Assignment, Source, null, Destination, Stores,
                Caller, Analysis.Abi.For(Caller, [], []), Analysis.Layouts, Data.Model.Sigs, Path, () => true);
        internal bool Match(ManagedByRefAggregateCopyBarrierProof.Witness p) =>
            ManagedByRefAggregateCopyBarrierProof.CanElide(p, Call, Call.In[0], Hir, false, Used.Contains, Path);
        internal void Project(int lane)
        { Node n = Add(Op.Proj, VT.I64, Call); n.Imm = lane; Used.Add(n); }
        internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
            Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
    }

    private sealed class WideArray
    {
        internal readonly ClosedAggregateCopyMetadata Data = new(false);
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
        internal readonly Block Guard = new() { Id = 0, Start = 0x1000 }, StoreBlock = new() { Id = 1, Start = 0x1100 },
            Rejected = new() { Id = 2, Start = 0x1200 };
        internal readonly HBlock Hir = new();
        internal readonly MMethod Caller;
        internal readonly TypeSig Long;
        internal readonly Node Array, Index, Length, Condition, Store, Call;
        internal readonly HElement Target;
        internal readonly HAssign Assignment;
        internal readonly HashSet<Node> Used = [];
        internal bool Bound = true, GuardRetained = true;
        internal WideArray(bool proved = true, bool loopPhi = false)
        {
            TypeSig obj = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object), array = Data.Model.Sigs.SzArray(obj);
            Long = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            Caller = new MMethod { Index = 0, Name = "Run", DeclaringType = Data.State, Flags = MMethod.Static | 6,
                ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [
                    new ParamDef { Position = 0, Name = "array", Type = array },
                    new ParamDef { Position = 1, Name = "index", Type = Long },
                    new ParamDef { Position = 2, Name = "value", Type = obj }] };
            Data.Model.Methods = [Caller]; Data.State.Methods = [Caller];
            Analysis = new ProgramAnalysis(Data.Model, Helpers(proved));
            if (loopPhi)
            {
                var entry = new Block { Id = 0, Start = 0x1000 };
                Guard.Id = 1; Guard.Start = 0x1040; StoreBlock.Id = 2; Rejected.Id = 3;
                Function.Blocks.Add(entry); entry.Succs.Add(Guard); Guard.Preds.Add(entry);
                Add(entry, Op.Jump, VT.None);
            }
            Function.Blocks.AddRange([Guard, StoreBlock, Rejected]);
            Guard.Succs.AddRange([StoreBlock, Rejected]); StoreBlock.Preds.Add(Guard); Rejected.Preds.Add(Guard);
            Array = Param(0); Index = loopPhi ? Function.NewNode(Op.Phi, VT.I64, Guard) : Param(1); Node value = Param(2);
            if (loopPhi) Guard.Phis.Add(Index);
            Length = Add(Guard, Op.Load, VT.I64, At(Array, 24));
            Condition = Add(Guard, Op.CmpLtU, VT.I1, Index, Length); Add(Guard, Op.Branch, VT.None, Condition);
            var scaled = new Node { Op = Op.Shl, Type = VT.I64, In = [Index, Constant(3)] };
            var address = new Node { Op = Op.Add, Type = VT.I64, In = [At(Array, 32), scaled] };
            Store = Add(StoreBlock, Op.Store, VT.None, address, value);
            Call = Add(StoreBlock, Op.Call, VT.None, address); Call.Aux = new CallInfo
                { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
            if (loopPhi)
            {
                Node next = Add(StoreBlock, Op.Add, VT.I64, Index, Constant(1));
                Index.In = [Constant(0), next];
                StoreBlock.Succs.Add(Guard); Guard.Preds.Add(StoreBlock);
                Add(StoreBlock, Op.Jump, VT.None);
            }
            else Add(StoreBlock, Op.Return, VT.None);
            Add(Rejected, Op.Return, VT.None);
            Target = new HElement { Array = new HArg(0) { Type = array }, Index = new HArg(1) { Type = Long }, Type = obj };
            Assignment = new HAssign(Target, new HArg(2) { Type = obj }) { Address = Store.Addr }; Hir.Statements.Add(Assignment);
        }
        internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
        internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
        private Node Param(int position)
        { Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = position; Function.Params[position] = n; return n; }
        private Node Add(Block block, Op op, VT type, params Node[] input)
        { Node n = Function.NewNode(op, type, block, input); n.Addr = block.Start + (ulong)block.Nodes.Count * 4; block.Nodes.Add(n); return n; }
        internal bool Match(HVar? declaredIndex = null) => ManagedWideArrayStoreBarrierProof.CanElide(Function, new Cfg(Function), Store, Call, Call.In[0],
            Hir, Assignment, Array, Index, true, Used.Contains,
            () => Bound && (declaredIndex == null
                ? Target.Index is HArg { Index: 1, Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 } }
                : Target.Index is HLocal local && ReferenceEquals(local.Variable, declaredIndex)),
            (_, _, _) => GuardRetained);
        internal void Project(int lane)
        { Node n = Add(StoreBlock, Op.Proj, VT.I64, Call); n.Imm = lane; Used.Add(n); }
        private HirBuilder NewBuilder() => new(Analysis, new LiftedMethod { Method = Caller,
            Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() });
        internal HLocal ObserveDeclaredLoopPhi()
        {
            var builder = NewBuilder();
            typeof(HirBuilder).GetMethod("BindParameters", Private)!.Invoke(builder, null);
            typeof(HirBuilder).GetMethod("DeclarePhis", Private)!.Invoke(builder, [Guard]);
            var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Private)!.GetValue(builder)!;
            return (HLocal)((SVal)semantics[Index]).Expr;
        }
        internal HMethod Build() => NewBuilder().Build();
    }

    private static (AssemblyDefinition Assembly, AssemblyEmitter Emitter, Dictionary<MType, TypeDefinition> Types)
        Emission(ClosedAggregateCopyMetadata data, MType? staticOwner = null)
    {
        string name = "TypedStoreV15_" + Guid.NewGuid().ToString("N");
        var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        var module = assembly.MainModule; var emitter = new AssemblyEmitter(data.Model);
        var types = (Dictionary<MType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        var generics = (Dictionary<Rewind.Model.GenericParam, GenericParameter>)typeof(AssemblyEmitter).GetField("_genericParams", Private)!.GetValue(emitter)!;
        var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (MType model in data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(model, core.MainModule.GetType(model.ReflectionName)!);
        MType[] definitions = staticOwner == null ? [data.Task, data.Awaiter, data.State] : [data.Task, data.Awaiter, data.State, staticOwner];
        foreach (MType definition in definitions)
        {
            var type = new TypeDefinition("ClosedCopyFixture", definition.Name, Mono.Cecil.TypeAttributes.Public |
                (definition.IsValueType ? Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout : 0),
                module.ImportReference(definition.IsValueType ? typeof(ValueType) : typeof(object)));
            module.Types.Add(type); types.Add(definition, type);
            foreach (Rewind.Model.GenericParam parameter in definition.GenericParameters)
            { var g = new GenericParameter(parameter.Name, type); type.GenericParameters.Add(g); generics.Add(parameter, g); }
        }
        foreach (MType definition in definitions)
            foreach (FieldDef field in definition.Fields)
            {
                var f = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public |
                    (field.IsStatic ? Mono.Cecil.FieldAttributes.Static : 0), emitter.Import(module, field.Type));
                types[definition].Fields.Add(f); fields.Add(field, f);
            }
        return (assembly, emitter, types);
    }

    private static MethodDefinition Emit(AssemblyDefinition assembly, AssemblyEmitter emitter, TypeDefinition owner,
        Il2CppModel model, MMethod method, HMethod body)
    {
        var module = assembly.MainModule;
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            emitter.Import(module, method.ReturnType)); owner.Methods.Add(run);
        foreach (ParamDef p in method.Parameters)
            run.Parameters.Add(new ParameterDefinition(p.Name, Mono.Cecil.ParameterAttributes.None, emitter.Import(module, p.Type)));
        ((Dictionary<MMethod, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(method, run);
        Check(new BodyEmitter(emitter, model).Emit(method, body) == null, "captured HIR emits valid typed store body");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"), "no gap placeholder in accepted fixture");
        return run;
    }

    private static void RunByRef(ByRefCopy f, HMethod body, bool useNull)
    {
        var output = Emission(f.Data, f.Owner); using var assembly = output.Assembly;
        var run = Emit(assembly, output.Emitter, output.Types[f.Owner], f.Data.Model, f.Caller, body);
        Check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Stobj) ||
            run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stfld) == 2,
            "complete closed value write remains whole or as its two original reference fields");
        using var stream = new MemoryStream(); assembly.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type owner = loaded.GetType("ClosedCopyFixture.StaticSource", true)!;
        Type resultType = f.TwoReferences ? typeof(object) : typeof(bool);
        Type awaiterType = loaded.GetType("ClosedCopyFixture.Awaiter`1", true)!.MakeGenericType(resultType);
        Type taskType = loaded.GetType("ClosedCopyFixture.Task`1", true)!.MakeGenericType(resultType);
        object awaiter = Activator.CreateInstance(awaiterType)!, task = Activator.CreateInstance(taskType)!;
        object? source = useNull ? null : new object();
        object? result = f.TwoReferences ? (useNull ? null : new object()) : !useNull;
        taskType.GetField("Source")!.SetValue(task, source); taskType.GetField("Result")!.SetValue(task, result);
        if (!f.TwoReferences) taskType.GetField("Token")!.SetValue(task, (short)-1234);
        awaiterType.GetField("Task")!.SetValue(awaiter, task);
        owner.GetField("Value")!.SetValue(null, awaiter); owner.GetField("Address")!.SetValue(null, "unchanged");
        object?[] args = [Activator.CreateInstance(awaiterType)!];
        Check(owner.GetMethod("Run")!.Invoke(null, args) is true, "true return survives copy barrier removal");
        object copied = awaiterType.GetField("Task")!.GetValue(args[0])!;
        Check(ReferenceEquals(taskType.GetField("Source")!.GetValue(copied), source), "out-copy retains original reference identity/null");
        Check(f.TwoReferences ? ReferenceEquals(taskType.GetField("Result")!.GetValue(copied), result) :
            Equals(taskType.GetField("Result")!.GetValue(copied), result), "out-copy retains second reference or scalar result");
        if (!f.TwoReferences) Check((short)taskType.GetField("Token")!.GetValue(copied)! == -1234, "out-copy retains scalar token");
        Check((string)owner.GetField("Address")!.GetValue(null)! == "unchanged", "neighboring static source remains unchanged");
        _runtime++;
    }

    private static void RunArray(WideArray f, HMethod body)
    {
        var output = Emission(f.Data); using var assembly = output.Assembly;
        Emit(assembly, output.Emitter, output.Types[f.Data.State], f.Data.Model, f.Caller, body);
        using var stream = new MemoryStream(); assembly.Write(stream);
        MethodInfo run = System.Reflection.Assembly.Load(stream.ToArray()).GetType("ClosedCopyFixture.State", true)!.GetMethod("Run")!;
        foreach (long index in new[] { 0L, 1L, 2L, -1L, (1L << 32) + 1, long.MinValue, long.MaxValue })
        {
            object original = new(), value = new(); object[] array = [original, original];
            run.Invoke(null, [array, index, value]);
            for (int i = 0; i < 2; i++) Check(ReferenceEquals(array[i], index == i ? value : original), "64-bit unsigned guard prevents wrapped index write");
            _runtime++;
        }
    }
}
