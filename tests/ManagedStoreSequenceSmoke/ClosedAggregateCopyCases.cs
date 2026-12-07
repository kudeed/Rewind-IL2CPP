using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using Lane = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Lane;

internal static class ClosedAggregateCopyCases
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool condition, string label)
    { if (!condition) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(string label, ClosedAggregateCopyProofFixture f)
        {
            Node[] native = f.Block.Nodes.ToArray(); HStmt[] statements = f.Hir.Statements.ToArray();
            Check(f.Match(), label);
            Check(native.SequenceEqual(f.Block.Nodes) && statements.SequenceEqual(f.Hir.Statements),
                label + " only observes retained writes");
            _positive++;
        }
        void Reject(string label, Action<ClosedAggregateCopyProofFixture> change, bool rebuild = false)
        {
            var f = new ClosedAggregateCopyProofFixture(); change(f); if (rebuild) f.Rebuild();
            Check(!f.Match(), label); _negative++;
        }
        Accept("closed bool aggregate has reference plus two scalar leaves", new(false));
        Accept("closed object aggregate supports high lane before low Q lanes", new(true));
        Accept("32-byte four-lane pair copy retains all scalar and reference leaves", new(true, wideCopy: true));
        var whole32 = new ClosedAggregateCopyProofFixture(true, wideCopy: true); whole32.UseWholeAssignment();
        Accept("32-byte existing whole typed pair copy", whole32);
        var mirrorLeaves = new ClosedAggregateCopyProofFixture(true, wideCopy: true);
        mirrorLeaves.AddAdjacentFrameMirror();
        Accept("complete adjacent frame mirror preserves all leaf stores", mirrorLeaves);
        var mirrorWhole = new ClosedAggregateCopyProofFixture(true, wideCopy: true);
        mirrorWhole.AddAdjacentFrameMirror(); mirrorWhole.UseWholeAssignment(originalMembersOnly: true);
        Accept("existing whole copy tolerates its exact adjacent frame mirror", mirrorWhole);
        void RejectMirror(string label, Action<ClosedAggregateCopyProofFixture, Node[]> change, bool recapture = false)
        {
            var fixture = new ClosedAggregateCopyProofFixture(true, wideCopy: true);
            Node[] mirrors = fixture.AddAdjacentFrameMirror();
            change(fixture, mirrors);
            if (recapture) fixture.Rebuild();
            Check(!fixture.Match(), label); _negative++;
        }
        RejectMirror("mirror cannot reuse another loaded lane", (f, m) => m[0].In[1] = f.Loads[1], true);
        RejectMirror("mirror cannot overlap the source frame", (f, m) =>
        { for (int i = 0; i < m.Length; i++) m[i].In[0] = f.At(f.Stack, f.SourceOffset + i * 8); }, true);
        RejectMirror("mirror cannot write the receiver instead of the frame", (f, m) =>
            m[0].In[0] = f.At(f.Receiver, f.SourceOffset + 32), true);
        RejectMirror("partial frame mirror cannot hide an extra store", (f, m) =>
            f.Block.Nodes.Remove(m[0]), true);
        RejectMirror("frame mirror cannot cross a destination write", (f, m) =>
        { f.Block.Nodes.Remove(m[0]); f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Stores[f.LaneOrder[0]]) + 1, m[0]); }, true);
        RejectMirror("frame mirror cannot authorize a different effect", (f, m) =>
            f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Stores[f.LaneOrder[0]]),
                new Node { Op = Op.Call, Block = f.Block, Aux = new CallInfo { Target = 0x1234 } }), true);
        RejectMirror("captured mirror address is immutable", (f, m) =>
            m[0].In[0] = f.At(f.Stack, f.SourceOffset + 40));
        RejectMirror("captured mirror cannot become dead", (f, m) => m[0].Dead = true);
        RejectMirror("frame mirror cannot extend into nonnegative frame storage", (f, m) =>
        {
            f.SourceOffset = -56;
            for (int i = 0; i < m.Length; i++)
            {
                f.Loads[i].In[0] = f.At(f.Stack, f.SourceOffset + i * 8);
                m[i].In[0] = f.At(f.Stack, f.SourceOffset + 32 + i * 8);
            }
        }, true);
        RejectMirror("a fifth mirror store cannot enlarge the captured effect set", (f, m) =>
            f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Stores[f.LaneOrder[0]]),
                new Node { Op = Op.Store, Block = f.Block, In = [m[0].In[0], m[0].In[1]] }), true);
        RejectMirror("captured mirror cannot be removed", (f, m) => f.Block.Nodes.Remove(m[0]));
        RejectMirror("captured mirror value identity is immutable", (f, m) => m[0].In[1] = f.Loads[1]);
        RejectMirror("captured mirror order is immutable", (f, m) =>
        { f.Block.Nodes.Remove(m[0]); f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(m[2]), m[0]); });
        var partial32 = new ClosedAggregateCopyProofFixture(true, wideCopy: true); partial32.Stores[3].Dead = true; partial32.Rebuild();
        Check(!partial32.Match(), "fourth native lane cannot be absent"); _negative++;
        var otherSlot = new ClosedAggregateCopyProofFixture(true);
        otherSlot.Call.In[0] = otherSlot.At(otherSlot.Receiver, 40);
        Accept("second exact GC slot in same complete copy", otherSlot);
        var tail = new ClosedAggregateCopyProofFixture(); tail.Call.Op = Op.TailCall;
        Accept("void tail consumes the same full copy", tail);
        Reject("wrong width", f => f.Loads[0].Type = VT.I32, true);
        Reject("different stack root", f => f.Loads[0].In[0] = f.At(new Node { Op = Op.Param, Type = VT.I64 }, -32), true);
        Reject("partial copy", f => f.Stores[1].Dead = true, true);
        Reject("overlapping destination lanes", f => f.Stores[1].In[0] = f.Stores[0].In[0], true);
        Reject("source and destination offsets disagree", f => f.Loads[1].In[0] = f.At(f.Stack, -16), true);
        Reject("unknown source", f => f.Loads[0].Op = Op.Undef, true);
        Reject("native load after first store", f => { f.Block.Nodes.Remove(f.Loads[1]); f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Stores[0]) + 1, f.Loads[1]); });
        Reject("intervening native load", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.Stack] }));
        Reject("intervening native store", f => f.Insert(new Node { Op = Op.Store, In = [f.Stack, f.Constant(0)] }));
        Reject("intervening effect call", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x1234 } }));
        Reject("extra HIR evaluation", f => f.Hir.Statements.Add(new HEval(new HOpaque("extra"))));
        Reject("last retained write replaced", f => f.Hir.Statements[^1] = new HEval(new HOpaque("changed")));
        Reject("retained field producer changed", f => f.Assignments[0].Value = new HConst(0, f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8)));
        Reject("declared source local cannot be retagged", f => f.Source.Variable.Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("source annotation cannot override declaration", f => f.Source.Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object));
        Reject("addressable source required", f => f.Source.Variable.AddressTaken = false);
        Reject("generic definition is not a closed value", f => f.Target.Type = f.Data.Awaiter.Sig);
        Reject("generic field annotation must name exact instance", f => ((HField)f.Assignments[0].Target).DeclaringType = f.Data.Task.Sig);
        Reject("different constructed generic arguments", f => ((HField)f.Assignments[0].Target).DeclaringType =
            f.Data.Model.Sigs.GenericInst(f.Data.Task, [f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object)]));
        Reject("generic argument arity", f => f.Data.Task.GenericParameters = [.. f.Data.Task.GenericParameters, new Rewind.Model.GenericParam { Index = 22, Position = 1 }]);
        Reject("nested open generic argument", f => f.Target.Type = f.Data.Model.Sigs.GenericInst(f.Data.Awaiter, [f.Data.Task.Sig]));
        Reject("explicit nested layout", f => f.Data.Task.Flags = (f.Data.Task.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout);
        Reject("target metadata field must belong to exact owner", f => f.Target.Field.DeclaringType = f.Data.Awaiter);
        Reject("target field cannot become static", f => f.Target.Field.Attrs |= 0x10);
        Reject("wrong receiver annotation", f => f.Owner.Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object));
        Reject("scalar slot is not a barrier target", f => f.Call.In[0] = f.At(f.Receiver, 40));
        Reject("other owner address", f => f.Call.In[0] = f.At(new Node { Op = Op.Param, Type = VT.I64 }, 32));
        Reject("second call argument", f => f.Call.In = [f.Call.In[0], f.Constant(0)]);
        Reject("indirect call", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("intrinsic call", f => ((CallInfo)f.Call.Aux!).Intrinsic = "atomic");
        Reject("noreturn call", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        Reject("nonvoid direct call", f => f.Call.Type = VT.I64);
        Reject("nonvoid managed tail", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane1 })
            Reject("live physical result " + lane, f => f.Projection(lane, false));
        Reject("live return projection in other block", f => f.Projection(CallResult.IntReturn2, true));

        foreach (bool referenceResult in new[] { false, true })
        {
            var whole = new ClosedAggregateCopyProofFixture(referenceResult); whole.UseWholeAssignment();
            Accept("existing whole typed copy " + referenceResult, whole);
        }
        var wholeChanged = new ClosedAggregateCopyProofFixture(true); wholeChanged.UseWholeAssignment();
        ((HAssign)wholeChanged.Hir.Statements[0]).Value = new HLocal(new HVar
            { Type = wholeChanged.Data.AwaiterType, AddressTaken = true }) { Type = wholeChanged.Data.AwaiterType };
        Check(!wholeChanged.Match(), "whole copy producer identity is rechecked"); _negative++;
        var wholeEffect = new ClosedAggregateCopyProofFixture(true); wholeEffect.UseWholeAssignment();
        wholeEffect.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x1234 } });
        Check(!wholeEffect.Match(), "whole copy cannot cross an extra native effect"); _negative++;
        var wholeChangedHir = new ClosedAggregateCopyProofFixture(true); wholeChangedHir.UseWholeAssignment();
        wholeChangedHir.Hir.Statements.Add(new HEval(new HOpaque("later")));
        Check(!wholeChangedHir.Match(), "whole copy must remain the exact retained last assignment"); _negative++;
        var wholeIncomplete = new ClosedAggregateCopyProofFixture(true); wholeIncomplete.UseWholeAssignment(omitFirstLoad: true);
        Check(!wholeIncomplete.Match(), "all piece-copy native members are required"); _negative++;
        var genericOwner = new ClosedAggregateCopyProofFixture(true);
        var stateT = new Rewind.Model.GenericParam { Index = 23, Name = "StateT", Position = 0, OwnerType = genericOwner.Data.State };
        genericOwner.Data.State.GenericParameters = [stateT];
        genericOwner.Owner.Type = genericOwner.Data.Model.Sigs.GenericInst(genericOwner.Data.State,
            [genericOwner.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)]);
        genericOwner.Target.DeclaringType = genericOwner.Owner.Type; genericOwner.Rebuild();
        Accept("closed constructed owner is distinct from its open definition", genericOwner);
        genericOwner.Target.DeclaringType = genericOwner.Data.State.Sig;
        Check(!genericOwner.Match(), "open declaration cannot stand in for constructed owner"); _negative++;

        foreach (bool referenceResult in new[] { false, true })
        {
            var actual = new ClosedAggregateCopyNativeFixture(referenceResult);
            byte[] fragment = Convert.FromHexString(actual.Fragment);
            Check(Convert.ToHexString(SHA256.HashData(fragment)).ToLowerInvariant() == actual.FragmentSha,
                "full original native copy fragment SHA");
            int qLoadAt = referenceResult ? 4 : 0, qStoreAt = referenceResult ? 16 : 8;
            Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fragment.AsSpan(qLoadAt)), actual.FragmentStart + (ulong)qLoadAt)
                is { Op: A64Op.Ldr, Vector: true, Size: 16 }, "original Q load decodes at its original PC");
            Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fragment.AsSpan(qStoreAt)), actual.FragmentStart + (ulong)qStoreAt)
                is { Op: A64Op.Str, Vector: true, Size: 16 }, "original Q store decodes at its original PC");
            Check(actual.CopyLoads.Length == actual.Data.Size / 8 && actual.CopyStores.Length == actual.Data.Size / 8 &&
                actual.CopyLoads.All(n => n.Type == VT.I64) && actual.CopyStores.All(n => n.In[1].Op == Op.Load && n.In[1].Type == VT.I64),
                "actual lifter splits Q and X into exact scalar lanes");
            if (referenceResult)
                Check(actual.CopyStores.Select(n => n.Addr).SequenceEqual(new[] { actual.FragmentStart + 12, actual.FragmentStart + 16, actual.FragmentStart + 16 }),
                    "24-byte high store remains before both low Q stores");
            HMethod method = actual.Build(); _graphs++;
            Check(method.Problems.Count == 0, "closed copy consumes proved WB: " + string.Join("; ", method.Problems));
            _runtime += RunEmitted(actual, method); _positive++;
            var noBarrier = new ClosedAggregateCopyNativeFixture(referenceResult, noBarrier: true);
            HMethod ordinary = noBarrier.Build(); _graphs++;
            Check(ordinary.Problems.Count == 0, "no-consumer copy keeps ordinary typed writes");
            Check(!ordinary.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                a.Target is HField field && ReferenceEquals(field.Field, noBarrier.Data.State.Fields[^1]) &&
                a.Value is HTypeExpr { Op: HTypeOp.Default }), "no WB never introduces a whole-value default");
            _runtime += RunEmitted(noBarrier, ordinary); _positive++;
            var unknown = new ClosedAggregateCopyNativeFixture(referenceResult, proved: false); _graphs++;
            Check(unknown.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "unproved helper retains original diagnostic"); _negative++;
            var wrong = new ClosedAggregateCopyNativeFixture(referenceResult, wrongSlot: true); _graphs++;
            Check(wrong.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "real helper outside all GC slots is retained"); _negative++;
        }
        for (int original = 1; original <= 2; original++)
        {
            // Exact saved 8C7/1BE0 instruction fragments, with a controlled closed
            // 32-byte fixture layout. This is not a replay of either full original.
            var actual = new ClosedAggregateCopyNativeFixture(true, mirroredOriginal: original);
            Check(Convert.ToHexString(SHA256.HashData(Convert.FromHexString(actual.Fragment))).ToLowerInvariant() == actual.FragmentSha,
                "original adjacent-frame fragment SHA " + original);
            Node[] mirrors = actual.Function.Blocks.SelectMany(b => b.Nodes).Where(n =>
                n.Op == Op.Store && n.Addr == actual.FragmentStart + 8).ToArray();
            Check(actual.CopyLoads.Length == 4 && actual.CopyStores.Length == 4 && mirrors.Length == 4 &&
                mirrors.All(n => n.In.Length == 2 && actual.CopyLoads.Contains(n.In[1])) &&
                mirrors.Select(n => n.In[1]).Distinct().Count() == 4,
                "actual LDP/STP mirror reuses all four original I64 loads " + original);
            HMethod method = actual.Build(); _graphs++;
            string shown = HirPrinter.Canonical(method);
            Check(method.Problems.Count == 0 && !shown.Contains("__WriteBarrier", StringComparison.Ordinal),
                "closed copy with retained frame mirror " + original + ": " + string.Join("; ", method.Problems) + "\n" + shown);
            _positive++;
            var unknown = new ClosedAggregateCopyNativeFixture(true, proved: false, mirroredOriginal: original); _graphs++;
            Check(unknown.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "mirrored native copy still requires the proved helper " + original); _negative++;
            var wrong = new ClosedAggregateCopyNativeFixture(true, wrongSlot: true, mirroredOriginal: original); _graphs++;
            Check(wrong.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "mirrored native copy retains a scalar-slot barrier " + original); _negative++;
        }
        Console.WriteLine($"MANAGED_CLOSED_AGGREGATE_COPY_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} runtime_cases={_runtime}");
    }

    private static int RunEmitted(ClosedAggregateCopyNativeFixture fixture, HMethod body)
    {
        string name = "ClosedAggregateCopy_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        var genericParameters = (Dictionary<Rewind.Model.GenericParam, GenericParameter>)typeof(AssemblyEmitter).GetField("_genericParams", Private)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType model in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(model, core.MainModule.GetType(model.ReflectionName) ?? throw new InvalidOperationException(model.ReflectionName));
        foreach (ModelType definition in new[] { fixture.Data.Task, fixture.Data.Awaiter, fixture.Data.State })
        {
            var type = new TypeDefinition("ClosedCopyFixture", definition.Name,
                Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
                module.ImportReference(typeof(ValueType)));
            module.Types.Add(type); types.Add(definition, type);
            foreach (Rewind.Model.GenericParam parameter in definition.GenericParameters)
            {
                var emitted = new GenericParameter(parameter.Name, type); type.GenericParameters.Add(emitted);
                genericParameters.Add(parameter, emitted);
            }
        }
        foreach (ModelType definition in new[] { fixture.Data.Task, fixture.Data.Awaiter, fixture.Data.State })
            foreach (FieldDef field in definition.Fields)
            {
                var emitted = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, emitter.Import(module, field.Type));
                types[definition].Fields.Add(emitted); fields.Add(field, emitted);
            }
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Object);
        foreach (ParamDef parameter in fixture.Caller.Parameters)
            run.Parameters.Add(new ParameterDefinition(parameter.Name, Mono.Cecil.ParameterAttributes.None, emitter.Import(module, parameter.Type)));
        types[fixture.Data.State].Methods.Add(run);
        ((Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Caller, body);
        Check(error == null, "emitted closed generic copy: " + error);
        Check(run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stfld) >= 4, "setup and complete retained writes remain");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"), "no replacement marker in proved copy");
        Check(run.Body.Instructions.Any(i => i.Operand is FieldReference f && f.DeclaringType is GenericInstanceType),
            "field references carry actual generic instance owner");
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type state = System.Reflection.Assembly.Load(stream.ToArray()).GetType("ClosedCopyFixture.State", true)!;
        foreach (bool useNull in new[] { false, true })
        {
            object? source = useNull ? null : new object();
            object? result = fixture.ReferenceResult ? (useNull ? null : new object()) : !useNull;
            short token = useNull ? (short)2345 : (short)-1234;
            object instance = Activator.CreateInstance(state)!;
            state.GetField("Pad0")!.SetValue(instance, 0x123456789L);
            Check(ReferenceEquals(state.GetMethod("Run")!.Invoke(instance, [source, result, token]), source), "source reference identity survives full copy");
            object awaiter = state.GetField("Awaiter")!.GetValue(instance)!;
            object task = awaiter.GetType().GetField("Task")!.GetValue(awaiter)!;
            Check(ReferenceEquals(task.GetType().GetField("Source")!.GetValue(task), source), "nested GC source was copied");
            object? observed = task.GetType().GetField("Result")!.GetValue(task);
            Check(fixture.ReferenceResult ? ReferenceEquals(observed, result) : Equals(observed, result), "instantiated result was copied");
            Check((short)task.GetType().GetField("Token")!.GetValue(task)! == token, "signed scalar token was copied");
            Check((long)state.GetField("Pad0")!.GetValue(instance)! == 0x123456789L, "unrelated field retained");
        }
        return 2;
    }
}

internal sealed class ClosedAggregateCopyMetadata
{
    internal readonly Il2CppModel Model;
    internal readonly ModelType State, Awaiter, Task;
    internal readonly TypeSig AwaiterType, TaskType, ResultType;
    internal readonly int Size;
    internal ClosedAggregateCopyMetadata(bool referenceResult, NativeImage? image = null, bool wideCopy = false, bool canonicalObject = false)
    {
        image ??= new ClosedAggregateCopyImage([], 0);
        var metadata = typeof(MetadataFile).GetConstructor(ClosedAggregateCopyCases.Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(ClosedAggregateCopyCases.Private, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        var assembly = new AssemblyModel { Name = "ClosedCopyFixture" };
        State = Define("State", 0); Awaiter = Define("Awaiter`1", 1); Task = Define("Task`1", 2);
        ModelType Define(string name, int index)
        {
            var definition = new ModelType { Index = index, Name = name, Namespace = "ClosedCopyFixture", Assembly = assembly, Flags = 9, IsValueType = true };
            definition.Sig = Model.Sigs.TypeDef(definition); return definition;
        }
        var taskT = new Rewind.Model.GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = Task };
        var awaiterT = new Rewind.Model.GenericParam { Index = 1, Name = "T", Position = 0, OwnerType = Awaiter };
        Task.GenericParameters = [taskT]; Awaiter.GenericParameters = [awaiterT];
        var core = new AssemblyModel { Name = "mscorlib" };
        var objectType = new ModelType { Index = 3, Name = "Object", Namespace = "System", Assembly = core, Flags = 1 };
        objectType.Sig = canonicalObject ? Model.Sigs.Primitive(Il2CppTypeEnum.Object, objectType) : Model.Sigs.TypeDef(objectType);
        TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object), shortType = Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        ResultType = Model.Sigs.Primitive(referenceResult ? Il2CppTypeEnum.Object : Il2CppTypeEnum.Boolean);
        TaskType = Model.Sigs.GenericInst(Task, [ResultType]); AwaiterType = Model.Sigs.GenericInst(Awaiter, [ResultType]);
        Task.Fields = [
            new FieldDef { Index = 6, Name = "Source", DeclaringType = Task, Type = obj, Offset = -1, Attrs = 6 },
            new FieldDef { Index = 7, Name = "Result", DeclaringType = Task, Type = Model.Sigs.GenericParam(taskT), Offset = -1, Attrs = 6 },
            new FieldDef { Index = 8, Name = "Token", DeclaringType = Task, Type = shortType, Offset = -1, Attrs = 6 }];
        if (wideCopy)
        {
            if (!referenceResult) throw new ArgumentException("wide fixture keeps the 24-byte reference prefix");
            Task.Fields = [.. Task.Fields, new FieldDef { Index = 9, Name = "Tail", DeclaringType = Task,
                Type = Model.Sigs.Primitive(Il2CppTypeEnum.I8), Offset = -1, Attrs = 6 }];
        }
        Awaiter.Fields = [new FieldDef { Index = 5, Name = "Task", DeclaringType = Awaiter,
            Type = Model.Sigs.GenericInst(Task, [Model.Sigs.GenericParam(awaiterT)]), Offset = -1, Attrs = 6 }];
        State.Fields = [.. Enumerable.Range(0, 4).Select(i => new FieldDef { Index = i, Name = "Pad" + i,
            DeclaringType = State, Type = Model.Sigs.Primitive(Il2CppTypeEnum.I8), Offset = 16 + i * 8, Attrs = 6 }),
            new FieldDef { Index = 4, Name = "Awaiter", DeclaringType = State, Type = AwaiterType, Offset = 48, Attrs = 6 }];
        var valueType = new ModelType { Index = 4, Name = "ValueType", Namespace = "System", Assembly = core, Flags = 1, BaseType = objectType.Sig };
        valueType.Sig = Model.Sigs.TypeDef(valueType);
        var exceptionType = new ModelType { Index = 5, Name = "Exception", Namespace = "System", Assembly = core, Flags = 1, BaseType = objectType.Sig };
        exceptionType.Sig = Model.Sigs.TypeDef(exceptionType);
        State.BaseType = valueType.Sig; Awaiter.BaseType = valueType.Sig; Task.BaseType = valueType.Sig;
        Model.Assemblies = [assembly, core]; Model.Types = [State, Awaiter, Task, objectType, valueType, exceptionType];
        Model.Fields = [.. State.Fields, .. Awaiter.Fields, .. Task.Fields];
        if (Model.Types.Select(t => t.Index).Distinct().Count() != Model.Types.Length)
            throw new InvalidOperationException("fixture definition indices must be unique");
        var registry = (Dictionary<string, ModelType>)typeof(Il2CppModel).GetField("_typesByName", ClosedAggregateCopyCases.Private)!.GetValue(Model)!;
        foreach (ModelType type in Model.Types) registry.Add(type.ReflectionName, type);
        Size = wideCopy ? 32 : referenceResult ? 24 : 16;
    }
    internal HField Field(HExpr owner, FieldDef field) => new()
    {
        Object = owner, Field = field, DeclaringType = owner.Type,
        Type = Model.Sigs.Substitute(field.Type, owner.Type is GenericInstSig generic ? generic.Arguments : [], []),
    };
}

internal sealed class ClosedAggregateCopyProofFixture
{
    internal readonly ClosedAggregateCopyMetadata Data;
    internal readonly Node Receiver = new() { Op = Op.Param, Type = VT.I64 };
    internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = A64Lifter.VarSp };
    internal readonly Block Block = new(), OtherBlock = new();
    internal readonly HBlock Hir = new();
    internal readonly HArg Owner;
    internal readonly HField Target;
    internal readonly HLocal Source;
    internal readonly Node[] Loads, Stores;
    internal readonly HAssign[] Assignments;
    internal readonly int[] LaneOrder, LeafOffsets;
    internal readonly Node Call;
    internal readonly HashSet<Node> Used = [];
    internal ManagedClosedAggregateCopyBarrierProof.Witness? Witness;
    internal bool ManagedVoid = true;
    internal int SourceOffset = -32;
    internal ClosedAggregateCopyProofFixture(bool referenceResult = false, bool wideCopy = false)
    {
        Data = new(referenceResult, wideCopy: wideCopy); Owner = new HArg(-1) { Type = Data.State.Sig };
        Target = Data.Field(Owner, Data.State.Fields[^1]);
        Source = new HLocal(new HVar { Type = Data.AwaiterType, AddressTaken = true }) { Type = Data.AwaiterType };
        HField sourceTask = Data.Field(Source, Data.Awaiter.Fields[0]), targetTask = Data.Field(Target, Data.Awaiter.Fields[0]);
        Assignments = Data.Task.Fields.Select(field => new HAssign(Data.Field(targetTask, field), Data.Field(sourceTask, field))).ToArray();
        LeafOffsets = wideCopy ? [0, 8, 16, 24] : referenceResult ? [0, 8, 16] : [0, 8, 10];
        LaneOrder = wideCopy ? [2, 3, 0, 1] : referenceResult ? [2, 0, 1] : [0, 1];
        Loads = Enumerable.Range(0, Data.Size / 8).Select(i => new Node
            { Op = Op.Load, Type = VT.I64, Block = Block, In = [At(Stack, SourceOffset + i * 8)] }).ToArray();
        Stores = Enumerable.Range(0, Data.Size / 8).Select(i => new Node
            { Op = Op.Store, Block = Block, In = [At(Receiver, 32 + i * 8), Loads[i]] }).ToArray();
        foreach (int lane in LaneOrder)
            Hir.Statements.AddRange(Assignments.Where((_, i) => LeafOffsets[i] / 8 == lane));
        Call = new Node { Op = Op.Call, Block = Block, In = [At(Receiver, 32)],
            Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.AddRange([.. LaneOrder.Select(i => Loads[i]), .. LaneOrder.Select(i => Stores[i]), Call]); Rebuild();
    }
    internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
    internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
    internal void Projection(int lane, bool elsewhere)
    {
        Block block = elsewhere ? OtherBlock : Block;
        var node = new Node { Op = Op.Proj, Type = VT.I64, Block = block, In = [Call], Imm = lane };
        block.Nodes.Add(node); Used.Add(node);
    }
    internal void Rebuild()
    {
        var lanes = new List<Lane>();
        foreach (int index in LaneOrder)
        {
            Lane? lane = ManagedAggregateCopyBarrierProof.Capture(Stores[index],
                Assignments.Where((_, i) => LeafOffsets[i] / 8 == index).Cast<HStmt>().ToArray());
            if (lane == null) { Witness = null; return; }
            lanes.Add(lane);
        }
        Witness = ManagedClosedAggregateCopyBarrierProof.Record(lanes, Receiver, Stack, SourceOffset, Target, Owner, Source,
            new LayoutCalculator(Data.Model), Data.Model.Sigs, 8, [Block, OtherBlock]);
    }
    internal Node[] AddAdjacentFrameMirror()
    {
        if (Loads.Length != 4) throw new InvalidOperationException("mirror fixture requires four original lanes");
        SourceOffset = -64;
        for (int i = 0; i < Loads.Length; i++) Loads[i].In[0] = At(Stack, SourceOffset + i * 8);
        Node[] mirrors = Enumerable.Range(0, 4).Select(i => new Node
            { Op = Op.Store, Block = Block, In = [At(Stack, SourceOffset + 32 + i * 8), Loads[i]] }).ToArray();
        Block.Nodes.InsertRange(Block.Nodes.IndexOf(Stores[LaneOrder[0]]), LaneOrder.Select(i => mirrors[i]));
        Rebuild();
        return mirrors;
    }
    internal void UseWholeAssignment(bool omitFirstLoad = false, bool originalMembersOnly = false)
    {
        var assignment = new HAssign(Target, Source); Hir.Statements.Clear(); Hir.Statements.Add(assignment);
        Node[] members = originalMembersOnly
            ? [.. LaneOrder.Select(i => Loads[i]), .. LaneOrder.Select(i => Stores[i])]
            : Block.Nodes.Where(n => n.Op is Op.Load or Op.Store).ToArray();
        if (omitFirstLoad) members = members.Skip(1).ToArray();
        Witness = ManagedClosedAggregateCopyBarrierProof.RecordWhole(members, assignment,
            Receiver, Stack, SourceOffset, Target, Owner, Source, new LayoutCalculator(Data.Model),
            Data.Model.Sigs, 8, [Block, OtherBlock]);
    }
    internal bool Match() => Witness != null &&
        ManagedClosedAggregateCopyBarrierProof.CanElide(Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
}

internal sealed class ClosedAggregateCopyNativeFixture
{
    internal readonly bool ReferenceResult;
    internal readonly ulong FragmentStart;
    internal readonly string Fragment, FragmentSha;
    internal readonly ClosedAggregateCopyMetadata Data;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodDef Caller;
    internal readonly Function Function;
    internal readonly Node[] CopyLoads, CopyStores;
    private readonly int _frameOffset;
    private readonly int? _mirrorFrameOffset;
    internal ClosedAggregateCopyNativeFixture(bool referenceResult, bool proved = true, bool wrongSlot = false, bool noBarrier = false,
        int mirroredOriginal = 0)
    {
        if (mirroredOriginal is < 0 or > 2 || mirroredOriginal != 0 && !referenceResult)
            throw new ArgumentException("mirrored fragment requires the closed 32-byte reference layout");
        bool mirrored = mirroredOriginal != 0;
        ReferenceResult = referenceResult;
        FragmentStart = mirroredOriginal switch
        {
            1 => 0x228BA78UL, 2 => 0x21B472CUL,
            _ => referenceResult ? 0x21c0a10UL : 0x207ccf0UL,
        };
        Fragment = mirroredOriginal switch
        {
            1 => "e08740ad60020191e08701ad600602ade1031faa1b87f297",
            2 => "e00740ad60020191e00701ad600602ade1031faaeee3f597",
            _ => referenceResult ? "e83340f9e017c03d60820091681a00f9600a803de1031faa34b3f597" :
                "e003c03d60820091600a803de1031faa7ec2fa97",
        };
        FragmentSha = mirroredOriginal switch
        {
            1 => "a02ef9ec7ce5aa3f6ffc931e8bb5274d84841aba624c9db715c6cff2d8f1171d",
            2 => "6c4d05023e6f96b2c32b9daf8feb5abd2aa02f53cb9eb24cd840937b3b96b786",
            _ => referenceResult ? "57d8a8314cf70537bb1f779efa291f14c387e1eff1a406a404555e3fc7aa3fcc" :
                "d6f3af95470d3b52f98a62683b1d2587ca7f3ac87f2d603a6db972e9a9aa2a10",
        };
        int stackSize = referenceResult ? 128 : 32;
        int sourceAt = mirroredOriginal switch { 1 => 16, 2 => 0, _ => referenceResult ? 80 : 0 };
        _frameOffset = sourceAt - stackSize;
        _mirrorFrameOffset = mirrored ? _frameOffset + 32 : null;
        uint[] setup = [
            0xD10003FFu | (uint)(stackSize << 10), 0xAA0003F3u,
            0xF90003E1u | (uint)((sourceAt / 8) << 10),
            referenceResult ? 0xF90003E2u | (uint)(((sourceAt + 8) / 8) << 10) : 0x390003E2u | (uint)((sourceAt + 8) << 10),
            0x790003E3u | (uint)(((sourceAt + (referenceResult ? 16 : 10)) / 2) << 10)];
        if (mirrored) setup = [.. setup, 0xF90003E4u | (uint)(((sourceAt + 24) / 8) << 10)];
        byte[] original = Convert.FromHexString(Fragment);
        byte[] memory = new byte[setup.Length * 4 + original.Length + 12];
        for (int i = 0; i < setup.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(i * 4), setup[i]);
        original.CopyTo(memory, setup.Length * 4);
        if (wrongSlot)
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(setup.Length * 4 + (mirrored ? 4 : referenceResult ? 8 : 4)),
                mirrored ? 0x91014260u : referenceResult ? 0x9100C260u : 0x9100A260u); // scalar token, never a GC leaf
        if (noBarrier) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(setup.Length * 4 + original.Length - 4), 0xD503201Fu);
        int after = setup.Length * 4 + original.Length;
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after), mirrored ? 0xF9402260u : 0xF9401260u); // copied source reference
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 4), 0x910003FFu | (uint)(stackSize << 10));
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(after + 8), 0xD65F03C0u);
        var image = new ClosedAggregateCopyImage(memory, FragmentStart - (ulong)(setup.Length * 4));
        Data = new(referenceResult, image, wideCopy: mirrored);
        if (mirrored)
        {
            FieldDef target = Data.State.Fields[^1]; target.Offset = 80; // unboxed this + 64
            Data.State.Fields = [.. Data.State.Fields[..^1],
                .. Enumerable.Range(4, 4).Select(i => new FieldDef { Index = i + 6, Name = "Pad" + i,
                    DeclaringType = Data.State, Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8),
                    Offset = 16 + i * 8, Attrs = 6 }), target];
            Data.Model.Fields = Data.State.Fields.Concat(Data.Awaiter.Fields).Concat(Data.Task.Fields).OrderBy(f => f.Index).ToArray();
        }
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing full mark-only contract")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Data.Model, helpers);
        Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Data.State, Flags = 6,
            ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object),
            Parameters = [new ParamDef { Position = 0, Name = "source", Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object) },
                new ParamDef { Position = 1, Name = "result", Type = Data.ResultType },
                new ParamDef { Position = 2, Name = "token", Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I2) }] };
        if (mirrored) Caller.Parameters = [.. Caller.Parameters,
            new ParamDef { Position = 3, Name = "tail", Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8) }];
        Data.Model.Methods = [Caller]; Data.State.Methods = [Caller];
        var lifter = new A64Lifter(new ClosedContext(image)); Function = lifter.Lift(image.MemoryStart);
        if (lifter.UnsupportedCounts.Count != 0 || Function.Problems.Count != 0)
            throw new InvalidOperationException("closed native fragment did not lift: " + string.Join("; ", Function.Problems));
        foreach (Node ret in Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [ret.In[0]];
        ParkedAddresses.Canonicalize(Function); DeadCode.Run(Function);
        CopyLoads = Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Load &&
            n.Addr >= FragmentStart && n.Addr <= FragmentStart + (mirrored ? 0UL : referenceResult ? 4UL : 0)).ToArray();
        CopyStores = Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Store &&
            n.Addr >= FragmentStart + (mirrored ? 12UL : referenceResult ? 12UL : 8) &&
            n.Addr <= FragmentStart + (mirrored ? 12UL : referenceResult ? 16UL : 8)).ToArray();
    }
    internal HMethod Build()
    {
        var frames = new Dictionary<int, TypeSig> { [_frameOffset] = Data.AwaiterType };
        if (_mirrorFrameOffset is int mirror) frames.Add(mirror, Data.AwaiterType);
        return new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
            Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
            knownFrameTypes: frames).Build();
    }
    private sealed class ClosedContext(NativeImage image) : ILiftContext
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

internal sealed class ClosedAggregateCopyImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal ClosedAggregateCopyImage(byte[] bytes, ulong start)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = start; Memory = bytes;
        if (bytes.Length != 0) Sections.Add(new ImageSection(".text", MemoryBase, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
