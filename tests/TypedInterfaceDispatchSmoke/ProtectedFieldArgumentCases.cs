using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class ProtectedFieldArgumentCases
{
    private sealed record Case(Fixture F, FieldDef Field, Node Prior, Node Read, Node Value,
        MethodDef Caught, Block Gate, Block Handler, TryRegionInfo Region);

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (bool producerInside in new[] { true, false })
        {
            Case c = Create(producerInside: producerInside);
            HMethod after = Positive(c, "retained-i64-field-" + producerInside);
            runtime += Runtime(c, after, producerInside); positive++;
        }
        foreach (bool unsigned in new[] { false, true })
        {
            Case c = Create(narrow: true, unsigned: unsigned);
            Positive(c, "retained-i32-with-original-" + (unsigned ? "zext" : "sext")); positive++;
        }
        foreach (var change in new (string Name, Action<Case> Apply)[]
        {
            ("no-earlier-executed-owner-read", c =>
            {
                Node stage = c.F.Argument.In[0];
                stage.In[0] = c.F.Function.Params[1];
                c.F.Start.Nodes.Remove(c.Prior);
                c.Prior.Dead = true;
            }),
            ("late-read-in-join", c =>
            {
                c.F.Start.Nodes.Remove(c.Read); c.Read.Block = c.F.Join;
                c.F.Join.Nodes.Insert(c.F.Join.Nodes.IndexOf(c.F.Dispatch), c.Read);
            }),
            ("interleaved-user-effect", c =>
            {
                Node n = c.F.Insert(c.Read, Op.Call, VT.None, c.F.Function.Params[1]);
                n.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("unknown-native-eh", c => c.F.Function.Problems.Add("unknown native exception edge")),
            ("different-protected-entry-scope", c => c.F.Start.Scope = 1),
            ("read-has-auxiliary-semantics", c => c.Read.Aux = new object()),
            ("read-width-does-not-match-field", c => c.Read.Type = VT.I32),
        })
        {
            Case c = Create(); change.Apply(c);
            var (builder, _) = Build(c); string before = c.F.IrSnapshot();
            Program.Check(Fold(c, builder) == 0 && before == c.F.IrSnapshot(),
                change.Name + ": refuses without modifying the protected graph"); negative++;
        }
        foreach (var change in new (string Name, Action<Case, HMethod> Apply)[]
        {
            ("field-offset", (c, _) => c.Field.Offset += 8),
            ("field-identity", (c, _) => c.F.Model.Fields[c.Field.Index] = new FieldDef
                { Index = c.Field.Index, DeclaringType = c.F.Payload, Name = c.Field.Name, Type = c.Field.Type,
                  Offset = c.Field.Offset, Attrs = c.Field.Attrs }),
            ("owner-field-set", (c, _) => c.F.Payload.Fields = []),
            ("lost-handler-edge", (c, _) => c.Gate.Succs.Remove(c.Handler)),
            ("exception-region-reparented", (c, _) => c.Region.Outer = 0),
            ("original-read-order", (c, _) =>
            {
                c.F.Start.Nodes.Remove(c.Read); c.F.Start.Nodes.Insert(0, c.Read);
            }),
            ("managed-owner-rebound", (c, body) =>
            {
                HField field = Program.Expressions(body).OfType<HField>().First(x => ReferenceEquals(x.Field, c.Field));
                field.Object = new HConst(null, c.F.Payload.Sig);
            }),
            ("new-native-eh-problem", (c, _) => c.F.Function.Problems.Add("late unresolved handler")),
        })
        {
            Case c = Create(); var (builder, body) = Build(c);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, change.Name + ": initial successful capture");
            change.Apply(c, body); string before = c.F.IrSnapshot();
            Program.Check(Fold(c, builder) == 0 && before == c.F.IrSnapshot(),
                change.Name + ": stale protected evidence cannot authorize removal"); negative++;
        }
        Console.WriteLine($"PROTECTED_FIELD_ARGUMENT_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Case Create(bool producerInside = true, bool narrow = false, bool unsigned = false)
    {
        var f = new Fixture();
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        TypeSig valueType = narrow ? f.Model.Sigs.Primitive(Il2CppTypeEnum.I4) : f.Long;
        var field = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = f.Payload,
            Name = "Value", Type = valueType, Offset = 16, Attrs = 6 };
        f.Payload.Fields = [field]; f.Model.Fields = [.. f.Model.Fields, field];
        if (narrow)
        {
            // The earlier owner evidence is a direct Int64 field operand. Only
            // the later original argument needs an integer ABI extension.
            var probe = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = f.Payload,
                Name = "ProbeValue", Type = f.Long, Offset = 24, Attrs = 6 };
            f.Payload.Fields = [field, probe]; f.Model.Fields = [.. f.Model.Fields, probe];
        }
        f.Payload.Sizes = new RawTypeSizes(narrow ? 32u : 24u, narrow ? 16 : 8, 0, 0);
        f.Invoke.Parameters[0].Type = valueType;
        Node stage = f.Argument.In[0];
        Node earlyOffset = f.Insert(stage, Op.Const, VT.I64); earlyOffset.Imm = narrow ? 24 : 16;
        Node earlyAddress = f.Insert(stage, Op.Add, VT.I64, f.PayloadNode, earlyOffset);
        Node prior = f.Insert(stage, Op.Load, VT.I64, earlyAddress);
        stage.In[0] = prior;
        Node offset = f.Insert(f.Count, Op.Const, VT.I64); offset.Imm = 16;
        Node address = f.Insert(f.Count, Op.Add, VT.I64, f.PayloadNode, offset);
        Node read = f.Insert(f.Count, Op.Load, narrow ? VT.I32 : VT.I64, address);
        Node value = narrow ? f.Insert(f.Dispatch, unsigned ? Op.ZExt : Op.SExt, VT.I64, read) : read;
        f.Dispatch.In[2] = value;
        // Keep the original producer result live so cleanup cannot replace its
        // captured HAssign with a different HEval wrapper.
        Node returned = f.Join.Terminator!;
        returned.In[0] = f.Insert(returned, Op.Add, VT.I64, returned.In[0], f.Argument);
        // Keep every inserted read at a real position within the function's native interval.
        for (int i = 0; i < f.Start.Nodes.Count; i++) f.Start.Nodes[i].Addr = f.Start.Start + (ulong)(i * 4);
        var (caught, gate, handler, region) = ProtectedInterfaceSearchCases.Protect(f, producerInsideTry: true);
        if (!producerInside)
        {
            int count = f.Start.Nodes.IndexOf(f.Argument) + 1;
            Node[] prefix = f.Start.Nodes.Take(count).ToArray();
            f.Start.Nodes.RemoveRange(0, count);
            foreach (Node n in prefix) n.Block = gate;
            gate.Nodes.InsertRange(0, prefix);
        }
        return new(f, field, prior, read, value, caught, gate, handler, region);
    }

    private static (HirBuilder Builder, HMethod Body) Build(Case c)
    {
        var f = c.F;
        var builder = new HirBuilder(f.Analysis, new LiftedMethod
        {
            Method = f.Caller, Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []),
            Normalization = new NormalizeResult()
        });
        return (builder, builder.Build());
    }

    private static int Fold(Case c, HirBuilder builder) =>
        TypedInterfaceSearchCollapse.Fold(c.F.Function, builder.TypedInterfaceSearchCollapses,
            c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt);

    private static HMethod Positive(Case c, string name)
    {
        var (builder, beforeBody) = Build(c);
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
            name + ": original protected invocation captured: " + string.Join("; ", beforeBody.Problems));
        Node[] readInputs = [.. c.Read.In]; ulong pc = c.Read.Addr;
        Node[] actual = c.F.Dispatch.In.Take(5).ToArray();
        Program.Check(Fold(c, builder) == 1 && !c.Read.Dead && c.Read.Block == c.F.Start &&
            c.Read.Addr == pc && c.Read.In.SequenceEqual(readInputs) && c.F.Dispatch.In.SequenceEqual(actual),
            name + ": exact original argument read, conversions and invocation inputs remain");
        Program.Check(c.F.Function.TryRegions.Single() == c.Region &&
            c.F.Function.TryGates().Single() == (c.Gate, 0) &&
            c.Gate.Succs.SequenceEqual(new[] { c.Handler, c.F.Start }) &&
            c.F.Start.Scope == 0 && c.F.Join.Scope == 0 && c.Handler.Scope == 1,
            name + ": original protected entry and handler identities remain");
        DeadCode.Run(c.F.Function);
        Program.Check(!c.Read.Dead && c.F.Start.Nodes.Contains(c.Read) &&
            c.F.Function.Blocks.SelectMany(b => b.Nodes).Contains(c.Prior),
            name + ": both original field evaluations survive DCE");
        HMethod after = c.F.Build();
        Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
            after.TryRegions.Count == 1 && HirCleanup.CheckTryRegions(after) == null &&
            !Program.Expressions(after).OfType<HOpaque>().Any(),
            name + ": complete rebuilt protected body: " + string.Join("; ", after.Problems));
        Program.Check(Fold(c, builder) == 0, name + ": consumed epoch refuses reuse");
        return after;
    }

    private static int Runtime(Case c, HMethod body, bool producerInside)
    {
        Fixture f = c.F;
        string name = "ProtectedField_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(RuntimeFixtures.ITypedReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        var module = generated.MainModule;
        var host = new TypeDefinition("Generated", "ProtectedField", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.ITypedReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType("RuntimeFixtures.ITypedReceiver");
        TypeDefinition concrete = fixtures.MainModule.GetType("RuntimeFixtures.TypedReceiver");
        TypeDefinition payloadType = fixtures.MainModule.GetType("RuntimeFixtures.Payload");
        TypeDefinition pair = fixtures.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payloadType); types.Add(f.Pair, pair);
        types.Add(f.Model.FindType("System.Exception")!, core.MainModule.GetType("System.Exception"));
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("ProtectedManagedFieldRuntime.Control").Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.Caught, fixtures.MainModule.GetType("DeclaredRuntimeFixtures.ProtectedProbe").Methods.Single(m => m.Name == "Caught"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        fields.Add(c.Field, payloadType.Fields.Single(x => x.Name == "Value"));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "protected field argument complete body emits: " + error);
        var il = method.Body.Instructions.ToList();
        int[] reads = il.Select((x, i) => (x, i)).Where(p => p.x.OpCode.Code == Code.Ldfld &&
            p.x.Operand is FieldReference field && field.Name == "Value").Select(p => p.i).ToArray();
        int stage = il.FindIndex(x => x.Operand is MethodReference m && m.Name == "Stage");
        int invoke = il.FindIndex(x => x.OpCode.Code == Code.Callvirt);
        ExceptionHandler clause = method.Body.ExceptionHandlers.Single();
        int begin = il.IndexOf(clause.TryStart), end = il.IndexOf(clause.TryEnd);
        Program.Check(reads.Length == 2 && reads[0] < stage && stage < reads[1] && reads[1] < invoke &&
            begin <= reads[1] && invoke < end && (producerInside ? begin <= reads[0] : stage < begin),
            "emitted original read/stage/reload/dispatch order and catch boundaries are exact");
        using var stream = new MemoryStream(); generated.Write(stream);
        var probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.ProtectedField", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        void Reset()
        {
            RuntimeFixtures.Probe.Reset(); DeclaredRuntimeFixtures.ProtectedProbe.Seen = null;
            ProtectedManagedFieldRuntime.Control.Payload = payload;
            ProtectedManagedFieldRuntime.Control.Replacement = null; payload.Value = 7;
        }
        int count = 0;
        foreach (var (receiver, expected, marker) in new (RuntimeFixtures.ITypedReceiver, long, string)[]
        {
            (new RuntimeFixtures.TypedReceiver(), 14L * 100000 + (7L ^ 37) + 22, "Invoke:7"),
            (new DeclaredRuntimeFixtures.OtherReceiver(), 21L * 100000 + 14 + 22, "Other:7")
        })
        {
            Reset();
            Program.Check((long)probe.Invoke(null, [receiver, 5L, payload])! == expected &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:7", marker }) &&
                DeclaredRuntimeFixtures.ProtectedProbe.Seen == null,
                "runtime keeps both real field reads and dynamic interface implementation"); count++;
        }
        Reset(); ProtectedManagedFieldRuntime.Control.Replacement = 13;
        Program.Check((long)probe.Invoke(null, [new RuntimeFixtures.TypedReceiver(), 5L, payload])! ==
            26L * 100000 + (13L ^ 37) + 22 && RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:7", "Invoke:13" }),
            "nonnull owner proof does not cache the earlier field value across the original call"); count++;
        void Failure(object? receiver, object? owner, Exception? expected, string[] events, bool caught)
        {
            Exception? observed = null; long? returned = null;
            try { returned = (long)probe.Invoke(null, [receiver, 5L, owner])!; }
            catch (System.Reflection.TargetInvocationException e) { observed = e.InnerException; }
            if (caught) observed = DeclaredRuntimeFixtures.ProtectedProbe.Seen;
            Program.Check(observed != null && (expected == null ? observed is NullReferenceException : ReferenceEquals(observed, expected)) &&
                (caught ? returned == DeclaredRuntimeFixtures.ProtectedProbe.Result : returned == null) &&
                RuntimeFixtures.Probe.Events.SequenceEqual(caught ? events.Append("Catch:" + observed.GetType().Name) : events),
                "original failure identity, order and protected boundary survive"); count++;
        }
        Reset(); Failure(null, payload, null, ["Stage:7"], true);
        Reset(); Failure(null, null, null, [], producerInside);
        Reset(); var firstFailure = new InvalidOperationException("stage-before-null-dispatch");
        RuntimeFixtures.Probe.StageFailure = firstFailure;
        Failure(null, payload, firstFailure, ["Stage:7"], producerInside);
        Reset(); var callFailure = new InvalidOperationException("original-interface-failure");
        RuntimeFixtures.Probe.InvokeFailure = callFailure;
        Failure(new RuntimeFixtures.TypedReceiver(), payload, callFailure, ["Stage:7", "Invoke:7"], true);
        Reset(); return count;
    }
}
