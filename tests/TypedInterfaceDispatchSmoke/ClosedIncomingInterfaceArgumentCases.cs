using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ClosedIncomingInterfaceArgumentCases
{
    private sealed record Case(Fixture Fixture, TypeDef Storage, FieldDef Source, FieldDef? Nested,
        LiftedMethod Lifted, HirBuilder Builder, HMethod Body, Node Load, HArg Argument,
        ClosedInterfaceDispatchContract Binding);

    internal static void Run()
    {
        int before = Program.Checks, positive = 0, negative = 0, freshness = 0;
        foreach ((bool incomingThis, bool objectArgument, bool tail, bool reversed) in new[]
        {
            (true, false, false, false), (true, true, true, true),
            (false, false, false, true), (false, true, true, false)
        })
        {
            Case c = Build(incomingThis, objectArgument, tail, reversed);
            Fixture f = c.Fixture;
            string label = $"closed-{(incomingThis ? "this" : "argument")}-{(objectArgument ? "object" : "integer")}-{(tail ? "tail" : "call")}";
            Program.Check(c.Argument.Type is GenericInstSig &&
                !ReferenceEquals(c.Argument.Type, incomingThis ? f.Caller.DeclaringType.Sig : f.Caller.Parameters[0].Type),
                label + ": actual BindParameters supplies a closed argument while the original signature remains open");
            Program.Check(c.Binding.Unchanged(), label + ": caller provenance is current before consumption");
            Program.Check(Fold(c) == 1, label + ": actual whole-search consumer accepts the closed incoming owner");
            DeadCode.Run(f.Function);
            HMethod after = new HirBuilder(f.Analysis, c.Lifted).Build();
            HCall[] calls = Program.Expressions(after).OfType<HCall>().Where(x => ReferenceEquals(x.Method, f.Invoke)).ToArray();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any() && calls.Length == 1 && calls[0].Virtual &&
                calls[0].DeclaringType?.Key == Target(f).Key &&
                ReferenceEquals(calls[0].Type, c.Lifted.Abi.ReturnType),
                label + ": fresh HIR retains the exact closed virtual declaration without an indirect-call gap: " +
                string.Join("; ", after.Problems));
            Program.Check(Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, f.Stage)) == 1 &&
                Program.Expressions(after).OfType<HField>().Count(x => ReferenceEquals(x.Field, c.Source)) == 1 &&
                f.Dispatch.Op == (tail ? Op.TailCall : Op.Call) && f.Dispatch.Addr == Fixture.DispatchAddress &&
                !c.Load.Dead && Fold(c) == 0,
                label + ": original producer, single field snapshot and terminal kind survive; proof is single-use");
            positive++;
        }

        // An unrelated pure HIR insertion does not change a parameter's declaration
        // or original field source. The witness does not freeze the whole HIR list.
        {
            Case c = Build();
            c.Body.Blocks[0].Statements.Insert(0, new HEval(new HConst(17L, c.Fixture.Long)));
            Program.Check(c.Binding.Unchanged() && Fold(c) == 1,
                "unrelated pure HIR statement leaves the closed incoming contract current");
            positive++;
        }

        foreach ((string name, Action<Case> mutate) in new (string, Action<Case>)[]
        {
            ("closed-class-argument-replaced", c => c.Lifted.ClassArguments[0] = c.Fixture.Payload.Sig),
            ("class-argument-container-replaced", c => c.Lifted.ClassArguments = [.. c.Lifted.ClassArguments]),
            ("method-generic-added", c => c.Lifted.MethodArguments = [c.Fixture.Long]),
            ("original-method-row-replaced", c => c.Fixture.Model.Methods[c.Fixture.Caller.Index] = c.Fixture.Stage),
            ("original-declaring-owner-replaced", c => c.Fixture.Caller.DeclaringType = c.Storage),
            ("owned-variable-foreign-owner", c => c.Fixture.Host.GenericParameters[0].OwnerType = c.Storage),
            ("owned-variable-position-changed", c => c.Fixture.Host.GenericParameters[0].Position = 1),
            ("instance-method-becomes-static", c => c.Fixture.Caller.Flags |= MethodDef.Static),
            ("caller-parameter-declaration-changed", c => c.Fixture.Caller.Parameters[0].Type = c.Fixture.Payload.Sig),
            ("abi-parameter-replaced", c =>
            {
                int i = c.Lifted.Abi.Params.FindIndex(p => p.Role == ParamRole.This);
                c.Lifted.Abi.Params[i] = c.Lifted.Abi.Params[i] with { Type = c.Storage.Sig };
            }),
            ("abi-parameter-duplicated", c => c.Lifted.Abi.Params.Add(c.Lifted.Abi.This!)),
            ("abi-fully-shared-changed", c => c.Lifted.Abi.UsesFullySharedRuntime = true),
            ("same-HArg-index-changed", c => c.Argument.Index = 0),
            ("same-HArg-type-changed", c => c.Argument.Type = c.Storage.Sig),
            ("new-HArg-same-annotation", c =>
            {
                HField nested = Program.Expressions(c.Body).OfType<HField>().Single(f => ReferenceEquals(f.Field, c.Nested));
                nested.Object = new HArg(-1) { Type = c.Argument.Type };
            }),
            ("native-parameter-node-changed", c => c.Fixture.Function.Params[0].Imm = 1),
            ("same-SRef-binding-changed", c =>
            {
                var meanings = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(c.Builder)!;
                ((SRef)meanings[c.Fixture.Function.Params[0]]).Location = new HArg(-1) { Type = c.Argument.Type };
            }),
            ("source-field-owner-changed", c => c.Source.DeclaringType = c.Fixture.Host),
            ("source-field-offset-changed", c => c.Source.Offset += 8),
            ("source-field-row-replaced", c => c.Fixture.Model.Fields[c.Source.Index] = c.Nested!),
            ("nested-field-type-changed", c => c.Nested!.Type = c.Storage.Sig),
            ("nested-field-attributes-changed", c => c.Nested!.Attrs ^= FieldDef.InitOnly),
            ("storage-field-inventory-changed", c => c.Storage.Fields = [.. c.Storage.Fields, c.Source]),
            ("storage-value-kind-changed", c => c.Storage.IsValueType = false)
        })
        {
            Case c = Build();
            Program.Check(c.Binding.Unchanged(), name + ": actual successful invocation precedes mutation");
            mutate(c);
            string original = c.Fixture.IrSnapshot();
            Program.Check(!c.Binding.Unchanged(), name + ": the caller/field dependency itself becomes stale");
            Program.Check(Fold(c) == 0 && c.Fixture.IrSnapshot() == original,
                name + ": stale proof cannot mutate the native graph");
            freshness++;
        }

        foreach ((string name, Action<Fixture, LiftedMethod, FieldDef> mutate) in
            new (string, Action<Fixture, LiftedMethod, FieldDef>)[]
        {
            ("foreign-same-position-field-variable", (f, l, source) =>
                source.Type = f.Model.Sigs.GenericInst(f.Interface, [f.Model.Sigs.GenericParam(f.Host.GenericParameters[0])])),
            ("closed-ABI-without-original-class-context", (f, l, source) => l.ClassArguments = []),
            ("unproved-MethodDef-membership", (f, l, source) => f.Host.Methods = []),
            ("same-caller-with-method-type-argument", (f, l, source) => l.MethodArguments = [f.Long])
        })
        {
            var prepared = Prepare();
            mutate(prepared.Fixture, prepared.Lifted, prepared.Source);
            var builder = new HirBuilder(prepared.Fixture.Analysis, prepared.Lifted);
            string original = prepared.Fixture.IrSnapshot();
            HMethod body = builder.Build();
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 0 &&
                !Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, prepared.Fixture.Invoke)) &&
                Program.Expressions(body).OfType<HOpaque>().Any(c => c.Text == "call_indirect") &&
                original == prepared.Fixture.IrSnapshot(),
                name + ": real builder retains the unresolved original invocation without inventing a closed owner");
            negative++;
        }
        Console.WriteLine($"CLOSED_INCOMING_INTERFACE_ARGUMENT_PASS positive={positive} negative={negative} " +
            $"current={freshness} checks={Program.Checks - before}; original_method_credit=0; runtime_not_executed_by_this_fixture");
    }

    private sealed record Prepared(Fixture Fixture, TypeDef Storage, FieldDef Source, FieldDef? Nested,
        LiftedMethod Lifted, Node Load);

    private static Prepared Prepare(bool incomingThis = true, bool objectArgument = false,
        bool tail = false, bool reverse = false)
    {
        var f = new Fixture(Result.Scalar, reversePhi: reverse);
        TypeSig closed = objectArgument ? f.Model.Sigs.Primitive(Il2CppTypeEnum.Object) : f.Long;
        f.Interface.GenericParameters = [Variable(f.Interface)];
        f.Invoke.ReturnType = f.Model.Sigs.GenericParam(f.Interface.GenericParameters[0]);
        f.Host.GenericParameters = [Variable(f.Host)];
        f.Host.Methods = [f.Caller];
        f.Stage.DeclaringType = f.Receiver;
        f.Receiver.Methods = [f.Implementation, f.Stage];
        TypeSig hostVariable = f.Model.Sigs.GenericParam(f.Host.GenericParameters[0]);
        f.Caller.ReturnType = hostVariable;
        var storage = new TypeDef { Index = f.Model.Types.Length, Assembly = f.Host.Assembly,
            Namespace = "Fixture", Name = "IncomingStorage`1", Flags = 1 | TypeDef.Sealed | TypeDef.SequentialLayout,
            IsValueType = incomingThis, BaseType = f.Object.Sig,
            Sizes = new RawTypeSizes(32, 16, 0, 0) };
        storage.GenericParameters = [Variable(storage)]; storage.Sig = f.Model.Sigs.TypeDef(storage);
        f.Model.Types = [.. f.Model.Types, storage]; storage.Assembly.Types.Add(storage);
        var source = new FieldDef { Index = f.Model.Fields.Length, Token = 0x04000101, DeclaringType = storage,
            Name = "source", Offset = 16, Attrs = 6 | FieldDef.InitOnly,
            Type = f.Model.Sigs.GenericInst(f.Interface, [f.Model.Sigs.GenericParam(storage.GenericParameters[0])]) };
        var token = new FieldDef { Index = source.Index + 1, Token = 0x04000102, DeclaringType = storage,
            Name = "token", Offset = 24, Attrs = 6 | FieldDef.InitOnly,
            Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I2) };
        storage.Fields = [source, token]; f.Model.Fields = [.. f.Model.Fields, source, token];
        FieldDef? nested = null;
        Node address = f.ReceiverNode;
        if (incomingThis)
        {
            f.Host.IsValueType = true; f.Host.Sizes = new RawTypeSizes(32, 16, 0, 0);
            f.Caller.Flags &= unchecked((ushort)~MethodDef.Static);
            f.Caller.Parameters = [f.Caller.Parameters[1], f.Caller.Parameters[2]];
            for (int i = 0; i < f.Caller.Parameters.Length; i++) f.Caller.Parameters[i].Position = i;
            nested = new FieldDef { Index = f.Model.Fields.Length, Token = 0x04000103, DeclaringType = f.Host,
                Name = "nested", Offset = 16, Attrs = 6 | FieldDef.InitOnly,
                Type = f.Model.Sigs.GenericInst(storage, [hostVariable]) };
            f.Host.Fields = [nested]; f.Model.Fields = [.. f.Model.Fields, nested];
        }
        else
        {
            f.Caller.Parameters[0].Type = f.Model.Sigs.GenericInst(storage, [hostVariable]);
            Node offset = f.Insert(f.Klass, Op.Const, VT.I64); offset.Imm = 16;
            address = f.Insert(f.Klass, Op.Add, VT.I64, f.ReceiverNode, offset);
        }
        Node load = f.Insert(f.Klass, Op.Load, VT.I64, address);
        f.Klass.In[0] = load; f.Lookup.In[0] = load; f.Dispatch.In[1] = load;
        // Preserve this MIR's complete original operation order with distinct aligned
        // addresses; these are synthetic operations, not a claim to decode a game PC.
        for (int i = 0; i < f.Start.Nodes.Count; i++) f.Start.Nodes[i].Addr = f.Start.Start + (ulong)(4 * i);
        f.Argument.Addr = f.Argument.In[0].Addr;
        var usage = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
            .GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
        usage[0x6000] = new MetadataUsage(UsageKind.TypeInfo, 2)
            { Type = f.Model.Sigs.GenericInst(f.Interface, [closed]) };
        if (tail)
        {
            int at = f.Join.Nodes.IndexOf(f.Dispatch);
            foreach (Node node in f.Join.Nodes.Skip(at + 1)) node.Dead = true;
            f.Join.Nodes.RemoveRange(at + 1, f.Join.Nodes.Count - at - 1);
            f.Dispatch.Op = Op.TailCall;
        }
        TypeSig[] arguments = [closed];
        var lifted = new LiftedMethod { Method = f.Caller, ClassArguments = arguments, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, arguments, []), Normalization = new NormalizeResult() };
        return new(f, storage, source, nested, lifted, load);
    }

    private static GenericParam Variable(TypeDef type) => new()
        { Index = 1000 + type.Index, Position = 0, OwnerType = type, Name = "T" };

    private static Case Build(bool incomingThis = true, bool objectArgument = false,
        bool tail = false, bool reverse = false)
    {
        Prepared p = Prepare(incomingThis, objectArgument, tail, reverse);
        var builder = new HirBuilder(p.Fixture.Analysis, p.Lifted);
        string original = p.Fixture.IrSnapshot();
        HMethod body = builder.Build();
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 && original == p.Fixture.IrSnapshot(),
            "original Builder captures one closed incoming invocation without changing MIR: " +
            string.Join("; ", body.Problems) + "\n" + HirPrinter.Print(body));
        HCall[] invokes = Program.Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, p.Fixture.Invoke)).ToArray();
        Program.Check(invokes.Length == 1 && invokes[0].Virtual &&
            Program.Expressions(body).OfType<HField>().Count(f => ReferenceEquals(f.Field, p.Source)) == 1 &&
            body.UnidentifiedNativeCalls.Count(c => c.TargetAddress == Fixture.Helper) == 1,
            "initial HIR has one original captured field and typed invocation; lookup effect is still retained");
        HArg argument = Program.Expressions(body).OfType<HArg>()
            .First(a => a.Index == (incomingThis ? -1 : 0));
        var binding = (ClosedInterfaceDispatchContract)typeof(TypedInterfaceSearchCollapse)
            .GetField("_binding", BindingFlags.Instance | BindingFlags.NonPublic)!
            .GetValue(builder.TypedInterfaceSearchCollapses.Single())!;
        return new(p.Fixture, p.Storage, p.Source, p.Nested, p.Lifted, builder, body, p.Load, argument, binding);
    }

    private static TypeSig Target(Fixture f) =>
        ((ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Fixture.Private)!
            .GetValue(f.Model)!)[0x6000]!.Type!;

    private static int Fold(Case c) => TypedInterfaceSearchCollapse.Fold(c.Fixture.Function,
        c.Builder.TypedInterfaceSearchCollapses, c.Fixture.Analysis.Klass, c.Fixture.Analysis.Helpers.KindAt);
}
