using System.Collections.Concurrent;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class ArrayGetterReceiverCases
{
    private sealed record StaticCase(Case Original, FieldDef StaticField, Node Root, Node Storage, Node Owner);
    internal static void RunStatic()
    {
        int before = Program.Checks;
        foreach (bool enumerable in new[] { false, true })
        {
            StaticCase c = CreateStatic(enumerable); string native = c.Original.Fixture.IrSnapshot();
            var built = Build(c.Original);
            HCall[] calls = Program.Expressions(built.Body).OfType<HCall>()
                .Where(x => ReferenceEquals(x.Method, c.Original.Fixture.Invoke)).ToArray();
            Program.Check(calls.Length == 1 && calls[0].Virtual && calls[0].This is HLocal { Type: SzArraySig },
                "original static owner binds captured array " + (enumerable ? "IEnumerable.GetEnumerator" : "IReadOnlyCollection.Count"));
            Program.Check(Program.Expressions(built.Body).OfType<HField>()
                .Count(x => ReferenceEquals(x.Field, c.StaticField)) == 1,
                "one original static reference capture; no repeated load");
            Program.Check(!Program.Expressions(built.Body).OfType<HCall>()
                .Any(x => ReferenceEquals(x.Method, c.Original.Getter)), "do not invoke array getter again");
            Program.Check(built.Body.UnidentifiedNativeCalls.Count == 0 && built.Body.RetainedEffectfulNativeCalls.Any(x => x.TargetAddress == Fixture.Helper) &&
                c.Original.Fixture.IrSnapshot() == native, "original miss effect and native search remain");
            Program.Check(built.Builder.TypedInterfaceIntegerSnapshots.Count == 1 && Binding(built.Builder).Unchanged(),
                "current exact static contract; " + string.Join("; ", built.Body.Problems));
        }
        void Rejected(string name, Action<StaticCase> mutate)
        {
            StaticCase c = CreateStatic(true); mutate(c); var built = Build(c.Original);
            Program.Check(!Program.Expressions(built.Body).OfType<HCall>()
                .Any(x => ReferenceEquals(x.Method, c.Original.Fixture.Invoke)), name + ": unresolved invocation retained");
            Program.Check(built.Body.UnidentifiedNativeCalls.Count == 0 && built.Body.RetainedEffectfulNativeCalls.Any(x => x.TargetAddress == Fixture.Helper),
                name + ": original miss effect retained");
        }
        Rejected("unregistered TypeInfo", c => c.Root.Imm = 0x6110);
        Rejected("ordinary pointer is not TypeInfo", c => c.Root.Op = Op.Const);
        Rejected("wrong static_fields offset", c => c.Storage.In[0].In[1].Imm += 8);
        Rejected("wrong original field offset", c => c.StaticField.Offset = 8);
        Rejected("thread-static slot", c => c.StaticField.Offset = -1);
        Rejected("literal slot", c => c.StaticField.Attrs |= FieldDef.Literal);
        Rejected("instance slot", c => c.StaticField.Attrs = 6);
        Rejected("wrong reference type", c => c.StaticField.Type = c.Original.Fixture.Payload.Sig);
        Rejected("missing field declaration", c => c.Original.Fixture.Host.Fields = []);
        Rejected("foreign field owner", c => c.StaticField.DeclaringType = c.Original.Fixture.Receiver);
        Rejected("unproved interface inheritance", c =>
            c.Original.Fixture.Model.Types.Single(x => x.Name == "IReadOnlyCollection\u00601").Interfaces = []);
        foreach (string change in new[] { "field-name", "field-attributes", "field-offset", "slot-root",
            "native-load-type", "owner-layout", "owner-name", "source-escape", "interface-inheritance" })
        {
            StaticCase c = CreateStatic(true); var built = Build(c.Original);
            var bound = Binding(built.Builder);
            Program.Check(bound.Unchanged(), change + ": initially bound metadata");
            switch (change)
            {
                case "field-name": c.StaticField.Name = "Different"; break;
                case "field-attributes": c.StaticField.Attrs ^= FieldDef.InitOnly; break;
                case "field-offset": c.StaticField.Offset += 8; break;
                case "slot-root": c.Root.Imm += 16; break;
                case "native-load-type": c.Owner.Type = VT.I32; break;
                case "owner-layout": c.Original.Fixture.Host.PackingSize = 1; break;
                case "owner-name": c.Original.Fixture.Host.Name = "ChangedOwner"; break;
                case "source-escape":
                    ((HLocal)Program.Expressions(built.Body).OfType<HCall>()
                        .Single(x => ReferenceEquals(x.Method, c.Original.Fixture.Invoke)).This!).Variable.AddressTaken = true;
                    break;
                case "interface-inheritance":
                    c.Original.Fixture.Model.Types.Single(x => x.Name == "IReadOnlyCollection\u00601").Interfaces = [];
                    break;
            }
            Program.Check(!bound.Unchanged(), change + ": stale source cannot authorize a snapshot");
        }
        Console.WriteLine($"STATIC_ARRAY_INTERFACE_CASES checks={Program.Checks - before}; original_metadata_and_effects_preserved");
    }
    private static StaticCase CreateStatic(bool enumerable)
    {
        Case c = Create(false); Fixture f = c.Fixture; Il2CppModel model = f.Model;
        if (enumerable)
        {
            TypeDef collection = model.Types.Single(x => x.Name == "IReadOnlyCollection\u00601");
            var core = f.Object.Assembly;
            var sequence = new TypeDef { Index = model.Types.Length, Assembly = core,
                Namespace = "System.Collections.Generic", Name = "IEnumerable\u00601",
                Flags = 1 | TypeDef.Interface | TypeDef.Abstract };
            var enumerator = new TypeDef { Index = model.Types.Length + 1, Assembly = core,
                Namespace = "System.Collections.Generic", Name = "IEnumerator\u00601",
                Flags = 1 | TypeDef.Interface | TypeDef.Abstract };
            sequence.Sig = model.Sigs.TypeDef(sequence); enumerator.Sig = model.Sigs.TypeDef(enumerator);
            var a = new GenericParam { Index = model.GenericParams.Length, Name = "T", Position = 0,
                OwnerType = sequence, Flags = GenericParam.Covariant };
            var b = new GenericParam { Index = model.GenericParams.Length + 1, Name = "T", Position = 0,
                OwnerType = enumerator, Flags = GenericParam.Covariant };
            sequence.GenericParameters = [a]; enumerator.GenericParameters = [b];
            core.Types.Add(sequence); core.Types.Add(enumerator);
            model.Types = [.. model.Types, sequence, enumerator]; model.GenericParams = [.. model.GenericParams, a, b];
            collection.Interfaces = [model.Sigs.GenericInst(sequence, [model.Sigs.GenericParam(collection.GenericParameters[0])])];
            collection.Methods = [];
            f.Invoke.DeclaringType = sequence; f.Invoke.Name = "GetEnumerator"; f.Invoke.Parameters = [];
            f.Invoke.ReturnType = model.Sigs.GenericInst(enumerator, [model.Sigs.GenericParam(a)]);
            sequence.Methods = [f.Invoke];
            f.Caller.ReturnType = model.Sigs.GenericInst(enumerator, [f.Payload.Sig]);
            GenericInstSig target = model.Sigs.GenericInst(sequence, [f.Payload.Sig]);
            var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", Fixture.Private)!.GetValue(model)!;
            usages[0x6000] = new MetadataUsage(UsageKind.TypeInfo, sequence.Index) { Type = target };
        }
        var field = new FieldDef { Index = model.Fields.Length, Name = "Instance", DeclaringType = f.Host,
            Type = f.Receiver.Sig, Attrs = 6 | FieldDef.Static, Offset = 0 };
        f.Host.Fields = [field]; f.Host.Sizes = new RawTypeSizes(16, 16, 8, 0);
        model.Fields = [.. model.Fields, field];
        var cache = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
            .GetField("_usageCache", Fixture.Private)!.GetValue(model)!;
        cache[0x6100] = new MetadataUsage(UsageKind.TypeInfo, f.Host.Index) { Type = f.Host.Sig };
        Node array = f.Klass.In[0], arrayAddress = array.In[0];
        Node root = f.Insert(arrayAddress, Op.SlotValue, VT.I64); root.Imm = 0x6100;
        Node offset = f.Insert(arrayAddress, Op.Const, VT.I64); offset.Imm = f.Analysis.Klass.StaticFields;
        Node dataAddress = f.Insert(arrayAddress, Op.Add, VT.I64, root, offset);
        Node storage = f.Insert(arrayAddress, Op.Load, VT.I64, dataAddress);
        Node owner = f.Insert(arrayAddress, Op.Load, VT.I64, storage); arrayAddress.In[0] = owner;
        // Retain the second original physical capture; the owner is materialized.
        var info = (CallInfo)f.Dispatch.Aux!;
        int slot = info.Slots.FindIndex(x => x == new ArgSlot(ArgSlotKind.IntReg, 6));
        f.Dispatch.In[slot] = owner;
        return new(c, field, root, storage, owner);
    }
}
