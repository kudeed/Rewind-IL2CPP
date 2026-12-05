using System.Buffers.Binary;
using System.Collections.Concurrent;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

// Drafted source cases only until central validation is permitted. The original
// search, effectful miss helper and pointer/descriptor observations are retained.
internal static partial class ArrayGetterReceiverCases
{
    internal static void Run()
    {
        int before = Program.Checks;
        foreach (var (item, nestedOwner) in new[] { (false, false), (true, false), (false, true) })
        {
            var c = Create(item, nestedOwner); string native = c.Fixture.IrSnapshot();
            var built = Build(c);
            HCall[] calls = Program.Expressions(built.Body).OfType<HCall>()
                .Where(x => ReferenceEquals(x.Method, c.Fixture.Invoke)).ToArray();
            Program.Check(calls.Length == 1 && calls[0].Virtual &&
                calls[0].DeclaringType is GenericInstSig owner && ReferenceEquals(owner.Arguments[0], c.Fixture.Payload.Sig),
                "exact array getter context binds " + (item ? "Item" : "Count") + " without selecting an implementation");
            Program.Check(calls[0].This is HLocal { Type: SzArraySig } &&
                Program.Expressions(built.Body).OfType<HField>().Count(f => ReferenceEquals(f.Field, c.Field)) == 1 &&
                !Program.Expressions(built.Body).OfType<HCall>().Any(x => ReferenceEquals(x.Method, c.Getter)),
                "the builder reuses one original array-field capture and does not evaluate its getter");
            Program.Check(built.Body.UnidentifiedNativeCalls.Any(x => x.TargetAddress == Fixture.Helper) &&
                !built.Body.Problems.Any(x => x.StartsWith("indirect call through", StringComparison.Ordinal)) &&
                c.Fixture.IrSnapshot() == native,
                "the original search, miss effect and pointer/descriptor native operations remain");
            Program.Check(built.Builder.TypedInterfaceIntegerSnapshots.Count == 1 && Binding(built.Builder).Unchanged(),
                "snapshot contract rechecks the captured source and identity getter; integer=" +
                built.Builder.TypedInterfaceIntegerSnapshots.Count + "; " + string.Join("; ", built.Body.Problems));
        }

        void Rejected(string name, Action<Case> change)
        {
            Case c = Create(false); change(c); var built = Build(c);
            Program.Check(!Program.Expressions(built.Body).OfType<HCall>().Any(x => ReferenceEquals(x.Method, c.Fixture.Invoke)),
                name + ": native invocation remains unresolved");
            Program.Check(built.Body.UnidentifiedNativeCalls.Any(x => x.TargetAddress == Fixture.Helper),
                name + ": miss effect is not removed");
        }
        Rejected("virtual getter", c => c.Getter.Flags |= MethodDef.Virtual);
        Rejected("different native field", c => c.Image.SetLoad(0xf9403400));
        Rejected("additional getter instructions", c => c.Image.FunctionTable[0] = new FunctionRange(0x8000, 0x800c, 0));
        Rejected("missing original property", c => c.Fixture.Receiver.Properties = []);
        Rejected("ambiguous property link", c => c.Fixture.Receiver.Properties =
            [c.Property, new PropertyDef { DeclaringType = c.Fixture.Receiver, Name = "Another", Getter = c.Getter }]);
        Rejected("application interface lookalike", c => c.Fixture.Interface.Assembly.Name = "Application");
        Rejected("different closed element", c => c.Getter.ReturnType = c.Fixture.Model.Sigs.GenericInst(
            c.Fixture.Interface, [c.Fixture.Receiver.Sig]));
        Rejected("unregistered getter", c => c.Fixture.Model.Methods = c.Fixture.Model.Methods[..^1]);
        Rejected("an array argument is not an original getter capture", c =>
        {
            Fixture f = c.Fixture; Node array = f.Klass.In[0], address = array.In[0], offset = address.In[1];
            foreach (Node n in f.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
                for (int i = 0; i < n.In.Length; i++)
                    if (ReferenceEquals(n.In[i], array)) n.In[i] = f.ReceiverNode;
            f.Start.Nodes.Remove(array); f.Start.Nodes.Remove(address); f.Start.Nodes.Remove(offset);
            f.Caller.Parameters[0].Type = c.Field.Type;
        });

        // A successful selection is not permission to consume a stale snapshot.
        foreach (string change in new[] { "source-address-escape", "owner-parameter-index", "nested-owner-parameter-index", "native-getter-body", "property-link", "duplicate-property-link", "stale-view-key" })
        {
            Case c = Create(false, change == "nested-owner-parameter-index");
            if (change == "owner-parameter-index") c.Fixture.Caller.Parameters[2].Type = c.Fixture.Receiver.Sig;
            if (change == "nested-owner-parameter-index") c.Fixture.Caller.Parameters[2].Type = c.Fixture.Host.Sig;
            var built = Build(c); ClosedInterfaceDispatchContract binding = Binding(built.Builder);
            Program.Check(binding.Unchanged(), change + ": initially exact binding");
            switch (change)
            {
                case "source-address-escape":
                    ((HLocal)Program.Expressions(built.Body).OfType<HCall>()
                        .Single(x => ReferenceEquals(x.Method, c.Fixture.Invoke)).This!).Variable.AddressTaken = true;
                    break;
                case "owner-parameter-index":
                    ((HArg)Program.Expressions(built.Body).OfType<HField>()
                        .Single(x => ReferenceEquals(x.Field, c.Field)).Object!).Index = 2;
                    break;
                case "nested-owner-parameter-index":
                    ((HArg)Program.Expressions(built.Body).OfType<HField>()
                        .Single(x => x.Field.Name == "HeldOwner").Object!).Index = 2;
                    break;
                case "native-getter-body": c.Image.SetLoad(0xf9403400); break;
                case "property-link": c.Property.Getter = null; break;
                case "duplicate-property-link": c.Fixture.Receiver.Properties =
                    [c.Property, new PropertyDef { DeclaringType = c.Fixture.Receiver, Name = "Another", Getter = c.Getter }]; break;
                case "stale-view-key": ((GenericInstSig)c.Getter.ReturnType).Arguments[0] = c.Fixture.Receiver.Sig; break;
            }
            Program.Check(!binding.Unchanged(), change + ": reject at snapshot consumption");
        }
        Console.WriteLine($"ARRAY_GETTER_RECEIVER_SOURCE_CASES checks={Program.Checks - before}; original_effects_retained; actual_game_hits_not_claimed");
    }

    private sealed record Case(Fixture Fixture, GetterImage Image, FieldDef Field, MethodDef Getter, PropertyDef Property);

    private static Case Create(bool item, bool nestedOwner = false)
    {
        var image = new GetterImage();
        var f = new Fixture(Result.Scalar, image: image);
        Il2CppModel model = f.Model;
        AssemblyModel core = f.Object.Assembly, application = f.Host.Assembly;
        core.Index = 0; core.Name = "mscorlib"; core.ImageName = "mscorlib.dll";
        application.Index = 1; application.ImageName = "TypedDispatchFixture.dll";
        application.Types.Remove(f.Interface); core.Types.Add(f.Interface); f.Interface.Assembly = core;
        f.Interface.Namespace = "System.Collections.Generic"; f.Interface.Name = "IReadOnlyList`1";
        var listParameter = new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = f.Interface,
            Flags = GenericParam.Covariant };
        f.Interface.GenericParameters = [listParameter];
        var collection = new TypeDef { Index = model.Types.Length, Assembly = core,
            Namespace = "System.Collections.Generic", Name = "IReadOnlyCollection`1",
            Flags = 1 | TypeDef.Interface | TypeDef.Abstract };
        collection.Sig = model.Sigs.TypeDef(collection); core.Types.Add(collection);
        var collectionParameter = new GenericParam { Index = 1, Name = "T", Position = 0, OwnerType = collection,
            Flags = GenericParam.Covariant };
        collection.GenericParameters = [collectionParameter];
        f.Interface.Interfaces = [model.Sigs.GenericInst(collection, [model.Sigs.GenericParam(listParameter)])];
        model.Assemblies = [core, application]; model.Types = [.. model.Types, collection];
        model.GenericParams = [listParameter, collectionParameter];
        GenericInstSig view = model.Sigs.GenericInst(f.Interface, [f.Payload.Sig]);
        GenericInstSig target = item ? view : model.Sigs.GenericInst(collection, [f.Payload.Sig]);
        TypeSig integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        f.Invoke.Name = item ? "get_Item" : "get_Count";
        f.Invoke.DeclaringType = item ? f.Interface : collection;
        f.Invoke.ReturnType = item ? model.Sigs.GenericParam(listParameter) : integer;
        f.Invoke.Parameters = item ? [new ParamDef { Position = 0, Name = "index", Type = integer }] : [];
        f.Interface.Methods = item ? [f.Invoke] : []; collection.Methods = item ? [] : [f.Invoke];
        f.Caller.ReturnType = item ? f.Payload.Sig : integer;
        f.Caller.Parameters[1].Type = integer; f.Stage.Parameters[0].Type = integer; f.Stage.ReturnType = integer;
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
            .GetField("_usageCache", Fixture.Private)!.GetValue(model)!;
        usages[0x6000] = new MetadataUsage(UsageKind.TypeInfo, target.Definition.Index) { Type = target };

        var field = new FieldDef { Index = model.Fields.Length, Name = "_items", DeclaringType = f.Receiver,
            Type = model.Sigs.SzArray(f.Payload.Sig), Attrs = 1, Offset = 0x60 };
        var getter = new MethodDef { Index = model.Methods.Length, Name = "get_Items", DeclaringType = f.Receiver,
            ReturnType = view, Flags = 6, Address = 0x8000, Slot = MethodDef.InvalidSlot };
        var property = new PropertyDef { DeclaringType = f.Receiver, Name = "Items", Getter = getter };
        f.Receiver.Fields = [field]; f.Receiver.Methods = [f.Implementation, getter]; f.Receiver.Properties = [property];
        f.Receiver.Sizes = new RawTypeSizes(104, 104, 0, 0);
        model.Fields = [.. model.Fields, field]; model.Methods = [.. model.Methods, getter];

        Node offset = f.Insert(f.Klass, Op.Const, VT.I64); offset.Imm = 0x60;
        Node address = f.Insert(f.Klass, Op.Add, VT.I64, f.ReceiverNode, offset);
        Node array = f.Insert(f.Klass, Op.Load, VT.I64, address);
        foreach (Node n in f.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
        {
            if (ReferenceEquals(n, address)) continue;
            for (int i = 0; i < n.In.Length; i++)
                if (ReferenceEquals(n.In[i], f.ReceiverNode)) n.In[i] = array;
        }
        if (item)
        {
            f.Dispatch.In[3] = f.Descriptor; f.Dispatch.In[4] = f.PayloadNode;
        }
        else
        {
            f.Dispatch.In[2] = f.Descriptor; f.Dispatch.In[3] = f.Argument; f.Dispatch.In[4] = f.PayloadNode;
        }
        if (nestedOwner)
        {
            var heldOwner = new FieldDef { Index = model.Fields.Length, Name = "HeldOwner", DeclaringType = f.Host,
                Type = f.Receiver.Sig, Attrs = 6, Offset = 16 };
            f.Host.Fields = [heldOwner]; f.Host.Sizes = new RawTypeSizes(24, 24, 0, 0);
            model.Fields = [.. model.Fields, heldOwner]; f.Caller.Parameters[0].Type = f.Host.Sig;
            Node ownerOffset = f.Insert(address, Op.Const, VT.I64); ownerOffset.Imm = 16;
            Node ownerAddress = f.Insert(address, Op.Add, VT.I64, f.ReceiverNode, ownerOffset);
            Node owner = f.Insert(address, Op.Load, VT.I64, ownerAddress);
            address.In[0] = owner;
            // An additional pure physical capture requires the owner value to be
            // materialized before the original array field read and retained search.
            f.Dispatch.In[5] = owner;
        }
        // Snapshot witnesses require the original physical x0-x8 prefix, unlike the base
        // Fixture's deliberately sparse call. Keep each existing integer register's value
        // (including the nested owner's x6 capture), and supply the untouched FP lane shape.
        var original = (CallInfo)f.Dispatch.Aux!;
        var inputs = original.Slots.Select((slot, i) => (slot, value: f.Dispatch.In[i]))
            .ToDictionary(x => x.slot, x => x.value);
        Node unusedInteger = f.Insert(f.Dispatch, Op.Undef, VT.I64);
        Node[] integerCaptures = Enumerable.Range(0, 9).Select(i =>
            inputs.GetValueOrDefault(new ArgSlot(ArgSlotKind.IntReg, i)) ?? unusedInteger).ToArray();
        Node[] floating = Enumerable.Range(0, 16).Select(_ => f.Insert(f.Dispatch, Op.Undef, VT.I32)).ToArray();
        f.Dispatch.In = [inputs[new ArgSlot(ArgSlotKind.Target, 0)], .. integerCaptures, .. floating];
        f.Dispatch.Aux = new CallInfo { Indirect = true,
            Slots = [new(ArgSlotKind.Target, 0),
                .. Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)),
                .. Enumerable.Range(0, 16).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2))] };
        return new(f, image, field, getter, property);
    }

    private static (HirBuilder Builder, HMethod Body) Build(Case c)
    {
        Fixture f = c.Fixture;
        var builder = new HirBuilder(f.Analysis, new LiftedMethod
        {
            Method = f.Caller, Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []),
            Normalization = new NormalizeResult()
        });
        return (builder, builder.Build());
    }

    private static ClosedInterfaceDispatchContract Binding(HirBuilder builder) =>
        (ClosedInterfaceDispatchContract)typeof(TypedInterfaceIntegerSnapshot)
            .GetField("_binding", Fixture.Private)!.GetValue(builder.TypedInterfaceIntegerSnapshots.Single())!;

    private sealed class GetterImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal GetterImage()
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = 0x8000; Memory = new byte[12]; SetLoad(0xf9403000);
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(4), 0xd65f03c0);
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(8), 0xd503201f);
            FunctionTable.Add(new FunctionRange(0x8000, 0x8008, 0));
            Sections.Add(new ImageSection("getter", 0x8000, 12, SectionFlags.Read | SectionFlags.Execute));
        }
        internal void SetLoad(uint value) => BinaryPrimitives.WriteUInt32LittleEndian(Memory, value);
    }
}
