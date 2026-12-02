using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

/// <summary>One new affected group; no earlier exception suite is rerun by this entry.</summary>
internal static class MetadataFieldHelperCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private const ulong AddressRoot = 0x1F637EC, AddressAlias = 0x1F2D778;
    private const ulong Store8 = 0x1C608C4, Store4 = 0x1C6097C;
    private static int _checks, _positive, _negative, _hir, _clr;
    private static void Check(bool value, string reason)
    { if (!value) throw new InvalidOperationException(reason); _checks++; }

    internal static void Run()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(
            Path.Combine(AppContext.BaseDirectory, "metadata-field-native.json")));
        var image = new Image(json.RootElement);
        Helpers helpers = Identify(image);
        foreach (ulong at in new[] { AddressRoot, AddressAlias })
            Check(helpers.At(at) is { Kind: HelperKind.GetInstanceFieldDataPointer,
                MetadataFieldCallerProof: true, IntArgs: 2, ReturnsValue: true, NoReturn: false,
                MetadataFieldStoreWidth: 0, Arm64Clobbers: { } c } &&
                c == Arm64MetadataFieldHelperShape.AddressClobbers, "exact address body or complete alias " + at);
        foreach ((ulong at, int size) in new[] { (Store8, 8), (Store4, 4) })
            Check(helpers.At(at) is { Kind: HelperKind.WriteInstanceFieldData,
                MetadataFieldCallerProof: true, IntArgs: 3, ReturnsValue: false, NoReturn: false,
                Arm64Clobbers: { } c } h && h.MetadataFieldStoreWidth == size &&
                c == Arm64MetadataFieldHelperShape.StoreClobbers, "exact store and barrier schedule " + size);
        foreach (ulong at in new[] { AddressAlias, Store8, Store4 })
            Check(new ProgramAnalysis(EmptyModel(image), helpers).ShapeOf(at) is { Returns: CallReturn.Unknown },
                "all native return lanes remain unknown before caller proof " + at);
        _positive += 4;

        void Mutant(string reason, ulong at, uint value, ulong absent)
        {
            uint old = image.Word(at); image.WriteWord(at, value);
            Check(Identify(image).At(absent) == null, reason);
            image.WriteWord(at, old); _negative++;
        }
        for (int i = 0; i < 8; i++)
            Mutant("bind every field-address instruction " + i, AddressRoot + 4UL * (ulong)i, 0, AddressAlias);
        foreach (ulong store in new[] { Store8, Store4 })
            for (int i = 0; i < 18; i++)
                Mutant("bind every complete store instruction " + store + ":" + i,
                    store + 4UL * (ulong)i, 0, store);
        foreach (string api in new[] { "il2cpp_field_get_parent", "il2cpp_field_get_offset",
            "il2cpp_field_get_type", "il2cpp_class_is_valuetype", "il2cpp_object_header_size",
            "il2cpp_object_unbox", "il2cpp_class_get_fields" })
        {
            ulong at = image.Exports[api];
            Mutant("public metadata contract remains independently anchored " + api, at, 0, AddressAlias);
        }
        Mutant("exact declared-field stride", 0x1EE0838, 0x91010100, AddressAlias);
        Mutant("exact class table offset", 0x1EE0830, 0xF9404689, AddressAlias);
        Mutant("native four-byte store cannot write eight", Store4 + 44, 0xF9000013, Store4);
        Mutant("native eight-byte store cannot truncate", Store8 + 44, 0xB9000013, Store8);
        Mutant("size assertion must remain the proven empty body", 0x1EC1104, 0xD503201F, Store8);
        Mutant("barrier adapter cannot target the supplied object", 0x1F2D6FC, 0xAA0003E0, Store8);
        Mutant("GC marking cannot become a value store", 0x1EC2A9C, 0xF9000001, Store8);
        image.Extent(AddressRoot, 36);
        Check(Identify(image).At(AddressAlias) == null, "longer body is not a matched prefix"); _negative++;
        image.Extent(AddressRoot, 32);
        image.Extent(AddressAlias, 8);
        Check(Identify(image).At(AddressAlias) == null, "multi-instruction alias rejected"); _negative++;
        image.Extent(AddressAlias, 4);
        image.FunctionTable.Add(new FunctionRange(AddressRoot, AddressRoot + 28, 0));
        Check(Identify(image).At(AddressAlias) == null, "ambiguous function end rejected"); _negative++;
        image.FunctionTable.RemoveAt(image.FunctionTable.Count - 1);
        image.Symbols[AddressRoot + 4] = "interior-entry";
        Check(Identify(image).At(AddressAlias) == null, "interior callable entry rejected"); _negative++;
        image.Symbols.Remove(AddressRoot + 4);
        image.Sections.Add(new ImageSection("mutable-overlap", AddressRoot + 1, 1, SectionFlags.Read | SectionFlags.Write));
        Check(Identify(image).At(AddressAlias) == null, "writable executable alias rejected"); _negative++;
        image.Sections.RemoveAt(image.Sections.Count - 1);
        Check(Arm64MetadataFieldHelperShape.Add(image, at => at == AddressRoot, new Helpers()) == 0,
            "managed method never serves as native helper proof"); _negative++;

        using var emitted = new Emitted();
        foreach (string mode in new[] { "read64", "read32", "readref", "store64", "store32", "storeref",
            "store-null", "read-table", "store-table", "readonly-read", "before-store",
            "before-read", "struct-read", "struct-store" })
        {
            var fixture = new Fixture(image, helpers, mode);
            HMethod h = fixture.Build(); _hir++;
            Check(h.UnidentifiedNativeCalls.Count == 0, mode + " exact helper translated");
            Check(!Expressions(h).OfType<HOpaque>().Any(), mode + " no invented unknown data");
            HField[] fields = Expressions(h).OfType<HField>().Where(f => ReferenceEquals(f.Field, fixture.Field)).ToArray();
            Check(fields.Length == 1, mode + " one access to the exact metadata field");
            if (fixture.Store)
                Check(h.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                    a.Target is HField f && ReferenceEquals(f.Field, fixture.Field) && a.Address == fixture.Call.Addr),
                    mode + " store remains at the original helper instruction");
            emitted.Add(mode, fixture, h); _positive++;
        }
        foreach (string mode in new[] { "generic-this-read", "generic-struct-this-read" })
        {
            var fixture = new Fixture(image, helpers, mode);
            HMethod h = fixture.Build(); _hir++;
            Check(h.UnidentifiedNativeCalls.Count == 0 && !Expressions(h).OfType<HOpaque>().Any(),
                mode + " exact open generic implicit this is nameable in its own scope");
            Check(Expressions(h).OfType<HField>().Single(f => ReferenceEquals(f.Field, fixture.Field))
                .DeclaringType is GenericInstSig { Arguments: [GenericParamSig] },
                mode + " emitted field retains the own generic argument");
            _positive++;
        }
        foreach (string mode in new[] { "field-static", "field-literal", "explicit-layout", "foreign-owner",
            "private-field", "readonly-store", "wrong-receiver", "store-wrong-width", "store-ref-from-integer",
            "live-x1", "live-fp", "direct-result", "duplicate-x0", "noncontiguous-x0",
            "address-cross-effect", "address-multiple-reads", "address-return",
            "metadata-index-oob", "metadata-unaligned", "metadata-wrong-table", "metadata-unknown-class",
            "tail-address", "wrong-clobbers", "generic-foreign-parameter", "generic-erased-parameter" })
        {
            var fixture = new Fixture(image, helpers, mode);
            HMethod h = fixture.Build(); _hir++;
            Check(h.UnidentifiedNativeCalls.Count(x => x.TargetAddress == fixture.Target) == 1,
                mode + " original native call observation retained once");
            Check(Expressions(h).OfType<HOpaque>().Count(o => o.Text == "native_0x" + fixture.Target.ToString("X")) == 1,
                mode + " native effect retained once");
            Check(!Expressions(h).OfType<HField>().Any(f => ReferenceEquals(f.Field, fixture.Field)),
                mode + " no speculative field access emitted");
            _negative++;
        }
        _clr = emitted.Run();
        Console.WriteLine($"ARM64_METADATA_FIELD_HELPER_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative} hir={_hir} clr={_clr}");
    }

    private static Helpers Identify(Image image)
    {
        var helpers = new Helpers();
        var complete = new Arm64CompleteHelperBodies(image, _ => false);
        if (Arm64MarkOnlyWriteBarrierShape.Identify(image.Exports, complete.Body) is { } mark)
            helpers.Add(mark, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "native mark contract")
            { ManagedStoreBarrierOnly = true, Arm64Clobbers = Arm64MarkOnlyWriteBarrierShape.Clobbers });
        Arm64MetadataFieldHelperShape.Add(image, _ => false, helpers);
        return helpers;
    }

    private static IEnumerable<HExpr> Expressions(HMethod h) =>
        h.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
        {
            HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
            HReturn { Value: { } v } => Walk(v), HThrow { Exception: { } v } => Walk(v),
            HBranch b => Walk(b.Condition), _ => []
        });
    private static IEnumerable<HExpr> Walk(HExpr e)
    {
        yield return e;
        IEnumerable<HExpr> children = e switch
        {
            HField { Object: { } o } => [o], HDeref d => [d.Pointer], HAddressOf a => [a.Target],
            HCall c => (c.This == null ? [] : new[] { c.This }).Concat(c.Arguments),
            HNewObject n => n.Arguments, HOpaque o => o.Operands, HConv c => [c.Operand],
            HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right], _ => []
        };
        foreach (HExpr child in children)
            foreach (HExpr nested in Walk(child)) yield return nested;
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image(JsonElement data)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            var functions = data.GetProperty("functions").EnumerateArray().ToArray();
            MemoryBase = functions.Min(f => f.GetProperty("address").GetUInt64());
            ulong end = functions.Max(f => f.GetProperty("address").GetUInt64() + (ulong)f.GetProperty("length").GetInt32());
            Memory = new byte[checked((int)(end - MemoryBase))];
            foreach (JsonElement f in functions)
            {
                ulong at = f.GetProperty("address").GetUInt64();
                byte[] bytes = Convert.FromHexString(f.GetProperty("bytes").GetString()!);
                Check(bytes.Length == f.GetProperty("length").GetInt32() &&
                    Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == f.GetProperty("sha256").GetString(),
                    "original complete-function hash");
                bytes.CopyTo(Memory, checked((int)(at - MemoryBase)));
                FunctionTable.Add(new FunctionRange(at, at + (ulong)bytes.Length, 0));
                Sections.Add(new ImageSection("native", at, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
            }
            foreach (JsonProperty p in data.GetProperty("exports").EnumerateObject()) Exports[p.Name] = p.Value.GetUInt64();
        }
        internal uint Word(ulong at) => BinaryPrimitives.ReadUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4));
        internal void WriteWord(ulong at, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4), value);
        internal void Extent(ulong at, int length)
        { int i = FunctionTable.FindIndex(r => r.Start == at); FunctionTable[i] = FunctionTable[i] with { End = at + (ulong)length }; }
    }

    private static Il2CppModel EmptyModel(NativeImage image)
    {
        var meta = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image, (MetadataFile)meta.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
    }

    private sealed class Fixture
    {
        internal readonly Il2CppModel Model;
        internal readonly ProgramAnalysis Analysis;
        internal readonly TypeDef Owner, Probe, ObjectRoot, ValueRoot;
        internal readonly MethodDef Caller, Before;
        internal readonly FieldDef Field;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1800 };
        internal readonly Node Call;
        internal readonly ulong Target;
        internal readonly bool Store, Struct;
        private readonly bool _generic;
        internal readonly TypeSig FieldType;
        private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x1800 };
        private readonly Dictionary<Node, Sem> _seed = [];

        internal Fixture(Image image, Helpers helpers, string mode)
        {
            Model = EmptyModel(image);
            var assembly = new AssemblyModel { Name = "MetadataFieldFixture" };
            TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            TypeSig nothing = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            TypeSig i64 = Model.Sigs.Primitive(Il2CppTypeEnum.I8), i32 = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            ObjectRoot = new TypeDef { Index = 1, Namespace = "System", Name = "Object",
                Assembly = new AssemblyModel { Name = "System.Private.CoreLib" }, Flags = 1, Sizes = new RawTypeSizes(16, 16, 0, 0) };
            ObjectRoot.Sig = Model.Sigs.TypeDef(ObjectRoot);
            ValueRoot = new TypeDef { Index = 2, Namespace = "System", Name = "ValueType",
                Assembly = ObjectRoot.Assembly, Flags = 1, BaseType = obj, Sizes = new RawTypeSizes(16, 16, 0, 0) };
            ValueRoot.Sig = Model.Sigs.TypeDef(ValueRoot);
            _generic = mode.StartsWith("generic-", StringComparison.Ordinal);
            Struct = mode.StartsWith("struct-", StringComparison.Ordinal) || mode == "generic-struct-this-read";
            Owner = new TypeDef { Index = 3, Namespace = "Fixture", Name = "Owner", Assembly = assembly,
                Flags = Struct ? TypeDef.SequentialLayout | 1 : 1, IsValueType = Struct,
                BaseType = Struct ? ValueRoot.Sig : obj, Sizes = new RawTypeSizes(24, Struct ? 8 : 24, 0, 0) };
            Owner.Sig = Model.Sigs.TypeDef(Owner);
            if (_generic) Owner.GenericParameters =
                [new GenericParam { Index = 10, Name = "T", Position = 0, OwnerType = Owner }];
            Probe = new TypeDef { Index = 4, Namespace = "Fixture", Name = "Probe", Assembly = assembly, Flags = 1, BaseType = obj };
            Probe.Sig = Model.Sigs.TypeDef(Probe);
            FieldType = mode is "read32" or "store32" ? i32 :
                mode is "readref" or "storeref" or "store-null" or "store-ref-from-integer" ? obj : i64;
            Field = new FieldDef { Index = 0, Name = "Data", DeclaringType = Owner, Attrs = 6, Offset = 16, Type = FieldType };
            var dummy = new FieldDef { Index = 1, Name = "Prefix", DeclaringType = Owner, Attrs = 6 | FieldDef.Static, Offset = 0, Type = i64 };
            bool table = _generic || mode.Contains("table", StringComparison.Ordinal) || mode.StartsWith("metadata-", StringComparison.Ordinal);
            Owner.Fields = table ? [dummy, Field] : [Field];
            if (mode == "field-static") Field.Attrs |= FieldDef.Static;
            if (mode == "field-literal") Field.Attrs |= FieldDef.Literal;
            if (mode == "private-field") Field.Attrs = 1;
            if (mode is "readonly-read" or "readonly-store") Field.Attrs |= FieldDef.InitOnly;
            if (mode == "explicit-layout") Owner.Flags |= TypeDef.ExplicitLayout;
            if (mode == "foreign-owner") Field.DeclaringType = Probe;
            Store = mode.StartsWith("store", StringComparison.Ordinal) ||
                mode is "readonly-store" or "before-store" or "struct-store" or "wrong-clobbers";
            bool raw = mode is "live-x1" or "live-fp" or "direct-result" or "duplicate-x0" or
                "noncontiguous-x0" or "address-return" or "tail-address";
            Caller = new MethodDef { Index = 0, DeclaringType = Probe, Name = "Run", Flags = MethodDef.Static | 6,
                ReturnType = mode == "live-fp" ? i32 : raw ? i64 : Store ? nothing : FieldType };
            TypeSig ownerParameter = mode == "wrong-receiver" ? obj : Struct ? Model.Sigs.ByRef(Owner.Sig) : Owner.Sig;
            TypeSig valueParameter = mode == "store-ref-from-integer" ? i64 : FieldType;
            Caller.Parameters = Store
                ? [new ParamDef { Position = 0, Name = "owner", Type = ownerParameter },
                   new ParamDef { Position = 1, Name = "value", Type = valueParameter }]
                : [new ParamDef { Position = 0, Name = "owner", Type = ownerParameter }];
            if (_generic)
            {
                Caller.DeclaringType = Owner;
                if (mode != "generic-erased-parameter")
                {
                    Caller.Flags = 6;
                    Caller.Parameters = [];
                }
                Owner.Methods = [Caller];
            }
            Before = new MethodDef { Index = 1, DeclaringType = Probe, Name = "Before", Flags = MethodDef.Static | 6,
                ReturnType = nothing, Address = 0x2000 };
            Probe.Methods = [Caller, Before];
            Model.Types = [ObjectRoot, ValueRoot, Owner, Probe]; Model.Methods = [Caller, Before];
            Model.MethodsByAddress[Before.Address] = [Before];
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Model)!;
            foreach (TypeDef type in Model.Types) names[type.ReflectionName] = type;
            if (mode == "wrong-clobbers")
            {
                helpers = Identify(image);
                helpers.Add(Store8, helpers.At(Store8)! with { Arm64Clobbers = Arm64MetadataFieldHelperShape.AddressClobbers });
            }
            Analysis = new ProgramAnalysis(Model, helpers); Function.Blocks.Add(_block);
            Node owner = Param(0, VT.I64);
            Node value = Store ? Param(1, mode == "store32" ? VT.I32 : VT.I64) : Constant(0);
            if (mode == "store32") value = Add(Op.ZExt, VT.I64, value);
            if (mode == "store-null") value = Constant(0);
            Node field;
            if (table)
            {
                Node klass = Add(Op.SlotValue, VT.I64); klass.Imm = 0x7000;
                if (mode != "metadata-unknown-class")
                {
                    TypeSig metadataOwner = Owner.Sig;
                    if (_generic)
                    {
                        GenericParam parameter = mode == "generic-foreign-parameter"
                            ? new GenericParam { Index = 11, Name = "Alien", Position = 0, OwnerType = Probe }
                            : Owner.GenericParameters[0];
                        metadataOwner = Model.Sigs.GenericInst(Owner, [Model.Sigs.GenericParam(parameter)]);
                    }
                    var usages = (System.Collections.Concurrent.ConcurrentDictionary<ulong, MetadataUsage?>)
                        typeof(Il2CppModel).GetField("_usageCache", Private)!.GetValue(Model)!;
                    usages[0x7000] = new MetadataUsage(UsageKind.TypeInfo, 0) { Type = metadataOwner };
                }
                Node tableAddress = Add(Op.Add, VT.I64, klass, Constant(mode == "metadata-wrong-table" ? 0x88 : 0x80));
                Node loaded = Add(Op.Load, VT.I64, tableAddress);
                field = Add(Op.Add, VT.I64, loaded, Constant(mode == "metadata-index-oob" ? 0x40 :
                    mode == "metadata-unaligned" ? 0x21 : 0x20));
            }
            else
            {
                field = Constant(0x7100); _seed[field] = new SFieldInfo(Field, Owner.Sig);
            }
            if (mode.StartsWith("before-", StringComparison.Ordinal)) ManagedBefore();
            Target = Store ? mode is "store32" or "store-wrong-width" ? Store4 : Store8 : AddressAlias;
            Call = Add(mode == "tail-address" ? Op.TailCall : Op.Call, mode == "direct-result" ? VT.I64 : VT.None,
                Store ? [owner, field, value] : [owner, field]);
            Call.Aux = new CallInfo { Target = Target,
                Slots = Enumerable.Range(0, Store ? 3 : 2).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            if (mode == "tail-address") return;
            if (Store) { Add(Op.Return, VT.None); return; }
            if (mode == "noncontiguous-x0") Constant(123);
            Node result = Add(Op.Proj, mode == "live-fp" ? VT.I32 : VT.I64, Call);
            result.Imm = mode == "live-x1" ? CallResult.IntReturn2 : mode == "live-fp" ? CallResult.FloatLane0 : CallResult.IntReturn;
            if (mode == "duplicate-x0")
            {
                Node duplicate = Add(Op.Proj, VT.I64, Call); duplicate.Imm = CallResult.IntReturn;
                Add(Op.Return, VT.None, Add(Op.Add, VT.I64, result, duplicate)); return;
            }
            if (mode == "address-cross-effect") ManagedBefore();
            if (raw) { Add(Op.Return, VT.None, mode == "direct-result" ? Call : result); return; }
            Node read = Add(Op.Load, mode == "read32" ? VT.I32 : VT.I64, result);
            if (mode == "address-multiple-reads")
                read = Add(Op.Add, VT.I64, read, Add(Op.Load, VT.I64, result));
            Add(Op.Return, VT.None, read);
        }

        private void ManagedBefore()
        {
            Node call = Add(Op.Call, VT.None, Constant(0));
            call.Aux = new CallInfo { Target = Before.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        }
        private Node Param(int index, VT type)
        { Node n = Add(Op.Param, type); n.Imm = index; Function.Params[index] = n; return n; }
        private Node Constant(long value)
        { Node n = Add(Op.Const, VT.I64); n.Imm = value; return n; }
        private Node Add(Op op, VT type, params Node[] inputs)
        { Node n = Function.NewNode(op, type, _block, inputs); n.Addr = 0x1000 + (ulong)_block.Nodes.Count * 4; _block.Nodes.Add(n); return n; }
        internal HMethod Build()
        {
            var builder = new HirBuilder(Analysis, new LiftedMethod { Method = Caller, Abi = Analysis.Abi.For(Caller, [], []),
                Function = Function, Normalization = new NormalizeResult() });
            var sem = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Private)!.GetValue(builder)!;
            foreach (var pair in _seed) sem[pair.Key] = pair.Value;
            HashSet<GenericParam>? previous = HirBuilder.OwnParameters;
            try
            {
                if (_generic) HirBuilder.OwnParameters = Owner.GenericParameters.ToHashSet();
                return builder.Build();
            }
            finally { HirBuilder.OwnParameters = previous; }
        }
    }

    private sealed class Emitted : IDisposable
    {
        private readonly AssemblyDefinition _assembly;
        private readonly AssemblyDefinition _core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        private readonly Dictionary<string, (string Probe, string Owner, bool Store, bool Struct)> _names = [];
        internal Emitted()
        {
            string name = "MetadataField_" + Guid.NewGuid().ToString("N");
            _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        }
        internal void Add(string mode, Fixture f, HMethod h)
        {
            ModuleDefinition m = _assembly.MainModule;
            int index = _names.Count;
            var owner = new TypeDefinition("Fixture", "Owner" + index,
                f.Struct ? Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.SequentialLayout | Mono.Cecil.TypeAttributes.Sealed : Mono.Cecil.TypeAttributes.Public,
                f.Struct ? m.ImportReference(typeof(ValueType)) : m.TypeSystem.Object);
            var probe = new TypeDefinition("Fixture", "Probe" + index, Mono.Cecil.TypeAttributes.Public, m.TypeSystem.Object);
            m.Types.Add(owner); m.Types.Add(probe);
            TypeReference fieldType = f.FieldType is PrimitiveSig p ? p.Element switch
            { Il2CppTypeEnum.I4 => m.TypeSystem.Int32, Il2CppTypeEnum.I8 => m.TypeSystem.Int64, _ => m.TypeSystem.Object } : m.TypeSystem.Object;
            var field = new FieldDefinition("Data", Mono.Cecil.FieldAttributes.Public, fieldType);
            owner.Fields.Add(field);
            if (!f.Struct)
            {
                var ctor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName, m.TypeSystem.Void);
                owner.Methods.Add(ctor); var il = ctor.Body.GetILProcessor();
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, m.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!)); il.Emit(OpCodes.Ret);
            }
            var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, m.TypeSystem.Int32);
            probe.Fields.Add(calls);
            var method = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
                f.Store ? m.TypeSystem.Void : fieldType);
            method.Parameters.Add(new ParameterDefinition("owner", Mono.Cecil.ParameterAttributes.None,
                f.Struct ? new ByReferenceType(owner) : owner));
            if (f.Store) method.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, fieldType));
            probe.Methods.Add(method);
            var before = new MethodDefinition("Before", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, m.TypeSystem.Void);
            probe.Methods.Add(before);
            ILProcessor beforeIl = before.Body.GetILProcessor();
            beforeIl.Emit(OpCodes.Ldsfld, calls); beforeIl.Emit(OpCodes.Ldc_I4_1); beforeIl.Emit(OpCodes.Add); beforeIl.Emit(OpCodes.Stsfld, calls); beforeIl.Emit(OpCodes.Ret);
            var emitter = new AssemblyEmitter(f.Model);
            var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
            types[f.Owner] = owner; types[f.Probe] = probe;
            types[f.ObjectRoot] = _core.MainModule.GetType("System.Object"); types[f.ValueRoot] = _core.MainModule.GetType("System.ValueType");
            var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!;
            methods[f.Caller] = method; methods[f.Before] = before;
            var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
            fields[f.Field] = field;
            string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, h);
            Check(error == null, mode + " production IL emits: " + error);
            Code[] instructions = method.Body.Instructions.Select(i => i.OpCode.Code).ToArray();
            Check(instructions.Count(c => c is Code.Ldfld or Code.Stfld) == 1,
                mode + " exactly one CLR field access");
            Check(!instructions.Contains(Code.Newobj) && !instructions.Contains(Code.Castclass),
                mode + " no allocation or new runtime cast");
            if (mode.StartsWith("before-", StringComparison.Ordinal))
                Check(Array.FindIndex(instructions, c => c == Code.Call) < Array.FindIndex(instructions, c => c is Code.Ldfld or Code.Stfld),
                    mode + " earlier effect executes before receiver check");
            _names[mode] = (probe.FullName, owner.FullName, f.Store, f.Struct);
        }
        internal int Run()
        {
            using var stream = new MemoryStream(); _assembly.Write(stream);
            Assembly assembly = Assembly.Load(stream.ToArray()); int count = 0;
            foreach (var (mode, spec) in _names)
            {
                Type probe = assembly.GetType(spec.Probe, true)!, ownerType = assembly.GetType(spec.Owner, true)!;
                MethodInfo method = probe.GetMethod("Run")!; FieldInfo data = ownerType.GetField("Data")!;
                object owner = Activator.CreateInstance(ownerType)!;
                object initial = data.FieldType == typeof(int) ? (object)unchecked((int)0xAABBCCDD) :
                    data.FieldType == typeof(long) ? unchecked((long)0xFEDCBA9876543210UL) : new object();
                object replacement = data.FieldType == typeof(int) ? (object)0x12345678 :
                    data.FieldType == typeof(long) ? 0x1020304050607080L : new object();
                data.SetValue(owner, initial);
                object?[] arguments = spec.Store ? [owner, replacement] : [owner];
                object? result = method.Invoke(null, arguments); count++;
                object? observed = spec.Store ? data.GetValue(arguments[0]) : result;
                object? expected = spec.Store ? mode == "store-null" ? null : replacement : initial;
                Check(data.FieldType == typeof(object) ? ReferenceEquals(observed, expected) : Equals(observed, expected),
                    mode + " CLR preserves exact field identity/bits/reference");
                if (!spec.Struct)
                {
                    probe.GetField("Calls")!.SetValue(null, 0);
                    try { method.Invoke(null, spec.Store ? [null, replacement] : [null]); throw new Exception("missing null exception " + mode); }
                    catch (TargetInvocationException e) when (e.InnerException is NullReferenceException) { count++; }
                    Check((int)probe.GetField("Calls")!.GetValue(null)! == (mode.StartsWith("before-", StringComparison.Ordinal) ? 1 : 0),
                        mode + " null check preserves prior effects");
                }
            }
            return count;
        }
        public void Dispose() { _assembly.Dispose(); _core.Dispose(); }
    }
}
