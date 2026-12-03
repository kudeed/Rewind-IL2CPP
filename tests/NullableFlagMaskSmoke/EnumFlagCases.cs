using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class EnumFlagCases
{
    private static int _checks, _negative, _builders, _runtime;
    private static void Check(bool condition, string reason)
    { _checks++; if (!condition) throw new InvalidOperationException(reason); }

    internal static void Run()
    {
        var baseline = new EnumFixture();
        Check(baseline.Prove(), "canonical shared Int32Enum getter must prove the exact leading byte");
        HCall call = baseline.Read() ?? throw new InvalidOperationException("normal flag proof did not use the enum witness");
        Check(ReferenceEquals(call.This, baseline.Value) && ReferenceEquals(call.Method, baseline.Getter) &&
            ReferenceEquals(call.DeclaringType, baseline.Type), "keep actual closed enum and source identity");
        void Reject(string reason, Action<EnumFixture> change)
        {
            var f = new EnumFixture(); Check(f.Prove(), "negative fixture starts from a valid witness");
            change(f); Check(!f.Prove(), reason); _negative++;
        }
        Reject("foreign enum declaration", f => f.Payload.Index = 100);
        Reject("cached underlying type changed", f => f.Payload.EnumUnderlyingType = f.Model.Sigs.Primitive(Il2CppTypeEnum.U4));
        Reject("raw enum field type changed", f => f.Payload.Fields[0].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4));
        Reject("raw enum field offset changed", f => f.Payload.Fields[0].Offset = 20);
        Reject("missing enum storage field", f => f.Payload.Fields = []);
        Reject("extra enum storage field", f => f.Payload.Fields = [f.Payload.Fields[0], f.Payload.Fields[0]]);
        Reject("enum base changed", f => f.Payload.BaseType = f.ValueType.Sig);
        Reject("enum packing changed", f => f.Payload.PackingSize = 1);
        Reject("enum flag removed", f => f.Payload.IsEnum = false);
        Reject("byref-like enum", f => f.Payload.IsByRefLike = true);
        Reject("generic enum", f => f.Payload.GenericParameters = f.Owner.GenericParameters);
        Reject("shared name spoof", f => f.Shared.Name = "OtherEnum");
        Reject("shared assembly spoof", f => f.Shared.Assembly = f.Payload.Assembly);
        Reject("shared underlying mismatch", f => f.Shared.EnumUnderlyingType = f.Model.Sigs.Primitive(Il2CppTypeEnum.U4));
        Reject("shared offset mismatch", f => f.Shared.Fields[0].Offset = 20);
        Reject("missing shared instance", f => f.Model.MethodInsts = []);
        Reject("uncompiled witness", f => f.Instance.Address = 0);
        Reject("wrong getter instance", f => f.Instance.Method = f.Caller);
        Reject("open witness argument", f => f.Instance.ClassArguments = [f.Model.Sigs.GenericParam(f.Parameter)]);
        Reject("method generic witness", f => f.Instance.MethodArguments = [f.Payload.Sig]);
        Reject("direct closed native body cannot borrow sharing", f => f.ExactInstance.Address = 0x1000);
        Reject("missing original exact metadata spec", f => f.Model.MethodInsts = [f.Instance]);
        Reject("uncompiled spec has noncanonical same-key argument", f => f.ExactInstance.ClassArguments = [new TypeDefSig(f.Payload)]);
        Reject("uncompiled spec has method generic arguments", f => f.ExactInstance.MethodArguments = [f.Payload.Sig]);
        Reject("different witness body addresses", f => f.Model.MethodInsts =
            [f.ExactInstance, f.Instance, new MethodInst { Method = f.Getter, ClassArguments = [f.Shared.Sig], Address = 0x1004 }]);
        Reject("wrong getter byte", f => f.Image.Word(0, 0x39400400));
        Reject("getter has no return", f => f.Image.Word(1, 0xd61f0020));
        Reject("getter static", f => f.Getter.Flags |= MethodDef.Static);
        Reject("getter virtual", f => f.Getter.Flags |= MethodDef.Virtual);
        Reject("getter parameter", f => f.Getter.Parameters = [new ParamDef { Type = f.Type }]);
        Reject("getter return mismatch", f => f.Getter.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4));
        Reject("getter raw declaration mismatch", f => f.Model.Metadata.Methods[0].Flags ^= 1);
        Reject("property no longer bound", f => f.Owner.Properties = []);
        Reject("generic owner mismatch", f => f.Parameter.OwnerType = f.Shared);
        Reject("missing canonical generic entry", f => f.Model.GenericParams = []);
        Reject("raw type now byref", f => f.Model.Binary.Types[f.Payload.Index].ByRef = true);
        Reject("raw type names another enum", f => f.Model.Binary.Types[f.Payload.Index].DefinitionIndex = f.Shared.Index);
        Reject("raw type no longer value type", f => f.Model.Binary.Types[f.Payload.Index].Type = Il2CppTypeEnum.Class);
        Reject("raw enum declaration changed", f => f.Model.Metadata.Types[f.Payload.Index].Bitfield = 1);
        Reject("raw nullable declaration changed", f => f.Model.Metadata.Types[f.Owner.Index].Flags ^= 1);
        Reject("cached flag offset changed", f => f.Layouts.Of(f.Type).Fields[0] =
            f.Layouts.Of(f.Type).Fields[0] with { Offset = 1 });
        Reject("cached payload width changed", f => f.Layouts.Of(f.Type).Fields[1] =
            f.Layouts.Of(f.Type).Fields[1] with { Size = 8 });
        Reject("fresh flag declaration changed", f => f.Owner.Fields[0].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.U1));
        Reject("fresh payload generic changed", f => f.Owner.Fields[1].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4));
        Reject("closed layout declaration order changed", f => f.Owner.Fields = f.Owner.Fields.Reverse().ToArray());
        Reject("nullable is explicit rather than sequential", f => { f.Owner.Flags = (f.Owner.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout; f.Model.Metadata.Types[0].Flags = f.Owner.Flags; });
        Reject("nullable packing changed", f => f.Owner.PackingSize = 1);
        Reject("raw getter return index changed", f => f.Model.Metadata.Methods[0].ReturnType = 10);
        Reject("cached raw getter return descriptor changed", f => { _ = f.Model.TypeAt(7); f.Model.Binary.Types[7].Type = Il2CppTypeEnum.I8; });
        Reject("raw getter token changed", f => f.Model.Metadata.Methods[0].Token = 1);
        Reject("raw getter becomes generic", f => f.Model.Metadata.Methods[0].GenericContainerIndex = 0);
        Reject("raw enum field type index changed", f => f.Model.Metadata.Fields[3].TypeIndex = 7);
        Reject("cached raw enum storage descriptor changed", f => { _ = f.Model.TypeAt(10); f.Model.Binary.Types[10].Type = Il2CppTypeEnum.I8; });
        Reject("raw enum storage attributes changed", f => f.Model.Binary.Types[10].Attrs = 1);
        Reject("raw field token changed", f => f.Model.Metadata.Fields[3].Token = 1);
        Reject("raw enum owner field range changed", f => f.Model.Metadata.Types[5].FieldStart = 4);
        Reject("raw nullable flag descriptor changed", f => f.Model.Binary.Types[8].Type = Il2CppTypeEnum.U1);
        Reject("raw nullable payload generic index changed", f => f.Model.Binary.Types[9].DefinitionIndex = 1);
        Reject("raw nullable generic owner changed", f => f.Model.Metadata.GenericContainers[0].OwnerIndex = 1);
        Reject("raw nullable generic parameter flags changed", f => f.Model.Metadata.GenericParameters[0].Flags = 0);
        EmitAndRun();
        Console.WriteLine($"NULLABLE_ENUM_FLAG_PASS positive=1 negative={_negative} full_builders={_builders} whole_clr={_runtime} checks={_checks}; original_hits_not_claimed");
    }

    private sealed class EnumFixture
    {
        internal readonly Il2CppModel Model;
        internal readonly EnumImage Image = new();
        internal readonly TypeDef Owner, Payload, Shared, EnumBase, ValueType, Object, Host;
        internal readonly GenericParam Parameter;
        internal readonly GenericInstSig Type;
        internal readonly MethodDef Getter, Caller, Producer, Marker;
        internal readonly MethodInst Instance, ExactInstance;
        internal readonly LayoutCalculator Layouts;
        internal readonly HArg Value;
        internal EnumFixture()
        {
            const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(hidden, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(hidden, null,
                [typeof(Rewind.Binary.NativeImage), typeof(int)], null)!.Invoke([Image, MetaVersion.V31_1]);
            Model = new(Image, metadata, binary);
            var core = new AssemblyModel { Name = "mscorlib" };
            var game = new AssemblyModel { Name = "NullableFlagMaskSmoke" };
            TypeDef Define(int index, string name, bool value = false, bool enumeration = false) =>
                new() { Index = index, Name = name, Namespace = index == 5 || index == 6 ? "" : "System",
                    Assembly = index == 5 || index == 6 ? game : core, Flags = 1,
                    IsValueType = value, IsEnum = enumeration };
            Owner = Define(0, "Nullable`1", true); Owner.Flags |= TypeDef.SequentialLayout;
            EnumBase = Define(1, "Enum"); ValueType = Define(2, "ValueType"); Object = Define(3, "Object");
            Shared = Define(4, "Int32Enum", true, true); Payload = Define(5, "NullableEnumProbe", true, true);
            Host = Define(6, "EnumFlagHost");
            Model.Types = [Owner, EnumBase, ValueType, Object, Shared, Payload, Host];
            foreach (TypeDef t in Model.Types) t.Sig = Model.Sigs.TypeDef(t);
            EnumBase.BaseType = ValueType.Sig; ValueType.BaseType = Object.Sig; Owner.BaseType = ValueType.Sig;
            Shared.BaseType = Payload.BaseType = EnumBase.Sig; Host.BaseType = Object.Sig;
            Shared.EnumUnderlyingType = Payload.EnumUnderlyingType = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            Shared.Sizes = Payload.Sizes = new RawTypeSizes(20, 4, 0, 0);
            Parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Owner,
                Flags = GenericParam.NotNullableValueTypeConstraint | GenericParam.DefaultConstructorConstraint };
            Owner.GenericParameters = [Parameter]; Model.GenericParams = [Parameter];
            Type = Model.Sigs.GenericInst(Owner, [Payload.Sig]); Value = new HArg(0) { Type = Type };
            FieldDef Field(int index, TypeDef owner, string name, TypeSig type, int offset, ushort attrs) =>
                new() { Index = index, DeclaringType = owner, Name = name, Type = type, Offset = offset, Attrs = attrs };
            Owner.Fields = [Field(0, Owner, "hasValue", Model.Sigs.Primitive(Il2CppTypeEnum.Boolean), 0, 1),
                Field(1, Owner, "value", Model.Sigs.GenericParam(Parameter), 0, 1)];
            Shared.Fields = [Field(2, Shared, "value__", Shared.EnumUnderlyingType!, 16, 6)];
            Payload.Fields = [Field(3, Payload, "value__", Payload.EnumUnderlyingType!, 16, 6)];
            Model.Fields = [.. Owner.Fields, .. Shared.Fields, .. Payload.Fields];
            Getter = new MethodDef { Index = 0, DeclaringType = Owner, Name = "get_HasValue", Flags = 6,
                ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean) };
            Caller = new MethodDef { Index = 1, DeclaringType = Host, Name = "Test", Address = 0x2000,
                Flags = MethodDef.Static | 6, ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.U8),
                Parameters = [new ParamDef { Index = 0, Position = 0, Name = "value", Type = Type }] };
            Producer = new MethodDef { Index = 2, DeclaringType = Host, Name = "Produce", Address = 0x3000,
                Flags = MethodDef.Static | 6, ReturnType = Type,
                Parameters = [new ParamDef { Index = 1, Position = 0, Name = "value", Type = Type }] };
            Marker = new MethodDef { Index = 3, DeclaringType = Host, Name = "Mark", Address = 0x4000,
                Flags = MethodDef.Static | 6, ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void) };
            Owner.Methods = [Getter]; Host.Methods = [Caller, Producer, Marker];
            Owner.Properties = [new PropertyDef { Name = "HasValue", DeclaringType = Owner, Getter = Getter }];
            Model.Methods = [Getter, Caller, Producer, Marker]; Model.Parameters = [.. Caller.Parameters, .. Producer.Parameters];
            core.Types = Model.Types.Where(t => ReferenceEquals(t.Assembly, core)).ToList();
            game.Types = Model.Types.Where(t => ReferenceEquals(t.Assembly, game)).ToList(); Model.Assemblies = [core, game];
            Instance = new MethodInst { Method = Getter, ClassArguments = [Shared.Sig], Address = 0x1000 };
            ExactInstance = new MethodInst { Method = Getter, ClassArguments = [Payload.Sig], Address = 0 };
            Model.MethodInsts = [ExactInstance, Instance]; Model.InstsByAddress[Instance.Address] = [Instance];
            Model.MethodsByAddress[Producer.Address] = [Producer]; Model.MethodsByAddress[Marker.Address] = [Marker];
            metadata.Types = Model.Types.Select(t => new TypeDefRow { Flags = t.Flags, ByvalTypeIndex = t.Index,
                Bitfield = (t.IsValueType ? 1u : 0) | (t.IsEnum ? 2u : 0),
                ParentIndex = t.BaseType?.Definition?.Index ?? -1, GenericContainerIndex = t == Owner ? 0 : -1,
                FieldStart = t == Shared ? 2 : t == Payload ? 3 : 0, FieldCount = (ushort)t.Fields.Length }).ToArray();
            metadata.Methods = Model.Methods.Select(m => new MethodDefRow { DeclaringType = m.DeclaringType.Index,
                Flags = m.Flags, ParameterCount = (ushort)m.Parameters.Length, GenericContainerIndex = -1, ReturnType = 7 }).ToArray();
            metadata.Fields = new[] { 8, 9, 10, 10 }.Select(i => new FieldDefRow { TypeIndex = i }).ToArray();
            metadata.GenericParameters = [new GenericParameterRow { OwnerIndex = 0, Num = 0, Flags = Parameter.Flags }];
            metadata.GenericContainers = [new GenericContainerRow { OwnerIndex = 0, TypeArgc = 1, GenericParameterStart = 0 }];
            foreach (TypeDef t in Model.Types) binary.Types.Add(new RawType { Type = t.IsValueType ?
                Il2CppTypeEnum.ValueType : Il2CppTypeEnum.Class, DefinitionIndex = t.Index });
            binary.Types.Add(new RawType { Type = Il2CppTypeEnum.Boolean });
            binary.Types.Add(new RawType { Type = Il2CppTypeEnum.Boolean, Attrs = 1 });
            binary.Types.Add(new RawType { Type = Il2CppTypeEnum.Var, DefinitionIndex = 0, Attrs = 1 });
            binary.Types.Add(new RawType { Type = Il2CppTypeEnum.I4, Attrs = 6 });
            typeof(Il2CppModel).GetField("_sigByTypeIndex", hidden)!.SetValue(Model, new TypeSig?[binary.Types.Count]);
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", hidden)!.GetValue(Model)!;
            foreach (TypeDef t in Model.Types) names.Add(t.ReflectionName, t);
            Layouts = new(Model); _ = Layouts.Of(Type); _ = Layouts.Of(Model.Sigs.GenericInst(Owner, [Shared.Sig]));
        }
        internal bool Prove() => NullableEnumFlagGetter.Prove(Model, Type, Getter, Layouts.Of);
        internal HCall? Read() => NullableFlagMask.Read(Value, Layouts.Of, Model.Sigs,
            _ => Model.MethodInsts, (a, offset) => HirBuilder.NullableFlagGetterCode(Image, a, offset),
            i => i == 0 ? Type : null, (type, getter) => NullableEnumFlagGetter.Prove(Model, type, getter, Layouts.Of));
        internal HMethod Build(VT width, bool effectful, bool boolean)
        {
            Caller.ReturnType = Model.Sigs.Primitive(boolean ? Il2CppTypeEnum.Boolean : Il2CppTypeEnum.U8);
            var f = new Function { Address = 0x2000, End = 0x2100, Regs = RegisterModel.Arm64 };
            var b = new Block { Id = 0, Start = f.Address, End = f.End }; f.Blocks.Add(b);
            Node input = f.NewNode(Op.Param, VT.I64, null); input.Imm = 0; f.Params[0] = input;
            Node Const(long value, VT type) { Node n = f.NewNode(Op.Const, type, null); n.Imm = value; return n; }
            Node Add(Op op, VT type, params Node[] inputs)
            { Node n = f.NewNode(op, type, b, inputs); n.Addr = b.Start + 4 * (ulong)b.Nodes.Count; b.Nodes.Add(n); return n; }
            Node carrier = input;
            if (effectful)
            {
                Node source = Add(Op.Call, VT.None, input);
                source.Aux = new CallInfo { Target = Producer.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
                carrier = Add(Op.Proj, VT.I64, source); carrier.Imm = CallResult.IntReturn;
            }
            Node marker = Add(Op.Call, VT.None); marker.Aux = new CallInfo { Target = Marker.Address, Slots = [] };
            Node narrow = width == VT.I32 ? Add(Op.Trunc, VT.I32, carrier) : carrier;
            Node masked = Add(Op.And, width, narrow, Const(255, width));
            Node result = boolean ? Add(Op.CmpNe, VT.I1, masked, Const(0, width)) :
                width == VT.I32 ? Add(Op.ZExt, VT.I64, masked) : masked;
            Add(Op.Return, VT.None, result);
            var p = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            HMethod body = new HirBuilder(p, new LiftedMethod { Method = Caller, Function = f,
                Abi = p.Abi.For(Caller, [], []), Normalization = new NormalizeResult() }).Build();
            _builders++;
            Check(body.Problems.Count == 0, "normal full builder kept an unresolved nullable marker: " + string.Join("; ", body.Problems));
            return body;
        }
    }

    private sealed class EnumImage : Rewind.Binary.NativeImage
    {
        public override Rewind.Binary.ImageFormat Format => Rewind.Binary.ImageFormat.Elf;
        internal EnumImage()
        {
            Arch = Rewind.Binary.CpuArch.Arm64; Os = Rewind.Binary.TargetOs.Android; PointerSize = 8;
            MemoryBase = 0x1000; Memory = new byte[8];
            Sections.Add(new Rewind.Binary.ImageSection(".text", MemoryBase, 8,
                Rewind.Binary.SectionFlags.Read | Rewind.Binary.SectionFlags.Execute));
            Word(0, 0x39400000); Word(1, 0xd65f03c0);
        }
        internal void Word(int index, uint word) =>
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(index * 4, 4), word);
    }
}
public enum NullableEnumProbe { Zero, Negative = -1, High = int.MaxValue }
