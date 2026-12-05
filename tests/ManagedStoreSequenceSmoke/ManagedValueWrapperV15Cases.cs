using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ManagedValueWrapperV15Cases
{
    private static int _checks;
    private static void Check(bool ok, string message)
    { if (!ok) throw new InvalidOperationException(message); _checks++; }

    private sealed class Types
    {
        internal readonly SigFactory Sigs = new();
        internal readonly TypeDef Value, Wrapper, Reference;
        internal readonly FieldDef Field;
        internal readonly TypeLayout ValueLayout, WrapperLayout;
        internal Types()
        {
            var assembly = new AssemblyModel { Name = "OriginalValueWrapperProof" };
            Reference = new TypeDef { Index = 1, Name = "Source", Assembly = assembly };
            Reference.Sig = Sigs.TypeDef(Reference);
            Value = new TypeDef { Index = 2, Name = "Value", Assembly = assembly,
                IsValueType = true, Flags = TypeDef.BeforeFieldInit | TypeDef.Sealed | 1 };
            Value.Sig = Sigs.TypeDef(Value);
            Wrapper = new TypeDef { Index = 3, Name = "Wrapper", Assembly = assembly,
                IsValueType = true, Flags = TypeDef.BeforeFieldInit | TypeDef.Sealed | 1 };
            Wrapper.Sig = Sigs.TypeDef(Wrapper);
            Field = new FieldDef { Index = 3, Name = "value", DeclaringType = Wrapper, Type = Value.Sig, Attrs = 33 };
            Wrapper.Fields = [Field];
            var reference = new FieldDef { Index = 1, Name = "source", DeclaringType = Value, Type = Reference.Sig, Attrs = 33 };
            var token = new FieldDef { Index = 2, Name = "token", DeclaringType = Value, Type = Sigs.Primitive(Il2CppTypeEnum.I2), Attrs = 33 };
            Value.Fields = [reference, token];
            ValueLayout = new TypeLayout { Known = true, Size = 16, Align = 8, DataSize = 10,
                Fields = [new(reference, reference.Type, 0, 8), new(token, token.Type, 8, 2)] };
            WrapperLayout = new TypeLayout { Known = true, Size = 16, Align = 8, DataSize = 16,
                Fields = [new(Field, Value.Sig, 0, 16)] };
        }
        internal bool Layout() => Arm64ManagedValueWrapper.LayoutContract(Wrapper, Value, Field, WrapperLayout, ValueLayout);
        internal MethodAbi Abi(bool constructor)
        {
            MethodAbi abi = new() { Known = true, Return = constructor ? ReturnKind.Void : ReturnKind.StructInRegisterPair,
                ReturnType = constructor ? Sigs.Primitive(Il2CppTypeEnum.Void) : Wrapper.Sig,
                ReturnSize = constructor ? 0 : 16 };
            abi.Params.Add(new(ParamRole.This, -1, constructor ? Wrapper.Sig : Value.Sig, PassKind.Integer, 0, false, 8));
            if (constructor) abi.Params.Add(new(ParamRole.Argument, 0, Sigs.ByRef(Value.Sig), PassKind.Integer, 1, false, 8));
            abi.Params.Add(new(ParamRole.MethodInfo, -1, null, PassKind.Integer, constructor ? 2 : 1, false, 8));
            return abi;
        }
        internal bool Abi(MethodAbi abi, bool constructor) =>
            Arm64ManagedValueWrapper.AbiContract(abi, constructor, Wrapper.Sig, Value.Sig, RegisterModel.Arm64);
    }

    internal static void Run()
    {
        // Complete original functions, not fragments extracted around a marker.
        uint[] constructor = [0x3DC00020, 0xAA1F03E1, 0x3D800000, 0x176740F0];
        uint[] factory = [0xD10083FF, 0xF9000BFE, 0x3DC00000, 0x910003E0, 0xAA1F03E1,
            0x3D8003E0, 0x97674EF8, 0xA94007E0, 0xF9400BFE, 0x910083FF, 0xD65F03C0];
        bool Mark(ulong target) => target == 0x1F2D6F8;
        Check(Arm64ManagedValueWrapper.ConstructorWords(constructor, 0x455D32C, Mark), "original complete in-byref wrapper constructor");
        Check(Arm64ManagedValueWrapper.FactoryWords(factory, 0x4559B00, Mark), "original complete stack-return wrapper factory");
        Check(!Arm64ManagedValueWrapper.ConstructorWords(constructor, 0x455D32C, _ => false), "unproven GC helper cannot disappear");
        Check(!Arm64ManagedValueWrapper.FactoryWords(factory, 0x4559B00, _ => false), "factory requires a proven mark-only helper");
        Check(!Arm64ManagedValueWrapper.ConstructorWords([.. constructor, 0xD503201F], 0x455D32C, Mark), "extra constructor instruction is not ignored");
        Check(!Arm64ManagedValueWrapper.FactoryWords(factory[..^1], 0x4559B00, Mark), "complete factory extent and return are required");
        for (int i = 0; i < constructor.Length; i++)
        {
            uint[] changed = (uint[])constructor.Clone(); changed[i] ^= 1;
            Check(!Arm64ManagedValueWrapper.ConstructorWords(changed, 0x455D32C, Mark), "constructor changed source/destination/marker instruction " + i);
        }
        for (int i = 0; i < factory.Length; i++)
        {
            uint[] changed = (uint[])factory.Clone(); changed[i] ^= 1;
            Check(!Arm64ManagedValueWrapper.FactoryWords(changed, 0x4559B00, Mark), "factory changed frame/copy/call/result instruction " + i);
        }
        Check(new Types().Layout(), "complete readonly managed value layout");
        void RejectLayout(string why, Action<Types> change)
        { var f = new Types(); change(f); Check(!f.Layout(), why); }
        RejectLayout("incomplete wrapper layout", f => f.WrapperLayout.Known = false);
        RejectLayout("partial wrapper field", f => f.WrapperLayout.Fields[0] = f.WrapperLayout.Fields[0] with { Size = 8 });
        RejectLayout("wrong wrapper field offset", f => f.WrapperLayout.Fields[0] = f.WrapperLayout.Fields[0] with { Offset = 8 });
        RejectLayout("extra wrapper instance field", f => f.Wrapper.Fields = [f.Field, f.Field]);
        RejectLayout("writable wrapper is outside this readonly proof", f => f.Field.Attrs = (ushort)(f.Field.Attrs & ~FieldDef.InitOnly));
        RejectLayout("constructor could trigger unproved wrapper initializer", f => f.Wrapper.HasStaticConstructor = true);
        RejectLayout("strict initializer source is outside original factory contract", f => f.Value.Flags &= ~TypeDef.BeforeFieldInit);
        RejectLayout("open wrapper type", f => f.Wrapper.GenericParameters = [new GenericParam { Index = 9, Position = 0 }]);
        RejectLayout("explicit value overlap", f => f.Value.Flags |= TypeDef.ExplicitLayout);
        RejectLayout("scalar slot offset differs", f => f.ValueLayout.Fields[1] = f.ValueLayout.Fields[1] with { Offset = 10 });
        RejectLayout("wrong full value extent", f => f.ValueLayout.Size = 24);
        foreach (bool ctor in new[] { true, false })
        {
            var f = new Types(); Check(f.Abi(f.Abi(ctor), ctor), "exact physical ABI " + ctor);
            void RejectAbi(string why, Action<MethodAbi> change)
            { MethodAbi abi = f.Abi(ctor); change(abi); Check(!f.Abi(abi, ctor), why + " " + ctor); }
            RejectAbi("unknown ABI", a => a.Known = false);
            RejectAbi("fully shared body", a => a.UsesFullySharedRuntime = true);
            RejectAbi("hidden shared return buffer", a => a.UsesFullySharedReturnBuffer = true);
            RejectAbi("wrong this register", a => a.Params[0] = a.Params[0] with { Position = 3 });
            RejectAbi("wrong trailing MethodInfo register", a => a.Params[^1] = a.Params[^1] with { Position = 5 });
            RejectAbi("extra physical argument", a => a.Params.Add(a.Params[^1]));
        }
        var constructorTypes = new Types(); MethodAbi byValue = constructorTypes.Abi(true);
        byValue.Params[1] = byValue.Params[1] with { Type = constructorTypes.Value.Sig };
        Check(!constructorTypes.Abi(byValue, true), "original constructor cannot change from in-byref to by-value");
        var factoryTypes = new Types(); MethodAbi hfa = factoryTypes.Abi(false); hfa.Return = ReturnKind.FloatAggregate;
        Check(!factoryTypes.Abi(hfa, false), "integer pair cannot be replaced by FP/HFA return");
        Console.WriteLine("v15 exact original managed value-wrapper proof checks=" + _checks + "; no original semantic credit");
    }
}
