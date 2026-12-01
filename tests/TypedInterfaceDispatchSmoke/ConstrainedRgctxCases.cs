using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Source-only cases for the encoded constrained contract. These do not assert that the native helper or
// a virtual dispatch has been recovered: retaining metadata identity is a prerequisite to that proof.
internal static class ConstrainedRgctxCases
{
    internal static void Run()
    {
        HashSet<GenericParam>? saved = HirBuilder.OwnParameters;
        try
        {
            HirBuilder.OwnParameters = null;
            ModelDecoding();
            ContextInflation();
        }
        finally { HirBuilder.OwnParameters = saved; }
        Console.WriteLine("constrained RGCTX identity cases: " + Program.Checks + " total checks");
    }

    private static uint Encoded(UsageKind kind, int index) => ((uint)kind << 29) | ((uint)index << 1);

    private static void ModelDecoding()
    {
        var f = new Fixture(Result.Void);
        f.Model.Binary.Types.Add(new RawType { Type = Il2CppTypeEnum.Class, DefinitionIndex = f.Receiver.Index });
        var referenced = new MethodInst { SpecIndex = 0, Method = f.Implementation };
        f.Model.MethodInsts = [referenced];
        uint directToken = Encoded(UsageKind.MethodDef, f.Invoke.Index);
        uint refToken = Encoded(UsageKind.MethodRef, 0);
        uint wrongKind = Encoded(UsageKind.StringLiteral, 0);
        uint badDef = Encoded(UsageKind.MethodDef, f.Model.Methods.Length);
        uint badRef = Encoded(UsageKind.MethodRef, f.Model.MethodInsts.Length);
        const uint owner = 0x06000003;
        f.Model.Binary.Modules =
        [
            new RawCodeGenModule
            {
                Name = "TypedDispatchFixture.dll", RgctxRanges = [new(owner, 0, 8)],
                Rgctxs =
                [
                    new(RgctxKind.Constrained, 0, directToken),
                    new(RgctxKind.Constrained, 0, refToken),
                    new(RgctxKind.Constrained, 0, wrongKind),
                    new(RgctxKind.Constrained, 0, badDef),
                    new(RgctxKind.Constrained, 0, badRef),
                    new(RgctxKind.Constrained, 0, 0),
                    new(RgctxKind.Constrained, -1, directToken),
                    new(RgctxKind.Method, 0, 0),
                ],
            },
        ];
        IReadOnlyList<RgctxItem> items = f.Model.RgctxOf("TypedDispatchFixture.dll", owner);
        Program.Check(items.Count == 8, "the declared range must survive model resolution");
        Program.Check(ReferenceEquals(items[0].Method?.Method, f.Invoke) &&
            items[0].Method?.SpecIndex == -1 && items[0].EncodedMethod == directToken,
            "MethodDef must use the definition table and retain its encoded identity");
        Program.Check(ReferenceEquals(items[1].Method, referenced) && items[1].EncodedMethod == refToken,
            "MethodRef must retain the exact method-spec instance");
        foreach (int index in new[] { 2, 3, 4, 5 })
        {
            Program.Check(items[index].Method == null && ReferenceEquals(items[index].Type, f.Receiver.Sig),
                "invalid constrained method identity must leave the valid type descriptor");
            SConstrained descriptor = RequireDescriptor(Value(f, new SRgctx(items, [], []), index));
            Program.Check(descriptor.Contract == null && descriptor.EncodedMethod == items[index].EncodedMethod,
                "an unresolved encoded method must remain unresolved through HIR");
        }
        Program.Check(items[6].Type == null && ReferenceEquals(items[6].Method?.Method, f.Invoke),
            "missing constrained type must not silently change the method identity");
        Program.Check(Value(f, new SRgctx(items, [], []), 6) is not SConstrained,
            "a method identity alone cannot invent the constrained receiver type");
        Program.Check(ReferenceEquals(items[7].Method, referenced) && items[7].EncodedMethod == 0,
            "ordinary method-spec context entries retain their previous resolution");
        SConstrained direct = RequireDescriptor(Value(f, new SRgctx(items, [], []), 0));
        Program.Check(ReferenceEquals(direct.Contract?.Method, f.Invoke) &&
            direct.Contract?.ClassArguments.Length == 0 && direct.Contract?.MethodArguments.Length == 0,
            "a non-generic MethodDef is an exact bound contract, not an implementation target");
        Program.Check(Value(f, new SRgctx(items, [], []), -1) is not SConstrained &&
            Value(f, new SRgctx(items, [], []), items.Count) is not SConstrained,
            "out-of-range RGCTX indexes cannot manufacture descriptors");
    }

    private static void ContextInflation()
    {
        var f = new Fixture(Result.Void);
        var ownerParameter = new GenericParam { Index = 100, Position = 0, Name = "TOwner", OwnerType = f.Interface };
        var targetParameter = new GenericParam { Index = 101, Position = 0, Name = "TMethod",
            IsMethodParameter = true, OwnerMethod = f.Invoke };
        f.Interface.GenericParameters = [ownerParameter];
        f.Invoke.GenericParameters = [targetParameter];
        var callerClass = new GenericParam { Index = 102, Position = 0, Name = "TClass", OwnerType = f.Host };
        var callerMethod = new GenericParam { Index = 103, Position = 0, Name = "TState",
            IsMethodParameter = true, OwnerMethod = f.Caller };
        TypeSig classArgument = f.Model.Sigs.GenericParam(callerClass);
        TypeSig methodArgument = f.Model.Sigs.GenericParam(callerMethod);
        var open = new MethodInst { SpecIndex = 9, Method = f.Invoke,
            ClassArguments = [classArgument], MethodArguments = [methodArgument] };
        uint encoded = Encoded(UsageKind.MethodRef, 9);
        var item = new RgctxItem(RgctxKind.Constrained, methodArgument, open) { EncodedMethod = encoded };
        SConstrained closed = RequireDescriptor(Value(f, new SRgctx([item], [f.Payload.Sig], [f.Receiver.Sig]), 0));
        Program.Check(ReferenceEquals(closed.On, f.Receiver.Sig) &&
            ReferenceEquals(closed.Contract?.Method, f.Invoke) &&
            ReferenceEquals(closed.Contract?.ClassArguments.Single(), f.Payload.Sig) &&
            ReferenceEquals(closed.Contract?.MethodArguments.Single(), f.Receiver.Sig) &&
            closed.EncodedMethod == encoded,
            "both constrained type and method-spec arguments must inflate in the caller context");
        Program.Check(ReferenceEquals(open.ClassArguments[0], classArgument) &&
            ReferenceEquals(open.MethodArguments[0], methodArgument),
            "inflation must not mutate the cached definition-level method spec");

        foreach (MethodInst incomplete in new[]
        {
            new MethodInst { Method = f.Invoke },
            new MethodInst { Method = f.Invoke, ClassArguments = [f.Payload.Sig] },
            new MethodInst { Method = f.Invoke, MethodArguments = [f.Receiver.Sig] },
            new MethodInst { Method = f.Invoke, ClassArguments = [f.Payload.Sig, f.Payload.Sig],
                MethodArguments = [f.Receiver.Sig] },
        })
        {
            var unbound = new RgctxItem(RgctxKind.Constrained, f.Receiver.Sig, incomplete) { EncodedMethod = encoded };
            SConstrained kept = RequireDescriptor(Value(f, new SRgctx([unbound], [], []), 0));
            Program.Check(kept.Contract == null && ReferenceEquals(kept.On, f.Receiver.Sig) &&
                kept.EncodedMethod == encoded, "missing or excess generic arguments keep only the prior type proof");
        }

        var unresolved = item with { Type = f.Receiver.Sig };
        SConstrained foreign = RequireDescriptor(Value(f, new SRgctx([unresolved], [f.Payload.Sig], []), 0));
        Program.Check(foreign.Contract == null, "a foreign unbound generic parameter is not an exact contract");
        HirBuilder.OwnParameters = [callerMethod];
        SConstrained own = RequireDescriptor(Value(f, new SRgctx([item], [f.Payload.Sig], [methodArgument]), 0));
        Program.Check(ReferenceEquals(own.On, methodArgument) &&
            ReferenceEquals(own.Contract?.MethodArguments.Single(), methodArgument),
            "the current method's own parameter stays symbolic without inventing a concrete receiver");
        HirBuilder.OwnParameters = null;
    }

    private static SConstrained RequireDescriptor(Sem value)
    {
        Program.Check(value is SConstrained, "the prior constrained type descriptor must be preserved");
        return (SConstrained)value;
    }

    private static Sem Value(Fixture f, SRgctx context, int index)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod
        {
            Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult(),
        });
        MethodInfo method = typeof(HirBuilder).GetMethod("RgctxValue", Fixture.Private)!;
        return (Sem)method.Invoke(builder, [context, index])!;
    }
}
