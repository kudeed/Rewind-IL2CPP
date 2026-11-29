using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ConstructorArgumentCases
{
    private static int _checks;
    private static void Check(bool ok, string why)
    { _checks++; if (!ok) throw new InvalidOperationException(why); }

    internal static int Run()
    {
        var f = new Fixture();
        TypeSig i8 = f.Context.Model.Sigs.Primitive(Il2CppTypeEnum.I8),
            i2 = f.Context.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        HExpr Local(TypeSig declared, TypeSig? annotation = null) =>
            new HLocal(f.Body.NewLocal(declared, "input")) { Type = annotation ?? declared };
        bool Accept(TypeSig expected, HExpr value) =>
            StructConstructorArguments.Compatible(f.Caller, expected, value, f.Context.Analysis);
        HExpr bad = Local(i8, f.Contract.Sig);
        Check(!Accept(f.Contract.Sig, bad), "an interface hint cannot change an Int64 local declaration");
        Check(!Accept(f.Contract.Sig, Local(i8)), "an unboxed integer is not an interface argument");
        Check(!Accept(f.Context.Object, Local(i8)), "object arguments require boxing for values");
        Check(!Accept(f.Contract.Sig, new HConst(7L, f.Contract.Sig)), "a reference hint cannot turn an integer literal into a reference");
        Check(!Accept(i2, new HConv(HConvKind.I2, bad) { Type = i2 }), "nested false local types cannot be hidden by a conversion");
        Check(!Accept(i2, new HConv(HConvKind.I8, Local(i8)) { Type = i2 }), "conversion kind determines its result, not its annotation");
        Check(!Accept(i2, new HConv(HConvKind.I2, Local(f.Pair.Sig)) { Type = i2 }), "a struct is not a numeric conversion operand");
        Check(!Accept(f.Contract.Sig, new HSelect(new HConst(true, f.Context.Bool), bad, new HArg(0) { Type = f.Contract.Sig })
            { Type = f.Contract.Sig }), "a nested branch cannot manufacture a reference");

        var source = f.Context.NewType("Source", "ArgumentFixture");
        var derived = f.Context.NewType("DerivedSource", "ArgumentFixture");
        source.Interfaces = [f.Contract.Sig]; derived.BaseType = source.Sig;
        Check(Accept(f.Contract.Sig, Local(f.Contract.Sig)), "exact interface argument");
        Check(Accept(f.Contract.Sig, Local(source.Sig)), "proven class implementation is assignable");
        Check(Accept(f.Contract.Sig, Local(derived.Sig)), "interface proof follows the declared base type");
        Check(Accept(source.Sig, Local(derived.Sig)), "declared reference base conversion remains valid");
        Check(Accept(f.Context.Object, Local(derived.Sig)), "a proven managed reference converts to object");
        Check(Accept(f.Context.String, new HConst("source", f.Context.String)), "exact primitive reference argument");
        Check(Accept(f.Contract.Sig, new HConst(null, f.Context.Object)), "null is assignable to a closed reference formal");
        Check(!Accept(f.Contract.Sig, Local(source.Sig, f.Contract.Sig)), "even a plausible hint must not replace the actual local declaration");
        Check(Accept(i2, new HConv(HConvKind.I2, Local(i8)) { Type = i2 }), "explicit integer narrowing remains valid");
        Check(Accept(i2, new HConst(7, i2)), "an integral constant fits the declared short");
        Check(!Accept(i2, new HConst(70000, i2)), "an out-of-range constant is not proof of a short argument");
        Check(!Accept(i2, new HConst(7L, i2)), "an Int64 literal needs an explicit narrow conversion");
        Check(!Accept(f.Contract.Sig, new HBinary(HBinaryOp.Or, Local(i8), new HConst(1L, i8)) { Type = f.Contract.Sig }),
            "numeric operator output cannot be annotated into a reference");

        f.Caller.Parameters[0].Type = i8;
        Check(!Accept(f.Contract.Sig, new HArg(0) { Type = f.Contract.Sig }), "caller parameter declaration wins over an argument hint");
        f.Caller.Parameters[0].Type = f.Contract.Sig;
        Check(Accept(f.Contract.Sig, new HArg(0) { Type = f.Contract.Sig }), "actual caller interface argument remains valid");

        var holder = f.Context.NewType("Holder", "ArgumentFixture");
        var field = new FieldDef { DeclaringType = holder, Type = i8, Name = "Bits", Attrs = 6 };
        Check(!Accept(f.Contract.Sig, new HField { Field = field, Object = Local(holder.Sig), Type = f.Contract.Sig }),
            "field declaration wins over an expression hint");
        var returnsBits = new MethodDef { DeclaringType = holder, Name = "Bits", ReturnType = i8, Flags = 6 | MethodDef.Static };
        Check(!Accept(f.Contract.Sig, new HCall { Method = returnsBits, Type = f.Contract.Sig }),
            "method return declaration wins over an expression hint");
        var identity = new MethodDef
        {
            DeclaringType = holder, Name = "Identity", ReturnType = f.Contract.Sig, Flags = 6 | MethodDef.Static,
            Parameters = [new() { Position = 0, Type = f.Contract.Sig }]
        };
        Check(!Accept(f.Contract.Sig, new HCall { Method = identity, Arguments = [bad], Type = f.Contract.Sig }),
            "nested call arguments must meet the called signature");
        Check(Accept(f.Contract.Sig, new HCall { Method = identity, Arguments = [Local(source.Sig)], Type = f.Contract.Sig }),
            "a complete call with an implemented interface parameter remains valid");

        var generic = f.Context.NewType("Holder`1", "ArgumentFixture");
        var parameter = new GenericParam { Index = 910, Position = 0, Name = "T", OwnerType = generic };
        generic.GenericParameters = [parameter];
        TypeSig t = f.Context.Model.Sigs.GenericParam(parameter);
        TypeSig closed = f.Context.Model.Sigs.GenericInst(generic, [f.Contract.Sig]);
        var genericField = new FieldDef { DeclaringType = generic, Type = t, Name = "Value", Attrs = 6 };
        Check(Accept(f.Contract.Sig, new HField { Field = genericField, Object = Local(closed), DeclaringType = closed, Type = f.Contract.Sig }),
            "field declaration is substituted through the exact generic owner");
        Check(!Accept(f.Contract.Sig, new HField { Field = genericField, Object = Local(closed), DeclaringType = holder.Sig, Type = f.Contract.Sig }),
            "a different declaring owner cannot supply generic field evidence");
        var genericMethod = new MethodDef { DeclaringType = generic, Name = "Get", ReturnType = t, Flags = 6 | MethodDef.Static };
        Check(Accept(f.Contract.Sig, new HCall { Method = genericMethod, DeclaringType = closed, Type = f.Contract.Sig }),
            "method return is substituted through the exact generic owner");
        Check(!Accept(f.Contract.Sig, new HCall { Method = genericMethod, Type = f.Contract.Sig }),
            "an open generic owner is not closed by an annotation");
        var methodParameter = new GenericParam { Index = 911, Position = 0, Name = "U", IsMethodParameter = true };
        TypeSig u = f.Context.Model.Sigs.GenericParam(methodParameter);
        var genericIdentity = new MethodDef
        {
            DeclaringType = holder, Name = "Identity", ReturnType = u, Flags = 6 | MethodDef.Static,
            GenericParameters = [methodParameter], Parameters = [new() { Position = 0, Type = u }]
        };
        methodParameter.OwnerMethod = genericIdentity;
        Check(Accept(f.Contract.Sig, new HCall { Method = genericIdentity, MethodArguments = [f.Contract.Sig],
            Arguments = [Local(source.Sig)], Type = f.Contract.Sig }), "closed method arguments determine the real return and parameter types");
        f.Caller.Parameters[0].Type = t;
        Check(!Accept(f.Contract.Sig, new HArg(0) { Type = f.Contract.Sig }), "an open caller signature cannot be replaced by an expression hint");
        f.Caller.Parameters[0].Type = f.Contract.Sig;

        var genericContract = f.Context.NewType("IContract`1", "ArgumentFixture");
        genericContract.Flags |= TypeDef.Interface | TypeDef.Abstract;
        var cp = new GenericParam { Index = 912, Position = 0, Name = "T", OwnerType = genericContract };
        genericContract.GenericParameters = [cp];
        genericContract.Interfaces = [f.Contract.Sig];
        generic.Interfaces = [f.Context.Model.Sigs.GenericInst(genericContract, [t])];
        TypeSig genericSource = f.Context.Model.Sigs.GenericInst(generic, [f.Context.Int]);
        TypeSig expectedGeneric = f.Context.Model.Sigs.GenericInst(genericContract, [f.Context.Int]);
        Check(Accept(expectedGeneric, Local(genericSource)), "closed generic interface implementation is substituted");
        Check(Accept(f.Contract.Sig, Local(genericSource)), "a closed generic interface may extend the non-generic contract");
        Check(!Accept(f.Context.Model.Sigs.GenericInst(genericContract, [f.Context.String]), Local(genericSource)),
            "different generic instantiations are not treated as the same interface");
        Check(!Accept(f.Contract.Sig, Local(generic.Sig)), "open definitions fail even when ContainsGenericParameter is false");
        Check(!Accept(f.Contract.Sig, new HOpaque("undefined") { Type = f.Contract.Sig }), "unresolved inputs remain rejected");

        foreach (string kind in new[] { "bad-local", "nested-local", "bad-arg", "bad-field", "bad-call", "bad-conversion", "good-interface", "good-narrowing" })
        {
            var current = new Fixture();
            HExpr original = current.Set(kind);
            StructFolding.Run(current.Body, current.Context.Analysis, current.Context.Pipeline);
            bool expected = kind.StartsWith("good-", StringComparison.Ordinal);
            Check(Expressions(current.Body).OfType<HNewObject>().Count(n => ReferenceEquals(n.Constructor, current.Constructor)) == (expected ? 1 : 0),
                kind + ": production synthesis applies the declared-argument gate");
            if (!expected)
                Check(Expressions(current.Body).Any(e => ReferenceEquals(e, original)), kind + ": original store value remains available to liveness");
        }

        foreach (var spec in new[]
        {
            (Name: "external-internal", Access: (ushort)3, SameAssembly: false, Hidden: false, Ctor: false),
            (Name: "external-private", Access: (ushort)1, SameAssembly: false, Hidden: false, Ctor: false),
            (Name: "external-public", Access: (ushort)6, SameAssembly: false, Hidden: false, Ctor: true),
            (Name: "same-assembly-internal", Access: (ushort)3, SameAssembly: true, Hidden: false, Ctor: true),
            (Name: "same-assembly-private-unrelated", Access: (ushort)1, SameAssembly: true, Hidden: false, Ctor: false),
            (Name: "external-hidden-owner", Access: (ushort)6, SameAssembly: false, Hidden: true, Ctor: false)
        })
        {
            var current = new Fixture();
            current.Constructor.Flags = (ushort)((current.Constructor.Flags & ~MethodDef.AccessMask) | spec.Access);
            if (spec.SameAssembly) current.Pair.Assembly = current.Caller.DeclaringType.Assembly;
            if (spec.Hidden) current.Pair.Flags &= ~TypeDef.VisibilityMask;
            current.Set("good-interface");
            StructFolding.Run(current.Body, current.Context.Analysis, current.Context.Pipeline);
            Check(Expressions(current.Body).OfType<HNewObject>().Any(n => ReferenceEquals(n.Constructor, current.Constructor)) == spec.Ctor,
                spec.Name + ": constructor and declaring type must be accessible from the actual caller");
        }

        var held = new Fixture();
        HVar[] raw = held.HeldCopy();
        StructFolding.Run(held.Body, held.Context.Analysis, held.Context.Pipeline);
        Check(!Expressions(held.Body).OfType<HNewObject>().Any(), "held raw parts must not become newly live constructor inputs");
        Check(held.Body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
            a.Target is HField target && ReferenceEquals(target.Field, held.Task) &&
            a.Value is HLocal local && ReferenceEquals(local.Variable, held.Source)), "the existing held-parts whole-copy fallback remains available");
        DeadStores.Run(held.Body);
        Check(!Expressions(held.Body).OfType<HLocal>().Any(l => raw.Contains(l.Variable)),
            "raw temporary stores disappear after the whole copy; no new numeric reads survive");
        return _checks;
    }

    private static IEnumerable<HExpr> Expressions(HMethod method)
    {
        var found = new List<HExpr>();
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements)) FinallyFolding.Visit(statement, found.Add);
        return found;
    }

    private sealed class Fixture
    {
        internal readonly FixtureContext Context = new();
        internal readonly TypeDef Contract, Pair, Wrapper, Host;
        internal readonly FieldDef First, Second, Task;
        internal readonly MethodDef Constructor, Caller;
        internal readonly HMethod Body;
        internal readonly HExpr Place;
        internal HVar? Source;
        private readonly TypeSig _short, _long;

        internal Fixture()
        {
            _short = Context.Model.Sigs.Primitive(Il2CppTypeEnum.I2); _long = Context.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            Contract = Context.NewType("IContract", "ArgumentFixture"); Contract.Flags |= TypeDef.Interface | TypeDef.Abstract;
            Pair = Context.NewType("Pair", "ArgumentFixture"); Wrapper = Context.NewType("Wrapper", "ArgumentFixture");
            Host = Context.NewType("Host", "ArgumentFixture");
            Pair.IsValueType = Wrapper.IsValueType = true;
            Pair.Flags = Wrapper.Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed;
            Pair.Sizes = Wrapper.Sizes = new RawTypeSizes(32, 16, 0, 0);
            First = new FieldDef { Index = 0, DeclaringType = Pair, Name = "Source", Type = Contract.Sig, Offset = 16, Attrs = 6 };
            Second = new FieldDef { Index = 1, DeclaringType = Pair, Name = "Token", Type = _short, Offset = 24, Attrs = 6 };
            Task = new FieldDef { Index = 2, DeclaringType = Wrapper, Name = "Task", Type = Pair.Sig, Offset = 16, Attrs = 6 };
            Pair.Fields = [First, Second]; Wrapper.Fields = [Task];
            Constructor = new MethodDef
            {
                Index = 0, Name = ".ctor", DeclaringType = Pair, ReturnType = Context.Void,
                Flags = 6 | MethodDef.SpecialName | MethodDef.RtSpecialName, Slot = MethodDef.InvalidSlot,
                Parameters = [new() { Position = 0, Type = Contract.Sig }, new() { Position = 1, Type = _short }]
            };
            Pair.Methods = [Constructor];
            Caller = new MethodDef
            {
                Index = 1, Name = "Probe", DeclaringType = Host, ReturnType = Context.Int, Flags = 6 | MethodDef.Static,
                Parameters = [new() { Position = 0, Type = Contract.Sig }, new() { Position = 1, Type = _short }]
            };
            Context.Model.Types = [Contract, Pair, Wrapper, Host];
            Context.Model.Methods = [Constructor, Caller]; Context.Model.Fields = [First, Second, Task];
            var self = new HArg(-1) { Type = Pair.Sig };
            var template = new HMethod { Method = Constructor, Blocks = [new HBlock { Id = 0, Statements =
                [new HAssign(Field(self, First), Arg(0)), new HAssign(Field(self, Second), Arg(1)), new HReturn(null)] }] };
            Context.Pipeline.Kept.Constructors[((Constructor, ""), RecoveryCache.Whole)] = new RecoveryCache.Body(template, 0, false);
            Body = new HMethod { Method = Caller, Blocks = [new HBlock { Id = 0 }] };
            Place = Field(Local(Body.NewLocal(Wrapper.Sig, "destination")), Task);
        }

        private HExpr Arg(int n) => new HArg(n) { Type = Constructor.Parameters[n].Type };
        private static HExpr Local(HVar variable, TypeSig? type = null) => new HLocal(variable) { Type = type ?? variable.Type };
        private static HExpr Field(HExpr owner, FieldDef field) => new HField
        { Object = owner, Field = field, DeclaringType = field.DeclaringType.Sig, Type = field.Type };

        internal HExpr Set(string kind)
        {
            HExpr bad = Local(Body.NewLocal(_long, "raw"), Contract.Sig), source = Arg(0), token = Arg(1);
            switch (kind)
            {
                case "bad-local": source = bad; break;
                case "nested-local": source = new HSelect(new HConst(true, Context.Bool), bad, source) { Type = Contract.Sig }; break;
                case "bad-arg": Caller.Parameters[0].Type = _long; break;
                case "bad-field":
                    var bits = new FieldDef { DeclaringType = Host, Name = "Bits", Type = _long, Attrs = 6 | 0x10 };
                    source = new HField { Field = bits, Type = Contract.Sig }; break;
                case "bad-call":
                    var get = new MethodDef { DeclaringType = Host, Name = "GetBits", ReturnType = _long, Flags = 6 | MethodDef.Static };
                    source = new HCall { Method = get, Type = Contract.Sig }; break;
                case "bad-conversion": token = new HConv(HConvKind.I2, bad) { Type = _short }; break;
                case "good-narrowing": token = new HConv(HConvKind.I2, new HConv(HConvKind.I8, Arg(1)) { Type = _long }) { Type = _short }; break;
            }
            Body.Blocks[0].Statements =
                [new HAssign(Field(Place, First), source), new HAssign(Field(Place, Second), token), new HReturn(new HConst(42, Context.Int))];
            return kind == "bad-conversion" ? token : source;
        }

        internal HVar[] HeldCopy()
        {
            Source = Body.NewLocal(Pair.Sig, "held");
            HVar bits = Body.NewLocal(_long, "bits"), token = Body.NewLocal(_long, "tokenBits");
            var use = new HBlock { Id = 1, Statements =
                [new HAssign(Field(Place, First), Local(bits, Contract.Sig)),
                 new HAssign(Field(Place, Second), Local(token, _short)), new HReturn(Place)] };
            Body.Blocks[0].Statements =
                [new HAssign(Local(bits), Field(Local(Source), First)),
                 new HAssign(Local(token), Field(Local(Source), Second)), new HJump(use)];
            Body.Blocks.Add(use); Caller.ReturnType = Pair.Sig;
            return [bits, token];
        }
    }
}
