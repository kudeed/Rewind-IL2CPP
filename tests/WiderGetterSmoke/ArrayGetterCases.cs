using System.Runtime.CompilerServices;
using Rewind.Analysis.Recover;
using Rewind.Model;

// Source-only regression cases until the central 300-method validation gate opens.
// This synthetic model does not load, recover or execute the original mobile game.
internal static class ArrayGetterCases
{
    internal static void Run()
    {
        int checks = 0;
        void Check(bool result, string why)
        {
            if (!result) throw new Exception(why);
            checks++;
        }
        var f = new Fixture();
        Check(f.Proves(), "original array returned under its exact element interface");
        Check(!f.Proves(first: f.Load | 1), "wrong native result register");
        Check(!f.Proves(first: f.Load | 32), "wrong native receiver register");
        Check(!f.Proves(first: f.Load + 1024), "different field offset");
        Check(!f.Proves(second: 0xd503201f), "second instruction is not ret");
        Check(!f.Proves(extent: 12), "a longer accessor may have additional effects");
        Check(!f.Proves(arm64: false), "other architecture rejected");
        Check(!f.Proves(pointerSize: 4), "other pointer width rejected");

        void Reject(Action<Fixture> change, string why)
        {
            var bad = new Fixture();
            change(bad);
            Check(!bad.Proves(), why);
        }
        Reject(x => x.Getter.Flags |= MethodDef.Virtual, "virtual dispatch can return another object");
        Reject(x => x.Getter.Flags |= MethodDef.Static, "static accessor has no original receiver");
        Reject(x => x.Getter.Flags &= unchecked((ushort)~MethodDef.AccessMask), "getter must be publicly callable");
        Reject(x => x.Getter.Parameters = [new ParamDef { Type = x.Element.Sig }], "extra parameter rejected");
        Reject(x => x.Getter.AdjustorThunk = 0x2000, "unboxing thunk rejected");
        Reject(x => x.Owner.Flags |= TypeDef.ExplicitLayout, "overlaid object layout rejected");
        Reject(x => x.Field.Attrs |= FieldDef.Static, "static field rejected");
        Reject(x => x.Field.Offset = 0x61, "unaligned field rejected");
        Reject(x => x.Owner.Fields = [x.Field, new FieldDef { DeclaringType = x.Owner,
            Offset = x.Field.Offset, Type = x.Field.Type }], "overlapping original field rejected");
        Reject(x => x.Model.Fields = [], "unregistered field rejected");
        Reject(x => x.Model.Methods = [], "unregistered getter rejected");
        Reject(x => x.Owner.Methods = [], "getter absent from original owner rejected");
        Reject(x => x.Contract.Assembly = new AssemblyModel { Name = "mscorlib", ImageName = "mscorlib.dll" },
            "same-named unregistered core library rejected");
        Reject(x => x.Core.Name = "Application", "application-defined lookalike is not an array interface");
        Reject(x => x.Contract.Name = "IList`1", "unreviewed wider array interfaces stay outside this rule");
        Reject(x => x.Parameter.OwnerType = x.Owner, "foreign same-position generic parameter rejected");
        Reject(x => x.Parameter.Position = 1, "wrong generic parameter position rejected");
        Reject(x => x.Model.GenericParams = [], "unregistered generic parameter rejected");
        Reject(x => x.Element.IsValueType = true, "unreviewed value-element arrays rejected");
        Reject(x => x.Field.Type = x.Sigs.Array(x.Element.Sig, 1), "ranked array is not an SZ-array");
        Reject(x => x.Field.Type = x.Sigs.SzArray(x.Owner.Sig), "different element type is not covariance evidence");
        Reject(x => x.View.Arguments[0] = x.Owner.Sig, "changed interned argument graph with stale key rejected");
        Reject(x => x.Getter.ReturnType = x.Sigs.GenericInst(x.Contract, [x.Owner.Sig]),
            "different closed return element rejected");
        Check(f.Proves(), "fresh fixture remains admissible after independent negative cases");
        Console.WriteLine($"ARRAY_WIDER_GETTER_SMOKE_PASS checks={checks}");
    }

    private sealed class Fixture
    {
        internal readonly SigFactory Sigs = new();
        internal readonly Il2CppModel Model = (Il2CppModel)RuntimeHelpers.GetUninitializedObject(typeof(Il2CppModel));
        internal readonly AssemblyModel Core = new() { Index = 0, Name = "mscorlib", ImageName = "mscorlib.dll" };
        internal readonly AssemblyModel Application = new() { Index = 1, Name = "Fixture", ImageName = "Fixture.dll" };
        internal readonly TypeDef Owner, Element, Contract;
        internal readonly GenericParam Parameter;
        internal readonly FieldDef Field;
        internal readonly MethodDef Getter;
        internal readonly GenericInstSig View;
        internal uint Load => 0xf9400000u | (12u << 10);

        internal Fixture()
        {
            Owner = Make("Owner", "Fixture", 0, Application);
            Element = Make("Element", "", 1, Application);
            Element.DeclaringType = Owner; Owner.NestedTypes.Add(Element);
            Contract = Make("IReadOnlyList`1", "System.Collections.Generic", 2, Core);
            Contract.Flags = TypeDef.Interface | TypeDef.Abstract | 1;
            Parameter = new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = Contract,
                Flags = GenericParam.Covariant };
            Contract.GenericParameters = [Parameter];
            View = Sigs.GenericInst(Contract, [Element.Sig]);
            Field = new FieldDef { Index = 0, Name = "data", DeclaringType = Owner,
                Type = Sigs.SzArray(Element.Sig), Offset = 0x60, Attrs = 1 };
            Getter = new MethodDef { Index = 0, Name = "get_Data", DeclaringType = Owner,
                ReturnType = View, Address = 0x1000, Flags = 6 };
            Owner.Fields = [Field]; Owner.Methods = [Getter];
            Model.Assemblies = [Core, Application]; Model.Types = [Owner, Element, Contract];
            Model.Fields = [Field]; Model.Methods = [Getter]; Model.GenericParams = [Parameter];
        }

        private TypeDef Make(string name, string ns, int index, AssemblyModel assembly)
        {
            var type = new TypeDef { Name = name, Namespace = ns, Index = index, Assembly = assembly };
            type.Sig = Sigs.TypeDef(type); assembly.Types.Add(type); return type;
        }

        internal bool Proves(uint? first = null, uint second = 0xd65f03c0, int extent = 8,
            bool arm64 = true, int pointerSize = 8) =>
            ExactArrayGetterResult.Proves(Model, Getter, Field, Field.Type, first ?? Load,
                second, extent, arm64, pointerSize);
    }
}
