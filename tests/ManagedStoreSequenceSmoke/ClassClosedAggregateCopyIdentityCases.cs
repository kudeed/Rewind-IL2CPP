using Rewind.Analysis.Recover;
using Rewind.Model;

internal static partial class ClassClosedAggregateCopyCases
{
    internal static void RunIdentity()
    {
        int positive = 0, negative = 0;
        var failures = new List<string>();
        static AssemblyModel Core(ProofFixture f) => f.Data.Model.FindType("System.Object")!.Assembly;
        void Reject(string label, Action<ProofFixture> mutate, Action<ProofFixture>? prepare = null)
        {
            var f = new ProofFixture(canonicalObject: true);
            prepare?.Invoke(f);
            f.Record();
            Check(f.Witness?.ClassOwner?.Current() == true && f.Match(), label + " starts with current original metadata");
            mutate(f);
            bool current = f.Witness!.ClassOwner!.Current();
            bool accepted = f.Match();
            Console.WriteLine($"CLASS_COPY_IDENTITY_CASE {label} current={current} can_elide={accepted}");
            if (current || accepted) failures.Add(label);
            negative++;
        }

        Reject("core assembly Version", f => Core(f).Version = new Version(4, 1, 2, 3));
        Reject("core assembly Culture", f => Core(f).Culture = "zh-CN");
        Reject("core assembly ImageName", f => Core(f).ImageName = "OtherCore.dll");
        Reject("core assembly PublicKeyToken", f => Core(f).PublicKeyToken = 0x1122334455667788);
        Reject("core assembly PublicKey bytes", f => Core(f).PublicKey[1] ^= 0x80,
            f => Core(f).PublicKey = [1, 2, 3, 4]);
        Reject("core assembly flags", f => Core(f).Flags ^= 1);
        Reject("primitive Object outer identity", f => f.Data.Model.FindType("System.Object")!.DeclaringType = f.Data.State);
        Reject("owner type name", f => f.Data.State.Name = "DifferentState");
        Reject("owner type namespace", f => f.Data.State.Namespace = "DifferentNamespace");
        Reject("owner type token", f => f.Data.State.Token ^= 1);
        Reject("owner outer identity", f => f.Data.State.DeclaringType = f.Data.Base.Awaiter);

        void Nested(ProofFixture f)
        {
            var outer = new Rewind.Model.TypeDef { Index = f.Data.Model.Types.Length,
                Namespace = "ClosedCopyFixture", Name = "Outer", Assembly = f.Data.State.Assembly,
                Flags = 1, BaseType = f.Data.Model.FindType("System.Object")!.Sig };
            outer.Sig = f.Data.Model.Sigs.TypeDef(outer);
            outer.NestedTypes.Add(f.Data.State);
            f.Data.State.DeclaringType = outer;
            f.Data.Model.Types = [.. f.Data.Model.Types, outer];
        }
        Reject("retained outer name", f => f.Data.State.DeclaringType!.Name = "OtherOuter", Nested);
        Reject("retained outer namespace", f => f.Data.State.DeclaringType!.Namespace = "OtherNamespace", Nested);
        Reject("retained outer token", f => f.Data.State.DeclaringType!.Token ^= 1, Nested);
        Reject("retained outer ancestor", f => f.Data.State.DeclaringType!.DeclaringType = f.Data.Base.Awaiter, Nested);
        Reject("owner assembly Version", f => f.Data.State.Assembly.Version = new Version(1, 2, 3, 4));
        Reject("owner assembly Culture", f => f.Data.State.Assembly.Culture = "en-GB");

        foreach (bool nested in new[] { false, true })
        {
            var f = new ProofFixture(canonicalObject: true);
            if (nested) Nested(f);
            Core(f).Version = new Version(4, 0, 0, 0);
            Core(f).Culture = "neutral";
            Core(f).PublicKey = [5, 6, 7];
            f.Record();
            Check(f.Match(), "original nondefault identity before equivalent value replacement");
            Core(f).Version = new Version(4, 0, 0, 0);
            Core(f).PublicKey = [5, 6, 7];
            Check(f.Witness!.ClassOwner!.Current() && f.Match(),
                "equal immutable identity values and key contents preserve witness");
            positive++;
        }
        Check(new ProofFixture(canonicalObject: false).Match(), "legacy TypeDef Object root remains valid");
        positive++;
        Check(failures.Count == 0, "class-copy original metadata identity changed but witness stayed current: " + string.Join(", ", failures));
        Console.WriteLine($"CLASS_COPY_IDENTITY_PASS positive={positive} negative={negative}");
    }
}
