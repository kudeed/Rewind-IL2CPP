using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class ClassClosedAggregateCopyCases
{
    // Exercise the normal builder, including source materialization and the generic
    // value constructor. A direct call to the proof helper would miss those selectors.
    internal static void RunWiring()
    {
        int graphs = 0, positive = 0, negative = 0;
        var failures = new List<string>();
        var variants = new List<(bool Primitive, bool Constructor, bool Renamed, bool Split)>();
        foreach (bool primitiveObject in new[] { false, true })
        foreach (bool constructor in new[] { false, true })
            variants.Add((primitiveObject, constructor, false, false));
        variants.Add((true, true, true, false));
        variants.Add((true, true, true, true));
        foreach (var variant in variants)
        {
            var fixture = new NativeFixture(canonicalObject: variant.Primitive, constructor: variant.Constructor,
                renamed: variant.Renamed, split: variant.Split);
            HMethod body = fixture.Build(); graphs++;
            string label = $"canonical-object={variant.Primitive}, constructor={variant.Constructor}, renamed={variant.Renamed}, split={variant.Split}";
            string shown = HirPrinter.Canonical(body);
            Console.WriteLine("CLASS_COPY_WIRING_CASE " + label);
            Console.WriteLine(shown);
            if (body.Problems.Count != 0)
                failures.Add(label + ": " + string.Join("; ", body.Problems));
            if (!body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                    a.Address == NativeFixture.CopyPc + 12 && ContainsCurrent(a.Target, fixture.Data.Current)))
                failures.Add(label + ": original field store missing");
            if (variant.Constructor && !shown.Contains(".ctor", StringComparison.Ordinal) &&
                !shown.Contains("new Task", StringComparison.Ordinal))
                failures.Add(label + ": original constructor effect missing");
            positive++;
        }
        Check(failures.Count == 0, "class copy normal pipeline: " + string.Join(" | ", failures));

        foreach (bool whole in new[] { false, true })
        foreach (bool narrow in new[] { false, true })
        {
            var f = new ProofFixture(canonicalObject: true, whole: whole, narrow: narrow);
            Check(f.Match(), $"canonical Object root: whole={whole}, narrow={narrow}");
            positive++;
        }
        var alternateCore = new ProofFixture(canonicalObject: true);
        alternateCore.Data.Model.FindType("System.Object")!.Assembly!.Name = "System.Private.CoreLib";
        alternateCore.Record();
        Check(alternateCore.Match(), "canonical System.Private.CoreLib Object");
        positive++;

        void Reject(string label, Action<ProofFixture> mutation, bool recapture = false)
        {
            var f = new ProofFixture(canonicalObject: true);
            Check(f.Match(), label + " begins with a proved canonical root");
            mutation(f);
            if (recapture) f.Record();
            Check(!f.Match(), label);
            negative++;
        }
        Reject("canonical root cannot change core assembly name",
            f => f.Data.Model.FindType("System.Object")!.Assembly!.Name = "UserAssembly");
        Reject("same assembly name cannot replace frozen assembly identity",
            f => f.Data.Model.FindType("System.Object")!.Assembly = new AssemblyModel { Name = "mscorlib" });
        Reject("canonical root namespace is retained",
            f => f.Data.Model.FindType("System.Object")!.Namespace = "User");
        Reject("canonical root name is retained",
            f => f.Data.Model.FindType("System.Object")!.Name = "OtherObject");
        Reject("Object is terminal, not an arbitrary primitive-named intermediate base",
            f => f.Data.Model.FindType("System.Object")!.BaseType = f.Data.State.Sig, recapture: true);
        Reject("canonical root cannot become a value type",
            f => f.Data.Model.FindType("System.Object")!.IsValueType = true);
        Reject("canonical root cannot become an interface",
            f => f.Data.Model.FindType("System.Object")!.Flags |= Rewind.Model.TypeDef.Interface);
        Reject("canonical root cannot acquire type parameters", f =>
        {
            var root = f.Data.Model.FindType("System.Object")!;
            root.GenericParameters = [new Rewind.Model.GenericParam { Index = 30, Name = "T", Position = 0, OwnerType = root }];
        }, recapture: true);
        Reject("noncanonical primitive signature cannot replace original root", f =>
        {
            var root = f.Data.Model.FindType("System.Object")!;
            root.Sig = new SigFactory().Primitive(Il2CppTypeEnum.Object, root);
        }, recapture: true);
        Reject("original root definition remains in model", f =>
        {
            var root = f.Data.Model.FindType("System.Object")!;
            f.Data.Model.Types[root.Index] = f.Data.State;
        });
        Reject("a TypeDef spelling cannot silently replace the captured primitive root", f =>
        {
            var root = f.Data.Model.FindType("System.Object")!;
            root.Sig = f.Data.Model.Sigs.TypeDef(root);
        });
        Reject("another primitive cannot stand for canonical Object", f =>
        {
            var root = f.Data.Model.FindType("System.Object")!;
            root.Sig = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.String);
        }, recapture: true);

        foreach (var fixture in new[] {
            new NativeFixture(canonicalObject: true, constructor: true, proved: false),
            new NativeFixture(canonicalObject: true, constructor: true, wrongMark: true) })
        {
            HMethod body = fixture.Build(); graphs++;
            Check(body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "canonical root does not authorize an unknown helper or a scalar address");
            negative++;
        }
        Console.WriteLine($"CLASS_COPY_WIRING_PASS positive={positive} negative={negative} hir_graphs={graphs}");
    }
}
