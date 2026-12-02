using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    internal static int Checks;
    internal static void Check(bool ok, string label)
    { if (!ok) throw new InvalidOperationException(label); Checks++; }

    private static void Main()
    {
        var fixture = new Fixture();
        foreach (int offset in new[] { 24, 28, 32 })
            Check(fixture.Match(offset) is { Size: 4, Type: PrimitiveSig { Element: Il2CppTypeEnum.R4 } } field &&
                ReferenceEquals(field.Field, fixture.Owner.Fields[offset / 4]), "unique full float field at " + offset);
        Check(fixture.Match(indexed: false) != null, "non-indexed pointer retains exact field");
        Check(fixture.Match(offset: 0) is { Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } }, "integer field remains integral");
        foreach (long stride in new long[] { -64, 0, 1, 32, 63, 128, long.MaxValue })
            Check(fixture.Match(stride: stride) == null, "unknown or unequal element stride " + stride);
        foreach (long offset in new long[] { -1, 25, 27, 29, 33, 64, long.MaxValue })
            Check(fixture.Match(offset: offset) == null, "partial or outside aggregate " + offset);
        foreach (int width in new[] { -1, 0, 1, 2, 8, 16, int.MaxValue })
            Check(fixture.Match(width: width) == null, "wrong native field width " + width);
        void Reject(string label, Action<Fixture> change)
        { var f = new Fixture(); change(f); Check(f.Match() == null, label); }
        Reject("unknown layout", f => f.Layout.Known = false);
        Reject("incomplete layout", f => f.Layout.Fields = f.Layout.Fields.Skip(1).ToArray());
        Reject("duplicate field", f => f.Layout.Fields[0] = f.Layout.Fields[7]);
        Reject("overlapping union", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Offset = 28 });
        Reject("wrong declaring type", f => f.Owner.Fields[7].DeclaringType = new TypeDef());
        Reject("static field", f => f.Owner.Fields[7].Attrs |= FieldDef.Static);
        Reject("stale recorded field offset", f => { _ = f.Layout; f.Owner.Fields[7].Offset++; });
        Reject("wrong substituted type", f => f.Layout.Fields[7] = f.Layout.Fields[7] with {
            Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4) });
        Reject("reference scalar", f => { f.Owner.Fields[7].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            f.Layout.Fields[7] = f.Layout.Fields[7] with { Type = f.Owner.Fields[7].Type }; });
        Reject("pointer scalar", f => { f.Owner.Fields[7].Type = f.Pointer;
            f.Layout.Fields[7] = f.Layout.Fields[7] with { Type = f.Pointer }; });
        Reject("aggregate scalar", f => { f.Owner.Fields[7].Type = f.Owner.Sig;
            f.Layout.Fields[7] = f.Layout.Fields[7] with { Type = f.Owner.Sig }; });
        Reject("overflowing layout", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Offset = int.MaxValue });
        Reject("size overflow", f => f.Layout.Fields[0] = f.Layout.Fields[0] with { Size = int.MaxValue });
        Reject("unknown generic owner", f => f.Owner.GenericParameters = [new GenericParam { Name = "T", OwnerType = f.Owner }]);
        Reject("byref-like owner", f => f.Owner.IsByRefLike = true);
        Reject("non-value owner", f => f.Owner.IsValueType = false);

        void Access(string label, ushort attrs, bool sameAssembly, bool own, bool expected,
            bool hiddenNested = false, bool hiddenAssemblyType = false)
        {
            var f = new Fixture();
            foreach (var field in f.Owner.Fields) field.Attrs = attrs;
            if (!own)
                f.Caller.DeclaringType = new TypeDef { Name = "Caller", Flags = 1,
                    Assembly = sameAssembly ? f.Owner.Assembly : new AssemblyModel { Name = "External" } };
            if (hiddenNested)
            {
                f.Owner.DeclaringType = new TypeDef { Name = "Container", Flags = 1, Assembly = f.Owner.Assembly };
                f.Owner.Flags = (f.Owner.Flags & ~TypeDef.VisibilityMask) | 3;
            }
            if (hiddenAssemblyType) f.Owner.Flags &= ~TypeDef.VisibilityMask;
            HMethod recovered = f.Build();
            int writes = recovered.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Count(a => a.Target is HField);
            Check(writes == (expected ? 2 : 0), label + " typed field policy");
            if (!expected) Check(recovered.Problems.Count != 0, label + " preserves unresolved access");
        }
        Access("private field outside owner", 1, true, false, false);
        Access("own private fields", 1, true, true, true);
        Access("internal field same assembly", 3, true, false, true);
        Access("internal field different assembly", 3, false, false, false);
        Access("readonly field", (ushort)(6 | FieldDef.InitOnly), true, true, false);
        Access("public field in private nested owner", 6, true, false, false, hiddenNested: true);
        Access("own private nested type", 6, true, true, true, hiddenNested: true);
        Access("public field in external internal owner", 6, false, false, false, hiddenAssemblyType: true);

        int runtime = 0;
        foreach (bool unsigned in new[] { false, true })
        {
            var f = new Fixture(unsignedIndex: unsigned);
            HMethod body = f.Build();
            Check(body.Problems.Count == 0, "public HirBuilder scalar pointer access: " + string.Join("; ", body.Problems));
            HAssign[] writes = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Where(a => a.Target is HField).ToArray();
            Check(writes.Length == 2 && writes[0].Target is HField { Field.Name: "F8" } &&
                writes[1].Target is HField { Field.Name: "F6" }, "native scalar store order preserved");
            string hir = HirPrinter.Print(body);
            Check(!hir.Contains("struct_from_bits", StringComparison.Ordinal), "no aggregate placeholder for scalar memory");
            runtime += EmittedCases.Run(f, body, unsigned);
        }
        HMethod wrongStride = new Fixture(stride: 32).Build();
        Check(wrongStride.Problems.Count != 0, "unproved stride retains recovery gaps");
        HMethod partial = new Fixture(readOffset: 29).Build();
        Check(partial.Problems.Count != 0 || HirPrinter.Print(partial).Contains("conv.i4", StringComparison.Ordinal),
            "unproved partial lane is never accepted as whole scalar field");

        Console.WriteLine(JsonSerializer.Serialize(new { checks = Checks, publicHirGraphs = 4,
            emittedRuntimeCases = runtime, actualGameExecuted = false }));
    }
}
