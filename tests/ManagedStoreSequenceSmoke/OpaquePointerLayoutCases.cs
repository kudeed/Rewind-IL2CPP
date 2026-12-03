using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal static class OpaquePointerLayoutCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); }
        void Accept(Fixture f, string label) { Check(f.Inner.Match(), label); positive++; }
        Accept(new(), "closed generic native buffer occupies exactly sixteen inline bytes");
        Accept(new(inherited: true), "inherited native buffer does not hide a reference and enum sibling chain");
        Accept(new(wideEnum: true), "wide enum sibling retains its exact width beside native buffer");
        void Reject(string label, Action<Fixture> change, bool recapture = true)
        {
            var f = new Fixture(); Check(f.Inner.Match(), label + ": baseline");
            change(f); if (recapture) f.Inner.Record();
            Check(!f.Inner.Match(), label); negative++;
        }
        Reject("typed pointer is outside opaque void-pointer support", f =>
            f.Buffer.Fields[0].Type = f.Inner.Data.Model.Sigs.Pointer(f.Integer));
        Reject("generic pointed-to field is not guessed", f =>
            f.Buffer.Fields[0].Type = f.Inner.Data.Model.Sigs.Pointer(f.Inner.Data.Model.Sigs.GenericParam(f.Buffer.GenericParameters[0])));
        Reject("explicit union buffer is not an independent layout", f => f.Buffer.Flags = TypeDef.ExplicitLayout);
        Reject("inline buffer overlaps preceding reference field", f => f.Inline.Offset = 44);
        Reject("recorded pointer slot shrank to four bytes", f =>
        {
            TypeLayout layout = f.Inner.Witness!.Layouts.Of(f.BufferType);
            layout.Fields[0] = layout.Fields[0] with { Size = 4 };
        }, false);
        Reject("pointer storage is not the marked GC slot", f => f.Inner.Call.In[0] = f.Inner.At(48), false);
        var selected = new Fixture();
        var pointerField = new FieldDef { DeclaringType = selected.Inner.Data.Owner, Name = "Opaque",
            Type = selected.VoidPointer, Offset = 64, Attrs = 6 };
        selected.Inner.Data.Owner.Fields = [.. selected.Inner.Data.Owner.Fields, pointerField];
        selected.Inner.Data.Owner.Sizes = new RawTypeSizes(72, 72, 0, 0);
        Check(!ParametricReferenceFieldLayout.TryField(selected.Inner.Data.Owner.Sig, pointerField, selected.VoidPointer,
            new LayoutCalculator(selected.Inner.Data.Model), selected.Inner.Data.Model.Sigs, out _, allowScalar: true),
            "opaque occupancy cannot authorize a selected pointer write"); negative++;
        Check(!ParametricReferenceFieldLayout.TryField(selected.Inner.Data.Owner.Sig, pointerField, selected.Inner.Data.Text,
            new LayoutCalculator(selected.Inner.Data.Model), selected.Inner.Data.Model.Sigs, out _, allowScalar: true),
            "reference annotation cannot turn pointer storage into a GC field"); negative++;
        var narrow = new Fixture();
        // Only this fake image is changed. Recreate the calculator so measured pointer width is genuinely four.
        typeof(NativeImage).GetProperty(nameof(NativeImage.PointerSize))!.SetValue(narrow.Inner.Data.Model.Image, 4);
        var layouts32 = new LayoutCalculator(narrow.Inner.Data.Model);
        Check(layouts32.SizeOf(narrow.VoidPointer) is { Known: true, Size: 4 }, "negative fixture really measures a four-byte pointer");
        Check(!ParametricReferenceFieldLayout.CompleteLayout(narrow.BufferType, layouts32, narrow.Inner.Data.Model.Sigs),
            "four-byte opaque pointer cannot enter the eight-byte owner-layout proof"); negative++;
        Console.WriteLine($"OPAQUE_POINTER_LAYOUT_SMOKE_PASS positive={positive} negative={negative}");
    }

    private sealed class Fixture
    {
        internal readonly ClosedSiblingProofFixture Inner;
        internal readonly TypeDef Buffer;
        internal readonly TypeSig BufferType, VoidPointer, Integer;
        internal readonly FieldDef Inline;
        internal Fixture(bool inherited = false, bool wideEnum = false)
        {
            Inner = new ClosedSiblingProofFixture(wideEnum: wideEnum);
            Il2CppModel model = Inner.Data.Model; var sigs = model.Sigs;
            Integer = sigs.Primitive(Il2CppTypeEnum.I4); VoidPointer = sigs.Pointer(sigs.Primitive(Il2CppTypeEnum.Void));
            Buffer = new TypeDef { Index = 9990, Name = "NativeBuffer`1", IsValueType = true,
                Flags = TypeDef.SequentialLayout, Assembly = Inner.Data.Owner.Assembly };
            var parameter = new GenericParam { Index = 9991, Name = "T", Position = 0, OwnerType = Buffer };
            Buffer.GenericParameters = [parameter]; Buffer.Sig = sigs.TypeDef(Buffer);
            Buffer.Fields = [
                new FieldDef { DeclaringType = Buffer, Name = "Buffer", Type = VoidPointer, Offset = -1, Attrs = 6 },
                new FieldDef { DeclaringType = Buffer, Name = "Length", Type = Integer, Offset = -1, Attrs = 6 },
                new FieldDef { DeclaringType = Buffer, Name = "Allocator", Type = Integer, Offset = -1, Attrs = 6 }];
            BufferType = sigs.GenericInst(Buffer, [Integer]);
            Inline = new FieldDef { DeclaringType = Inner.Data.Owner, Name = "NativeIndices", Type = BufferType,
                Offset = 48, Attrs = 6 };
            Inner.Data.Owner.Fields = [.. Inner.Data.Owner.Fields, Inline];
            Inner.Data.Owner.Sizes = new RawTypeSizes(64, 64, 0, 0);
            model.Types = [.. model.Types, Buffer]; model.Fields = [.. model.Fields, .. Buffer.Fields, Inline];
            if (inherited)
            {
                TypeDef derived = Inner.Data.AddDerived(Inner.Data.Owner);
                derived.Sizes = new RawTypeSizes(64, 64, 0, 0); Inner.Root.Type = derived.Sig;
                foreach (HField target in Inner.Targets) target.DeclaringType = derived.Sig;
            }
            Inner.Record();
        }
    }
}
