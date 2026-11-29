using System.Collections;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static partial class Program
{
    static partial void RegisterPointerBaseGroups(Dictionary<string, Action> groups)
    {
        groups.Add("pointer-base-delta", PointerBaseDelta);
    }

    private static object? PointerBaseMember(object value, string name) =>
        value.GetType().GetProperty(name, All)?.GetValue(value) ?? value.GetType().GetField(name, All)?.GetValue(value);

    private static object PointerPartsWord(int size, params (int Offset, int Size, HExpr Value)[] values)
    {
        var assembly = typeof(HirBuilder).Assembly;
        Type part = assembly.GetType("Rewind.Analysis.Recover.Part", true)!;
        var list = (IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(part))!;
        foreach (var value in values) list.Add(Activator.CreateInstance(part, value.Offset, value.Size, value.Value));
        return Activator.CreateInstance(assembly.GetType("Rewind.Analysis.Recover.SParts", true)!, list, size)!;
    }

    private static Node PointerBaseNode(Fixture f, HExpr expression, out object parts)
    {
        Node node = f.Function.NewNode(Op.Param, VT.I64, null);
        f.Meanings[node] = parts = PointerPartsWord(8, (0, 8, expression));
        return node;
    }

    private static Node PointerBaseConst(Fixture f, long value)
    {
        Node node = f.Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node;
    }

    private static void PointerBaseDelta()
    {
        // The first register of a returned Span<T> is exactly its existing pointer field. It must be
        // usable as an address without changing the aggregate carrier or rereading a different field.
        {
            var f = new Fixture();
            TypeSig pointer = f.Sigs.Pointer(f.Int);
            TypeSig span = f.Struct("PointerSpan", 16, (0, pointer), (8, f.Int));
            var field = new HField { Object = new HArg(0) { Type = span }, Field = span.Definition!.Fields[0],
                DeclaringType = span, Type = pointer };
            Node baseNode = PointerBaseNode(f, field, out object carrier);
            object place = f.Resolve(baseNode, 4);
            Check(PointerBaseMember(place, "Location") is HDeref { Pointer: var address, Type: var loaded } &&
                ReferenceEquals(address, field) && ReferenceEquals(loaded, f.Int),
                "a complete pointer field in one aggregate register resolves to the exact original pointer");
            Node load = f.Function.NewNode(Op.Load, VT.I32, null, baseNode);
            object value = f.Read(load);
            Check(PointerBaseMember(value, "Expr") is HDeref { Pointer: var readAddress } && ReferenceEquals(readAddress, field),
                "a load through the aggregate register preserves its original pointer expression");
            Check(ReferenceEquals(f.Meanings[baseNode], carrier) && f.Block.Statements.Count == 0,
                "address recognition does not replace the stored SParts or add evaluations");
        }

        // A captured pointer local remains the captured value; it is not turned back into a field read.
        {
            var f = new Fixture(); TypeSig pointer = f.Sigs.Pointer(f.Int);
            var variable = new HVar { Type = pointer, Name = "capturedPointer" };
            var held = new HLocal(variable) { Type = pointer };
            Node baseNode = PointerBaseNode(f, held, out _);
            object place = f.Resolve(baseNode, 4);
            Check(PointerBaseMember(place, "Location") is HDeref { Pointer: var address } && ReferenceEquals(address, held),
                "a snapshot pointer is retained by identity instead of rereading its former source");
        }

        // The new base recognition leaves the existing full-width index combination intact, including
        // explicit sign/zero extension, negative offsets, and overflow modulo the native word width.
        {
            var f = new Fixture();
            Node baseNode = PointerBaseNode(f, new HArg(0) { Type = f.Sigs.Pointer(f.Int) }, out _);
            Node left = f.Argument(1, f.Int, VT.I32), right = f.Argument(2, f.Int, VT.I32);
            Node signed = f.Function.NewNode(Op.SExt, VT.I64, null, left);
            Node unsigned = f.Function.NewNode(Op.ZExt, VT.I64, null, right);
            Node a = f.Function.NewNode(Op.Mul, VT.I64, null, signed, PointerBaseConst(f, 4));
            Node b = f.Function.NewNode(Op.Mul, VT.I64, null, unsigned, PointerBaseConst(f, 8));
            Node sum = f.Function.NewNode(Op.Add, VT.I64, null, a, b);
            Node address = f.Function.NewNode(Op.Add, VT.I64, null, baseNode, sum);
            address = f.Function.NewNode(Op.Add, VT.I64, null, address, PointerBaseConst(f, -8));
            object parts = Call(f.Builder, "Decompose", address);
            Node index = (Node)PointerBaseMember(parts, "Index")!;
            long scale = (long)PointerBaseMember(parts, "Scale")!;
            long offset = (long)PointerBaseMember(parts, "Offset")!;
            Check(ReferenceEquals(PointerBaseMember(parts, "Base"), baseNode) && scale == 4 && offset == -8,
                "the aggregate pointer is the base and byte scale/displacement remain exact");
            long Evaluate(Node node, int x, uint y) => node == left ? x : node == right ? y : node.Op switch
            {
                Op.Const => node.Imm,
                Op.SExt => (int)Evaluate(node.In[0], x, y),
                Op.ZExt => (uint)Evaluate(node.In[0], x, y),
                Op.Add => unchecked(Evaluate(node.In[0], x, y) + Evaluate(node.In[1], x, y)),
                Op.Mul => unchecked(Evaluate(node.In[0], x, y) * Evaluate(node.In[1], x, y)),
                _ => throw new InvalidOperationException("unexpected index operation " + node.Op)
            };
            foreach (var (x, y) in new (int, uint)[] { (-1, uint.MaxValue), (int.MinValue, 0), (int.MaxValue, 0x80000000u) })
                Check(unchecked(Evaluate(index, x, y) * scale + offset) == unchecked((long)x * 4 + (long)y * 8 - 8),
                    "signed and unsigned index terms retain their distinct extensions");

            Node wide = f.Argument(3, f.Long);
            Node wideAddress = f.Function.NewNode(Op.Add, VT.I64, null, baseNode,
                f.Function.NewNode(Op.Add, VT.I64, null,
                    f.Function.NewNode(Op.Mul, VT.I64, null, wide, PointerBaseConst(f, 4)),
                    f.Function.NewNode(Op.Mul, VT.I64, null, signed, PointerBaseConst(f, 8))));
            object wideParts = Call(f.Builder, "Decompose", wideAddress);
            Node wideIndex = (Node)PointerBaseMember(wideParts, "Index")!;
            long EvaluateWide(Node node) => node == wide ? long.MaxValue : node == signed ? -1 : node.Op switch
            {
                Op.Const => node.Imm,
                Op.Add => unchecked(EvaluateWide(node.In[0]) + EvaluateWide(node.In[1])),
                Op.Mul => unchecked(EvaluateWide(node.In[0]) * EvaluateWide(node.In[1])),
                _ => throw new InvalidOperationException("unexpected wide index operation " + node.Op)
            };
            Check(unchecked(EvaluateWide(wideIndex) * (long)PointerBaseMember(wideParts, "Scale")!) ==
                unchecked(long.MaxValue * 4L - 8L), "full-width index overflow is not changed by recognizing its base");
        }

        // A managed array carrier still resolves through its array header and HElement. This preserves
        // the existing bounds/null-check semantics rather than converting an array to an unmanaged view.
        {
            var f = new Fixture(); TypeSig array = f.Sigs.SzArray(f.Int);
            var original = new HArg(0) { Type = array };
            Node baseNode = PointerBaseNode(f, original, out _), index = f.Argument(1, f.Long);
            Node address = f.Function.NewNode(Op.Add, VT.I64, null, baseNode,
                f.Function.NewNode(Op.Mul, VT.I64, null, index, PointerBaseConst(f, 4)));
            address = f.Function.NewNode(Op.Add, VT.I64, null, address, PointerBaseConst(f, 32));
            object place = f.Resolve(address, 4);
            Check(PointerBaseMember(place, "Location") is HElement { Array: var owner, Type: var element } &&
                ReferenceEquals(owner, original) && ReferenceEquals(element, f.Int),
                "a reference in one complete word keeps the managed array element access");
            object length = f.Resolve(f.Function.NewNode(Op.Add, VT.I64, null, baseNode, PointerBaseConst(f, 24)), 8);
            Check(length.GetType().Name == "PArrayLength", "array length is still resolved as header metadata");
        }
        {
            var f = new Fixture(); var reference = new HArg(0) { Type = f.Sigs.ByRef(f.Int) };
            Node node = PointerBaseNode(f, reference, out _);
            object place = f.Resolve(node, 4);
            Check(PointerBaseMember(place, "Location") is HDeref { Pointer: var pointer } && ReferenceEquals(pointer, reference),
                "a complete managed byref remains a byref to its original scalar");
        }

        // A pointer is not inferred from partial bytes, packed values, or a numeric field of the same size.
        void Reject(string reason, Func<Fixture, (VT Bits, int Size, (int Offset, int Size, HExpr Value)[] Parts)> input)
        {
            var f = new Fixture(); var data = input(f);
            Node node = f.Function.NewNode(Op.Param, data.Bits, null);
            f.Meanings[node] = PointerPartsWord(data.Size, data.Parts);
            object parts = Call(f.Builder, "Decompose", node);
            Check(PointerBaseMember(parts, "Base") == null, reason);
        }
        HExpr Pointer(Fixture f) => new HArg(0) { Type = f.Sigs.Pointer(f.Int) };
        Reject("a half pointer is not promoted", f => (VT.I64, 8, [(0, 4, Pointer(f))]));
        Reject("a displaced field is not promoted", f => (VT.I64, 8, [(4, 8, Pointer(f))]));
        Reject("a wider word with padding is not promoted", f => (VT.I64, 16, [(0, 8, Pointer(f))]));
        Reject("a narrow native node is not promoted", f => (VT.I32, 8, [(0, 8, Pointer(f))]));
        Reject("floating register bits are not promoted", f => (VT.F64, 8, [(0, 8, Pointer(f))]));
        Reject("packed or overlapping parts are not promoted", f => (VT.I64, 8,
            [(0, 8, Pointer(f)), (4, 4, new HArg(1) { Type = f.Int })]));
        Reject("a full-width numeric field is not promoted", f => (VT.I64, 8, [(0, 8, new HArg(0) { Type = f.Long })]));
        Reject("an untyped word is not promoted", f => (VT.I64, 8, [(0, 8, new HArg(0))]));
        Reject("an open pointer type is not promoted", f => (VT.I64, 8, [(0, 8,
            new HArg(0) { Type = f.Sigs.Pointer(f.Sigs.GenericParam(new GenericParam { Index = 0, Position = 0, Name = "T" })) })]));
        Reject("a bare generic definition inside a pointer is not promoted", f =>
        {
            TypeSig open = f.Struct("OpenValue", 4, (0, f.Int));
            open.Definition!.GenericParameters = [new GenericParam { Index = 1, Position = 0, Name = "T" }];
            return (VT.I64, 8, [(0, 8, new HArg(0) { Type = f.Sigs.Pointer(open) })]);
        });
    }
}
