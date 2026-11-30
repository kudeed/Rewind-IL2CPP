using System.Reflection;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class Program
{
    private static void ScalarUnions()
    {
        // Real ARM64 UBFX words feed the existing arithmetic path. The oracle is the
        // independent original 32-bit word, not an interpretation of the produced HIR.
        foreach (int shift in new[] { 8, 16 })
        {
            uint extract = 0x53000000U | ((uint)shift << 16) | ((uint)(shift + 7) << 10);
            var f = new Fixture("union-bytes", [extract, 0xD65F03C0], result: Il2CppTypeEnum.U4);
            var compiled = Compile(f, new MethodPipeline(f.Analysis).Recover(f.Method));
            foreach (ulong sample in Samples())
            {
                uint value = (uint)sample;
                uint expected = value >> shift & 255U;
                ulong actual = Bits(compiled.Run.Invoke(null, [FromBytes(compiled.Value, f.Struct, Bytes(value))])!);
                Check(actual == expected, "The selected interior byte of a numeric union equals the native word oracle");
            }
        }

        // An eight-byte union also retains carries and all high bits in whole-word arithmetic.
        var pair = new Fixture("overlap", [0xCA010000, 0xD65F03C0], arguments: 2, result: Il2CppTypeEnum.U8);
        var xored = Compile(pair, new MethodPipeline(pair.Analysis).Recover(pair.Method));
        foreach (ulong a in Samples())
        foreach (ulong b in Samples())
        {
            ulong actual = Bits(xored.Run.Invoke(null,
                [FromBytes(xored.Value, pair.Struct, Bytes(a)), FromBytes(xored.Value, pair.Struct, Bytes(b))])!);
            Check(actual == (a ^ b), "A complete numeric union keeps its exact native integer bits");
        }

        var snapshot = new Fixture("union-bytes", arguments: 0, result: Il2CppTypeEnum.U4);
        FieldDef state = snapshot.AddField(snapshot.Owner, "Source", snapshot.Struct.Sig, 0, 0x16);
        FieldDef calls = snapshot.AddField(snapshot.Owner, "Calls", snapshot.Primitive(Il2CppTypeEnum.I4), 8, 0x16);
        var getter = new MethodDef { Index = 1, Token = 0x06000002, Name = "Read", DeclaringType = snapshot.Owner,
            ReturnType = snapshot.Struct.Sig, Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot };
        snapshot.Owner.Methods = [snapshot.Method, getter]; snapshot.Model.Methods = [snapshot.Method, getter];
        var direct = snapshot.Direct();
        HExpr result = Pack(direct.Builder, new HCall { Method = getter, Type = snapshot.Struct.Sig }, snapshot.Method.ReturnType);
        Check(direct.Block.Statements.Count == 1, "A union is captured as one complete value before any field reads");
        bool privateOverlayRead = false;
        FinallyFoldingAccess.Visit(new HReturn(result), value =>
            privateOverlayRead |= value is HField { Field.Name: "word" });
        Check(!privateOverlayRead, "Public byte fields cover the union without requiring its internal overlay field");
        direct.Block.Statements.Add(new HAssign(new HField
        {
            Object = new HField { Field = state, DeclaringType = snapshot.Owner.Sig, Type = snapshot.Struct.Sig },
            Field = snapshot.Struct.Fields[0], DeclaringType = snapshot.Struct.Sig,
            Type = snapshot.Primitive(Il2CppTypeEnum.U1)
        }, new HConst(0, snapshot.Primitive(Il2CppTypeEnum.U1))));
        direct.Block.Statements.Add(new HReturn(result));
        var compiledSnapshot = Compile(snapshot, direct.Hir, emitter =>
        {
            var body = emitter[getter]; body.Body = new Mono.Cecil.Cil.MethodBody(body);
            var il = body.Body.GetILProcessor();
            il.Append(il.Create(OpCodes.Ldsfld, emitter[calls])); il.Append(il.Create(OpCodes.Ldc_I4_1));
            il.Append(il.Create(OpCodes.Add)); il.Append(il.Create(OpCodes.Stsfld, emitter[calls]));
            il.Append(il.Create(OpCodes.Ldsfld, emitter[state])); il.Append(il.Create(OpCodes.Ret));
        });
        foreach (ulong sample in Samples())
        {
            uint value = (uint)sample;
            compiledSnapshot.Owner.GetField("Source")!.SetValue(null, FromBytes(compiledSnapshot.Value, snapshot.Struct, Bytes(value)));
            compiledSnapshot.Owner.GetField("Calls")!.SetValue(null, 0);
            Check(Bits(compiledSnapshot.Run.Invoke(null, null)!) == value,
                "The saved union bits survive a later source-field mutation");
            Check((int)compiledSnapshot.Owner.GetField("Calls")!.GetValue(null)! == 1,
                "An effectful union getter is evaluated once");
            object changed = compiledSnapshot.Owner.GetField("Source")!.GetValue(null)!;
            Check((byte)compiledSnapshot.Value.GetField("a")!.GetValue(changed)! == 0,
                "The intervening source mutation remains observable");
        }
        Check(compiledSnapshot.Body.Body.Instructions.Count(i => i.OpCode.Code == Code.Call) == 1,
            "The emitted IL contains one source getter call");

        foreach (string shape in new[] { "union-reference", "union-pointer", "union-native", "union-bool", "union-padding", "union-unknown" })
        {
            var f = new Fixture(shape);
            var rejected = f.Direct();
            HExpr expression = Pack(rejected.Builder, new HArg(0) { Type = f.Struct.Sig }, f.Method.ReturnType);
            Check(expression is HOpaque { Text: "struct_bits" } && rejected.Hir.Problems.Count == 1,
                shape + " must not obtain integer bits through a convenient overlaid scalar");
            Check(rejected.Block.Statements.Count == 0 && rejected.Hir.Locals.Count == 0,
                shape + " must reject before snapshotting or reading any alternative");
        }
    }
}
