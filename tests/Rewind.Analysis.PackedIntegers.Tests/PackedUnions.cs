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

        // Metadata declaration order is independent of byte offsets. Exercise an overlaid word
        // before, between and after the public bytes; all three must take one whole-value snapshot.
        foreach (int overlayPosition in new[] { 0, 2, 4 })
        {
            var snapshot = new Fixture("union-bytes", arguments: 0, result: Il2CppTypeEnum.U4);
            FieldDef overlay = snapshot.Struct.Fields.Single(field => field.Name == "word");
            var declarations = snapshot.Struct.Fields.Where(field => !ReferenceEquals(field, overlay)).ToList();
            declarations.Insert(overlayPosition, overlay);
            snapshot.Struct.Fields = declarations.ToArray();
            FieldDef state = snapshot.AddField(snapshot.Owner, "Source", snapshot.Struct.Sig, 0, 0x16);
            FieldDef calls = snapshot.AddField(snapshot.Owner, "Calls", snapshot.Primitive(Il2CppTypeEnum.I4), 8, 0x16);
            var getter = new MethodDef { Index = 1, Token = 0x06000002, Name = "Read", DeclaringType = snapshot.Owner,
                ReturnType = snapshot.Struct.Sig, Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot };
            snapshot.Owner.Methods = [snapshot.Method, getter]; snapshot.Model.Methods = [snapshot.Method, getter];
            var direct = snapshot.Direct();
            HExpr result = Pack(direct.Builder, new HCall { Method = getter, Type = snapshot.Struct.Sig }, snapshot.Method.ReturnType);
            Check(direct.Block.Statements.Count == 1, "A union is captured as one complete value before any field reads");
            Check(direct.Block.Statements[0] is HAssign
                { Target: HLocal { Type: { } savedType }, Value: HCall { Method: var capturedGetter } } &&
                ReferenceEquals(savedType, snapshot.Struct.Sig) && ReferenceEquals(capturedGetter, getter),
                "The single capture copies the entire union getter result");
            HVar capturedUnion = ((HLocal)((HAssign)direct.Block.Statements[0]).Target).Variable;
            var selectedFields = new List<HField>();
            FinallyFoldingAccess.Visit(new HReturn(result), value =>
            {
                if (value is HField field) selectedFields.Add(field);
            });
            Check(selectedFields.Count == 4 && selectedFields.All(field =>
                    (field.Field.Attrs & FieldDef.AccessMask) == 6 &&
                    field.Object is HLocal local && ReferenceEquals(local.Variable, capturedUnion)),
                "Only public bytes of the saved whole union are read, never its nonpublic alternative");
            direct.Block.Statements.Add(new HAssign(new HField
            {
                Object = new HField { Field = state, DeclaringType = snapshot.Owner.Sig, Type = snapshot.Struct.Sig },
                Field = snapshot.Struct.Fields.Single(field => field.Name == "a"), DeclaringType = snapshot.Struct.Sig,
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
        }

        // An explicit layout need not overlap. Do not send a valid Boolean-byte view through
        // the stricter union-alternative proof, which intentionally rejects overlaid booleans.
        var nonoverlapping = new Fixture("bool", result: Il2CppTypeEnum.U8);
        nonoverlapping.Struct.Flags = TypeDef.ExplicitLayout | TypeDef.Sealed | 1;
        var ordinary = nonoverlapping.Direct();
        HExpr ordinaryBits = Pack(ordinary.Builder, new HArg(0) { Type = nonoverlapping.Struct.Sig }, nonoverlapping.Method.ReturnType);
        Check(ordinaryBits is not HOpaque && ordinary.Hir.Problems.Count == 0 && ordinary.Block.Statements.Count == 1,
            "A nonoverlapping explicit layout retains the existing exact Boolean-byte packing");

        void Reject(string shape, Fixture f)
        {
            var rejected = f.Direct();
            HExpr expression = Pack(rejected.Builder, new HArg(0) { Type = f.Struct.Sig }, f.Method.ReturnType);
            Check(expression is HOpaque { Text: "struct_bits" } && rejected.Hir.Problems.Count == 1,
                shape + " must not obtain integer bits through a convenient overlaid scalar");
            Check(rejected.Block.Statements.Count == 0 && rejected.Hir.Locals.Count == 0,
                shape + " must reject before snapshotting or reading any alternative");
        }
        foreach (string shape in new[] { "union-reference", "union-pointer", "union-native", "union-bool", "union-padding", "union-unknown" })
            Reject(shape, new Fixture(shape));

        // An inaccessible alternative still participates in layout validity: selecting the public
        // integer must never conceal reference storage, pointers or Boolean normalization.
        foreach (string shape in new[] { "union-reference", "union-pointer", "union-native", "union-bool" })
        {
            var hidden = new Fixture(shape);
            hidden.Struct.Fields.Single(field => field.Name == "alternative").Attrs = 1;
            Reject("private-" + shape, hidden);
        }
        var incompletePublicView = new Fixture("union-bytes", result: Il2CppTypeEnum.U4);
        incompletePublicView.Struct.Fields = incompletePublicView.Struct.Fields.Where(field => field.Name != "d").ToArray();
        Reject("private-overlay-cannot-fill-missing-public-byte", incompletePublicView);

        var notAUnion = new Fixture("union-bytes", result: Il2CppTypeEnum.U4);
        notAUnion.Struct.Flags = TypeDef.SequentialLayout | TypeDef.Sealed | 1;
        Reject("overlap-without-explicit-layout", notAUnion);
    }
}
