using System.Collections;
using System.Reflection;
using System.Runtime.InteropServices;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class Program
{
    private static void HeaderIndexSnapshotClr()
    {
        foreach (string operation in new[] { "snapshot-index-signed", "snapshot-index-unsigned" })
        {
            var compiled = Compile(new Fixture(operation));
            IntPtr header = Marshal.AllocHGlobal(16), data = Marshal.AllocHGlobal(16 * 4);
            try
            {
                for (int i = 0; i < 16; i++) Marshal.WriteInt32(data, i * 4, 1000 + i * 37);
                int origin = operation == "snapshot-index-signed" ? 8 : 0;
                Marshal.WriteInt64(header, IntPtr.Add(data, origin * 4).ToInt64());
                Marshal.WriteInt32(header, 12, 16);
                int[] originalIndices = operation == "snapshot-index-signed" ? [-3, -1, 0, 1, 3] : [0, 1, 3];
                foreach (int original in originalIndices)
                foreach (int callPath in new[] { 0, 1 })
                {
                    int replacement = original + 4;
                    Marshal.WriteInt32(header, 8, original);
                    compiled.Owner.GetField("Calls")!.SetValue(null, 0);
                    int actual = (int)compiled.Run.Invoke(null, [Value(compiled.Wrapper, header), replacement, callPath])!;
                    int expected = 1000 + (origin + original) * 37;
                    int lateRead = 1000 + (origin + replacement) * 37;
                    Check(actual == expected,
                        $"A typed pointer index uses the captured widened value after mutation " +
                        $"(operation={operation}, callPath={callPath}, oldIndex={original}, newLength={replacement}, actual={actual}, expected={expected}, lateRead={lateRead})");
                    Check(Marshal.ReadInt32(header, 8) == replacement &&
                        (int)compiled.Owner.GetField("Calls")!.GetValue(null)! == callPath,
                        "The alias store or call really changed Length exactly once before the indexed load");
                }
            }
            finally { Marshal.FreeHGlobal(header); Marshal.FreeHGlobal(data); }
        }
        ScaledIndexSnapshotClr();
    }

    private static void ScaledIndexSnapshotClr()
    {
        // The scaled-index consumer has the same snapshot obligation as the pointer consumer. Execute
        // its expression after an independent mutating callee, so a regression is a wrong result,
        // not merely a different choice of temporary or printed expression.
        var fixture = new Fixture("snapshot-index-signed");
        var builder = fixture.Direct();
        var h = (HMethod)Get(builder, "_h"); var fn = (Function)Get(builder, "_fn");
        TypeSig i4 = fixture.Primitive(Il2CppTypeEnum.I4), i8 = fixture.Primitive(Il2CppTypeEnum.I8);
        HExpr receiver = new HArg(0) { Type = fixture.WrapperType };
        var pointerField = fixture.Wrapper.Fields.Single();
        HExpr pointer = new HField { Object = receiver, Field = pointerField, DeclaringType = fixture.WrapperType, Type = pointerField.Type };
        var lengthField = fixture.Header.Fields.Single(f => f.Name == "Length");
        HExpr length = new HField { Object = new HDeref(pointer) { Type = fixture.Header.Sig },
            Field = lengthField, DeclaringType = fixture.Header.Sig, Type = i4 };
        Node load = fn.NewNode(Op.Load, VT.I32, fn.Entry);
        Node widened = fn.NewNode(Op.SExt, VT.I64, fn.Entry, load);
        HVar saved = h.NewLocal(i8, "saved");
        var cache = (IDictionary)Get(builder, "_sem");
        Type scalar = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!;
        cache[load] = Activator.CreateInstance(scalar, All, null, [length], null)!;
        cache[widened] = Activator.CreateInstance(scalar, All, null, [new HLocal(saved) { Type = i8 }], null)!;
        ((HashSet<Node>)Get(builder, "_materialize")).Add(widened);
        HExpr scaled = (HExpr)typeof(HirBuilder).GetMethod("ScaledIndex", All)!.Invoke(builder, [widened, 8L, 4L])!;
        var block = new HBlock { Id = 0 };
        block.Statements.Add(new HAssign(new HLocal(saved) { Type = i8 }, new HConv(HConvKind.I8, length) { Type = i8 }));
        block.Statements.Add(new HEval(new HCall { Method = fixture.Producer, Arguments = [receiver, new HArg(1) { Type = i4 }],
            Type = fixture.Primitive(Il2CppTypeEnum.Void) }));
        block.Statements.Add(new HReturn(scaled)); h.Blocks.Add(block);
        var compiled = Compile(fixture, h);
        IntPtr header = Marshal.AllocHGlobal(16);
        try
        {
            Marshal.WriteInt64(header, 0); Marshal.WriteInt32(header, 12, 16);
            foreach (int original in new[] { -3, 0, 3 })
            {
                Marshal.WriteInt32(header, 8, original); compiled.Owner.GetField("Calls")!.SetValue(null, 0);
                int replacement = original + 7;
                int actual = (int)compiled.Run.Invoke(null, [Value(compiled.Wrapper, header), replacement, 1])!;
                Check(actual == original * 2, $"A scaled element index retains its saved input (actual={actual}, expected={original * 2})");
                Check(Marshal.ReadInt32(header, 8) == replacement &&
                    (int)compiled.Owner.GetField("Calls")!.GetValue(null)! == 1, "The scaled-index oracle observes the real intervening mutation");
            }
        }
        finally { Marshal.FreeHGlobal(header); }
    }
}
