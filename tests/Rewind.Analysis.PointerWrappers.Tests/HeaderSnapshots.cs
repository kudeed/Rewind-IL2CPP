using System.Collections;
using System.Reflection;
using System.Runtime.InteropServices;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static partial class Program
{
    private static void EmitSnapshotMutator(Fixture f, AssemblyEmitter emitter, ILProcessor il)
    {
        // Independent callee oracle: mutate the allocated header, without going through recovered HIR.
        // The wrapper has exactly one native-pointer word.
        if (f.Operation == "snapshot-raw") il.Append(il.Create(OpCodes.Ldarg_0));
        else
        {
            il.Append(il.Create(OpCodes.Ldarga, emitter[f.Producer].Parameters[0]));
            il.Append(il.Create(OpCodes.Ldind_I));
        }
        il.Append(il.Create(OpCodes.Conv_I));
        il.Append(il.Create(OpCodes.Ldc_I4_8));
        il.Append(il.Create(OpCodes.Ldarg_1));
        var write = typeof(Marshal).GetMethod(nameof(Marshal.WriteInt32), [typeof(IntPtr), typeof(int), typeof(int)])!;
        il.Append(il.Create(OpCodes.Call, emitter[f.Producer].Module.ImportReference(write)));
        il.Append(il.Create(OpCodes.Ret));
    }

    private static HMethod PeekBeforeBuild(Fixture f)
    {
        var lifted = new MethodPipeline(f.Analysis).Lift(f.Run);
        var builder = new HirBuilder(f.Analysis, lifted);
        // The regular builder binds parameters before any planning can ask what a value means.
        // Model a planning peek after that binding, before ProcessBlock reaches the saved load.
        typeof(HirBuilder).GetMethod("BindParameters", All)!.Invoke(builder, null);
        var nodes = lifted.Function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead).ToArray();
        Node load = nodes.Single(n => n.Op == Op.Load && n.Addr == 0x100C && n.Type == VT.I32);
        Node saved = f.Operation == "snapshot-wide"
            ? nodes.Single(n => n.Op == Op.SExt && n.In.Length == 1 && ReferenceEquals(n.In[0], load))
            : load;
        object meaning = typeof(HirBuilder).GetMethod("Peek", All)!.Invoke(builder, [saved])!;
        Check(meaning.GetType().Name == "SVal", "The planning peek resolves a value, not an address or unknown marker");
        HExpr value = (HExpr)Get(meaning, "Expr");
        while (value is HConv convert) value = convert.Operand;
        Check(value is HField or HDeref, "The cached expression still reads mutable memory before materialization");
        Console.WriteLine($"Planning peek: %{saved.Id} {saved.Op}, memory expression={value.GetType().Name}");
        HMethod hir = builder.Build();
        Check(((HashSet<Node>)Get(builder, "_materialize")).Contains(saved),
            "The real materialization planner requires the cached value to survive the branch and mutation");
        return hir;
    }

    private static unsafe object SnapshotArgument(Compiled compiled, IntPtr memory) =>
        compiled.Fixture.Operation == "snapshot-raw"
            ? Pointer.Box(memory.ToPointer(), compiled.Run.GetParameters()[0].ParameterType)
            : Value(compiled.Wrapper, memory);

    private static void HeaderSnapshotClr()
    {
        // The cached case comes first so running this new group on the previous binary demonstrates the
        // concrete regression before any extra cases execute. The normal cases exercise the full pipeline.
        foreach (bool peek in new[] { true, false })
        foreach (string operation in new[] { "snapshot", "snapshot-raw", "snapshot-wide" })
        {
            var fixture = new Fixture(operation);
            var compiled = Compile(fixture, peek ? PeekBeforeBuild(fixture) : null);
            IntPtr memory = Marshal.AllocHGlobal(16);
            try
            {
                Marshal.WriteInt64(memory, 0);
                Marshal.WriteInt32(memory, 12, 12345);
                foreach (int original in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
                foreach (int callPath in new[] { 0, 1 })
                {
                    int replacement = original ^ 0x5A5A5A5A;
                    Marshal.WriteInt32(memory, 8, original);
                    compiled.Owner.GetField("Calls")!.SetValue(null, 0);
                    long actual = Convert.ToInt64(compiled.Run.Invoke(null,
                        [SnapshotArgument(compiled, memory), replacement, callPath]));
                    Check(actual == original,
                        $"The old header value is captured before a mutating call or alias store " +
                        $"(operation={operation}, peek={peek}, callPath={callPath}, actual={actual}, expected={original})");
                    Check(Marshal.ReadInt32(memory, 8) == replacement &&
                        Marshal.ReadInt32(memory, 12) == 12345 &&
                        (int)compiled.Owner.GetField("Calls")!.GetValue(null)! == callPath,
                        "The selected mutation executes once, changes the same allocation, and leaves the adjacent field intact");
                }
            }
            finally { Marshal.FreeHGlobal(memory); }
        }
        CachedMaterializationBoundaries();
    }

    private static void CachedMaterializationBoundaries()
    {
        var fixture = new Fixture("direct");
        var builder = fixture.Direct();
        var h = (HMethod)Get(builder, "_h");
        var fn = (Function)Get(builder, "_fn");
        var block = new HBlock { Id = 0 }; h.Blocks.Add(block);
        typeof(HirBuilder).GetField("_cur", All)!.SetValue(builder, block);
        var cache = (IDictionary)Get(builder, "_sem");
        Type scalar = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!;
        Type reference = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SRef", true)!;
        TypeSig i4 = fixture.Primitive(Il2CppTypeEnum.I4);
        HVar local = h.NewLocal(i4);
        HExpr[] stable = [new HConst(17, i4), new HArg(0) { Type = fixture.WrapperType }, new HLocal(local) { Type = i4 }];
        MethodInfo materialize = typeof(HirBuilder).GetMethod("Materialize", All, null, [typeof(Node)], null)!;
        foreach (HExpr value in stable)
        {
            Node n = fn.NewNode(Op.Load, VT.I32, fn.Entry);
            object meaning = Activator.CreateInstance(scalar, All, null, [value], null)!;
            cache[n] = meaning;
            int before = block.Statements.Count;
            materialize.Invoke(builder, [n]);
            if (value is HConst)
                Check(ReferenceEquals(cache[n], meaning) && block.Statements.Count == before,
                    "An immutable constant does not require a capture");
            else
                Check(!ReferenceEquals(cache[n], meaning) && block.Statements.Count == before + 1 &&
                    block.Statements.Last() is HAssign assignment && ReferenceEquals(assignment.Value, value),
                    "A native load captures the current argument or local before subsequent mutation");
            materialize.Invoke(builder, [n]);
            Check(block.Statements.Count == before + (value is HConst ? 0 : 1), "Capture remains idempotent");
        }
        Node address = fn.NewNode(Op.Load, VT.I64, fn.Entry);
        var location = new HLocal(local) { Type = i4 };
        object byRef = Activator.CreateInstance(reference, All, null, [location, i4], null)!;
        cache[address] = byRef;
        int statements = block.Statements.Count, locals = h.Locals.Count;
        materialize.Invoke(builder, [address]);
        Check(ReferenceEquals(cache[address], byRef) && ReferenceEquals(Get(byRef, "Location"), location) &&
            block.Statements.Count == statements && h.Locals.Count == locals,
            "A cached reference keeps its storage identity instead of capturing the referenced value");
    }
}
