using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;

// The real 1BE0 shape has an observable STR WZR,[SP,#108] on one
// exceptional route. These fixtures preserve that store, and distinguish it
// from both the unchanged normal frame and exceptions taking the other pad.
internal static class FrameLandingPrefixCases
{
    private static int _positive, _negative, _runtime;

    internal static void Run()
    {
        foreach (var variant in new[] { (Root: 0x1000UL, Offset: 32, Split: false),
                     (Root: 0x4000UL, Offset: 48, Split: true) })
        {
            NativeCase fixture = Create(variant.Root, variant.Offset, variant.Split);
            var result = fixture.Pipeline(function => Inspect(function, fixture));
            if (result.Body.Problems.Count != 0) Console.WriteLine(HirPrinter.Print(result.Body));
            Program.Check(result.Body.Problems.Count == 0 && result.Body.TryRegions.Count == 1,
                "retained frame-prefix completes the existing pipeline with its original catch: " +
                string.Join(";", result.Body.Problems));
            Program.Check(Current(Choice(result.Lifted.Function), out string why),
                "private route choice survives the production pass order: " + why);
            Program.Check(result.Body.FrameTypes.Count != 0,
                "the original physical frame remains separate from the private route local");
            _runtime += Emitted.Verify(fixture, result.Body, Expected);
            _positive++;
        }

        Boundary("64-bit store is not the proved low-word prefix", f =>
            f.Image.Put(Prefix(f), 0xF90003FFu | 4u << 10));
        Boundary("nonzero source is not the retained zero prefix", f =>
            f.Image.Put(Prefix(f), FrameStore(f.Register, 32)));
        Boundary("object memory is not the native frame", f =>
            f.Image.Put(Prefix(f), NativeCase.Store(31, 19)));
        Boundary("additional visible store remains unproved", f =>
        {
            f.Image.Put(Prefix(f) + 4, FrameStore(31, 36));
            f.Image.Put(Prefix(f) + 8, NativeCase.Branch(Prefix(f) + 8, f.Pad));
        });
        Boundary("normal control flow cannot enter the alternate prefix", f =>
            f.Image.Put(f.Calls[^1] + 4, NativeCase.Branch(f.Calls[^1] + 4, Prefix(f))));
        Boundary("mid-body SP subtraction is not a fixed frame", f =>
            f.Image.Put(f.Body, 0xD10043FFu)); // sub sp,sp,#16
        Boundary("SP writeback cannot be hidden by the GPR-only write set", f =>
            f.Image.Put(f.Body, 0xB81F0FFFu)); // str wzr,[sp,#-16]!
        Boundary("frame deallocation must lead directly to RET", f =>
            f.Image.Put(f.Body, 0x910103FFu)); // add sp,sp,#64
        Boundary("duplicate LSDA ownership is not a choice proof", f =>
            f.Table.CallSites.Add(new(f.Calls[1], f.Calls[1] + 4, f.Pads[0], 1, 1)));
        Boundary("runtime unwind entry cannot acquire a program-call capture", f =>
        {
            int index = f.Table.CallSites.FindIndex(site => site.Start == f.Calls[1]);
            CallSite site = f.Table.CallSites[index];
            f.Table.CallSites[index] = site with { Start = site.Start - 4 };
            f.Table.CallSites[index - 1] = f.Table.CallSites[index - 1] with { End = site.Start - 4 };
            f.Image.Put(site.Start - 4, NativeCase.Branch(site.Start - 4, f.EndCatch, true));
        });

        Changed("native prefix changed", (f, _, _) => f.Image.Put(Prefix(f), FrameStore(31, 36)));
        Changed("original LSDA route changed", (f, _, _) =>
        {
            int index = f.Table.CallSites.FindIndex(site => site.Start == f.Calls[1]);
            f.Table.CallSites[index] = f.Table.CallSites[index] with { LandingPad = f.Pad };
        });
        Changed("capture choice changed", (_, function, cell) =>
        {
            Node store = Captures(function, cell).Single(s => s.In[1].Imm == 1);
            Node changed = function.NewNode(Op.Const, VT.I32, null); changed.Imm = 0;
            store.In[1] = changed;
        });
        Changed("capture moved after the original throw point", (_, function, cell) =>
        {
            Node store = Captures(function, cell)[0], call = CallAfter(function, store);
            Block block = store.Block!; block.Nodes.Remove(store);
            block.Nodes.Insert(block.Nodes.IndexOf(call) + 1, store);
        });
        Changed("original call target changed", (_, function, cell) =>
            ((CallInfo)CallAfter(function, Captures(function, cell)[0]).Aux!).Target += 4);
        Changed("removed call needs its existing explicit transfer contract", (_, function, cell) =>
            CallAfter(function, Captures(function, cell)[0]).Dead = true);

        Console.WriteLine($"FRAME_LANDING_PREFIX_RETAINED_PASS positive={_positive} negative={_negative} runtime={_runtime}");
    }

    private static NativeCase Create(ulong root = 0x1000, int offset = 32, bool split = false)
    {
        var fixture = new NativeCase(root: root, split: split);
        fixture.Image.Put(root, 0xD10103FFu); // sub sp,sp,#64
        fixture.Image.Put(root + 4, NativeCase.Move(19, 0, true));
        fixture.Image.Put(root + 8, NativeCase.Move(20, 1, false));
        fixture.Image.Put(root + 12, NativeCase.Load(fixture.Register, 19));
        fixture.Image.Put(root + 16, FrameStore(fixture.Register, offset));
        fixture.Image.Put(root + 20, NativeCase.Branch(root + 20, fixture.Body));
        fixture.Image.Put(Prefix(fixture), FrameStore(31, offset));
        fixture.Image.Put(Prefix(fixture) + 4, NativeCase.Branch(Prefix(fixture) + 4, fixture.Pad));
        for (int i = 0; i < fixture.Table.CallSites.Count; i++)
        {
            CallSite site = fixture.Table.CallSites[i];
            if (site.Catches) fixture.Table.CallSites[i] = site with {
                LandingPad = site.Start == fixture.Calls[1] ? fixture.Pads[0] : fixture.Pad
            };
        }
        foreach (ulong pc in new[] { fixture.Normal, fixture.Result })
        {
            fixture.Image.Put(pc, 0xB94003E0u | (uint)(offset / 4) << 10); // ldr w0,[sp,#offset]
            fixture.Image.Put(pc + 4, 0x910103FFu); // add sp,sp,#64
            fixture.Image.Put(pc + 8, 0xD65F03C0u);
        }
        return fixture;
    }

    private static void Inspect(Function function, NativeCase fixture)
    {
        object cell = Choice(function);
        Program.Check(Current(cell, out string why), "actual full native lift seals the route choice: " + why);
        Node address = Field<Node>(cell, "Address"), read = Property<Node>(cell, "Read");
        Node[] stores = Captures(function, cell);
        Program.Check(stores.Length == fixture.Calls.Length + 1 &&
            stores.Select(store => store.Addr).ToHashSet().SetEquals(fixture.Calls.Append(fixture.Cold)),
            "every original protected call, including the explicit throw, has one route capture");
        Program.Check(stores.All(store => store.In[1].Op == Op.Const && store.In[1].Type == VT.I32 &&
            store.In[1].Imm == (store.Addr == fixture.Calls[1] ? 1 : 0)),
            "only the original alternate LSDA route captures one; all other throw points capture zero");
        Program.Check(address.Op == Op.Idiom && address.Imm == (long)IdiomKind.ExceptionScalarAddress &&
            read.Block is { Scope: 1, Succs.Count: 2 } &&
            read.Block.Succs[0].Start == Prefix(fixture) && read.Block.Succs[1].Start == fixture.Pad,
            "one private non-frame landing read selects the original two handler entries");
        Node branch = read.Block!.Nodes.Last(node => !node.Dead);
        Program.Check(branch is { Op: Op.Branch, In.Length: 1 } &&
            branch.In[0] is { Op: Op.CmpNe, In.Length: 2 } comparison &&
            ReferenceEquals(comparison.In[0], read) && comparison.In[1] is { Op: Op.Const, Imm: 0 },
            "the true alternate route is exactly the captured nonzero choice");
        Node[] retained = function.Blocks.SelectMany(block => block.Nodes).Where(node =>
            !node.Dead && node.Op == Op.Store && node.Addr == Prefix(fixture)).ToArray();
        Program.Check(retained is [var original] && original.Block?.Scope == 1 &&
            original.In.Length == 2 && original.In[1] is { Op: Op.Const, Type: VT.I32, Imm: 0 } &&
            !ReferenceEquals(original.In[0], address),
            "the physical zero store survives once at its original handler PC, separate from the private capture");
    }

    private static void Boundary(string name, Action<NativeCase> change)
    {
        NativeCase fixture = Create(); change(fixture);
        Function? function = fixture.Lift();
        Program.Check(function == null && !string.IsNullOrWhiteSpace(fixture.LiftFailure),
            name + ": native planner must refuse, got " + (fixture.LiftFailure ?? "a lifted function"));
        _negative++;
    }

    private static void Changed(string name, Action<NativeCase, Function, object> change)
    {
        NativeCase fixture = Create();
        Function function = fixture.Lift() ?? throw new InvalidOperationException("route baseline refused: " + fixture.LiftFailure);
        object cell = Choice(function);
        Program.Check(Current(cell, out string before), name + ": baseline certificate is current: " + before);
        change(fixture, function, cell);
        Program.Check(!Current(cell, out _), name + ": existing Current cannot consume the changed capture");
        _negative++;
    }

    // This is the native fixture's direct control-flow interpretation. Its
    // physical frame starts with the initial value and changes only when site 1
    // throws. Normal Work effects still update Packet.State in original order.
    private static (int Answer, int State, List<string> Events) Expected(int initial, int failAt)
    {
        int state = initial;
        var events = new List<string>();
        for (int site = 0; site < 6; site++)
        {
            if (site == 1) state = -1;
            if (site == 2) state = 7;
            events.Add($"{site}:{state}");
            if (site == failAt) return (site == 1 ? 0 : initial, state, events);
            state = unchecked(state + 1000);
            if (site == 0 && failAt == 9) return (initial, state, events);
        }
        return (initial, state, events);
    }

    private static ulong Prefix(NativeCase fixture) => fixture.Split ? fixture.Pads[0] - 0x10 : fixture.Pads[0];
    private static uint FrameStore(byte register, int offset) => 0xB90003E0u | (uint)(offset / 4) << 10 | register;
    private static object Choice(Function function) => function.Blocks.SelectMany(block => block.Nodes)
        .SelectMany(node => node.In).Select(node => node.Aux)
        .Where(value => value?.GetType().FullName == "Rewind.Analysis.Ir.ExceptionScalarState")
        .Cast<object>().Distinct().Single(value => Field<int>(value, "Register") == -1);
    private static Node[] Captures(Function function, object cell) => function.Blocks.SelectMany(block => block.Nodes)
        .Where(node => !node.Dead && node.Op == Op.Store && node.In.Length == 2 &&
            ReferenceEquals(node.In[0], Field<Node>(cell, "Address"))).ToArray();
    private static Node CallAfter(Function function, Node store) => function.Blocks.SelectMany(block => block.Nodes)
        .Single(node => !node.Dead && node.Op == Op.Call && node.Addr == store.Addr);
    private static T Field<T>(object value, string name) => (T)value.GetType().GetField(name, NativeCase.Hidden)!.GetValue(value)!;
    private static T Property<T>(object value, string name) => (T)value.GetType().GetProperty(name, NativeCase.Hidden)!.GetValue(value)!;
    private static bool Current(object cell, out string reason)
    {
        object?[] arguments = [null];
        bool current = (bool)cell.GetType().GetMethod("Current", NativeCase.Hidden)!.Invoke(cell, arguments)!;
        reason = (string?)arguments[0] ?? "unknown"; return current;
    }
}
