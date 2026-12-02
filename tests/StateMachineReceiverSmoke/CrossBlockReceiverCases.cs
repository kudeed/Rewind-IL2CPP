using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static class CrossBlockReceiverCases
{
    internal static void Run()
    {
        Case("dominating capture", _ => { }, true);
        Case("explicit argument remains its own SSA value", f =>
        {
            f.Callee.Parameters = [new ParamDef { Position = 0, Type = f.Model.Sigs.Primitive(Rewind.Runtime.Il2CppTypeEnum.String) }];
            f.Call.In = [f.Stale, f.Stale];
            ((CallInfo)f.Call.Aux!).Slots.Add(new ArgSlot(ArgSlotKind.IntReg, 1));
        }, true);
        Case("detached capture", f => f.Function.Blocks.Remove(f.Snapshot.Block!), false);
        Case("unreachable capture", f => AddEntry(f, false), false);
        Case("sibling capture does not dominate", f => AddEntry(f, true), false);
        Case("ambiguous field identity", f => f.StateMachine.Fields = [.. f.StateMachine.Fields,
            new FieldDef { Index = 20, Name = "Alias", DeclaringType = f.StateMachine,
                Type = f.Owner.Sig, Offset = 32, Attrs = 6 }], false);
        Case("callee reads incoming receiver", f => Word(f, ReceiverFixture.Target + 4, 0xAA0003E1), false);
        Case("native transfer disagrees", f => Word(f, ReceiverFixture.CallSite, 0xD503201F), false);
        Case("protected guard", f => f.Guard.Scope = 0, false);
        Case("effect before consuming call", f =>
        {
            Node effect = f.Function.NewNode(Op.Call, VT.None, f.Continuation, [f.Self]);
            effect.Aux = new CallInfo { Target = f.After.Address,
                Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
            f.Continuation.Nodes.Insert(0, effect);
        }, false);
    }

    private static void Case(string name, Action<ReceiverFixture> mutate, bool accepted)
    {
        var f = new ReceiverFixture(Shape.CrossBlockCapture);
        mutate(f);
        Node[] before = f.Call.In.ToArray();
        var normalizer = new Normalizer(f.Analysis);
        typeof(Normalizer).GetField("_fn", ReceiverFixture.Private)!.SetValue(normalizer, f.Function);
        var result = new NormalizeResult();
        typeof(Normalizer).GetField("_result", ReceiverFixture.Private)!.SetValue(normalizer, result);
        var method = typeof(Normalizer).GetMethod("KeepUnprovedInstanceReceiverGuard", ReceiverFixture.Private)!;
        bool keep = (bool)method.Invoke(normalizer, [f.Guard, f.Continuation, f.Branch.In[0], 0])!;
        Program.Check(ReferenceEquals(f.Call.In[0], accepted ? f.Snapshot : before[0]), name + ": exact receiver provenance");
        Program.Check(accepted ? !keep : keep, name + ": original guard retained on rejected proof");
        Program.Check(f.Call.In.Skip(1).SequenceEqual(before.Skip(1)), name + ": every explicit native argument unchanged");
        Program.Check(result.ReceiverNotes.Count == (accepted ? 1 : 0), name + ": proof note only on restoration");
        Program.Check(f.Branch.Op == Op.Branch && f.Guard.Succs.Contains(f.Failure), name + ": proof itself does not delete guard");
    }

    private static void AddEntry(ReceiverFixture f, bool bypass)
    {
        Block capture = f.Snapshot.Block!;
        var entry = new Block { Id = 10, Start = ReceiverFixture.Start - 4, End = ReceiverFixture.Start };
        f.Function.Blocks.Insert(0, entry);
        Node term = f.Function.NewNode(bypass ? Op.Branch : Op.Jump, VT.None, entry,
            bypass ? [f.Self] : []);
        entry.Nodes.Add(term);
        entry.Succs.Add(f.Guard); f.Guard.Preds.Add(entry);
        if (bypass) { entry.Succs.Add(capture); capture.Preds.Add(entry); }
    }

    private static void Word(ReceiverFixture f, ulong at, uint word) =>
        f.Image.Put(at, word);
}
