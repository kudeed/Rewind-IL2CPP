using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private static int _checks, _positive, _negative;
    private static readonly MethodInfo Run = typeof(HirBuilder).Assembly
        .GetType("Rewind.Analysis.Recover.ListAppendSharedTails", true)!
        .GetMethod("Run", BindingFlags.Static | BindingFlags.NonPublic)!;
    internal static void Check(bool value, string message)
    { _checks++; if (!value) throw new InvalidOperationException(message); }
    internal static int Fold(SharedTailFixture fixture) => (int)Run.Invoke(null, [fixture.Body, fixture.Analysis, fixture.Native])!;

    private static void Main()
    {
        using var runtime = new SharedTailRuntime();
        foreach (var spec in new[] { ("TwoArrayReads", false, 2), ("TwoSourceCalls", true, 2), ("ThreeSourceCalls", true, 3) })
        {
            var f = new SharedTailFixture(spec.Item1, spec.Item2, spec.Item3);
            Check(Fold(f) == spec.Item3, spec.Item1 + ": full shared group");
            Check(f.Body.Blocks.SelectMany(b => b.Statements).Count(s => s is HEval { Expression: HCall call } && call.Method == f.Add) == spec.Item3,
                spec.Item1 + ": one public Add per source arm");
            Check(f.Body.Problems.Count == 0 && !HirPrinter.Print(f.Body).Contains("WriteBarrier", StringComparison.Ordinal), spec.Item1 + ": proven marker closed");
            Check(!f.Body.Blocks.Contains(f.Barrier) && !f.Body.Blocks.Contains(f.ResizeTail), spec.Item1 + ": both shared tails removed");
            for (int i = 0; i < f.Heads.Length; i++)
                Check(f.Heads[i].Statements.Take(f.Prefix[i].Length).SequenceEqual(f.Prefix[i]), spec.Item1 + ": original effectful prefix identity");
            string after = f.Snapshot();
            Check(Fold(f) == 0 && f.Snapshot() == after, spec.Item1 + ": idempotent");
            runtime.Add(f); _positive++;
        }
        void Bad(string name, Action<SharedTailFixture> mutate)
        {
            var f = new SharedTailFixture(name, true);
            mutate(f);
            string before = f.Snapshot();
            HBlock[] blocks = f.Body.Blocks.ToArray(); HVar[] locals = f.Body.Locals.ToArray();
            HStmt[][] statements = blocks.Select(b => b.Statements.ToArray()).ToArray();
            Check(Fold(f) == 0, name + ": refused");
            Check(before == f.Snapshot() && blocks.SequenceEqual(f.Body.Blocks) && locals.SequenceEqual(f.Body.Locals), name + ": unchanged graph/locals/diagnostics");
            for (int i = 0; i < blocks.Length; i++) Check(statements[i].SequenceEqual(blocks[i].Statements), name + ": atomic statement identity");
            _negative++;
        }
        Bad("IncompleteSecondVersion", f => f.Heads[1].Statements.RemoveAt(f.Prefix[1].Length + 1));
        Bad("VersionIncrementTwo", f => ((HConst)((HBinary)((HAssign)f.Heads[1].Statements[^3]).Value).Right).Value = 2);
        Bad("CheckedVersionIncrement", f => ((HBinary)((HAssign)f.Heads[1].Statements[^3]).Value).Op = HBinaryOp.AddOvf);
        Bad("SignedCapacity", f => ((HCompare)((HBranch)f.Heads[1].Statements[^1]).Condition).Op = HCompareOp.Le);
        Bad("SwappedCapacityEdges", f => { var b = (HBranch)f.Heads[1].Statements[^1]; (b.WhenTrue, b.WhenFalse) = (b.WhenFalse, b.WhenTrue); });
        Bad("WrongArrayCapacity", f => ((HArrayLength)((HCompare)((HBranch)f.Heads[1].Statements[^1]).Condition).Left).Array = f.L(f.Arrays[0]));
        Bad("WrongFieldIdentity", f => ((HField)((HAssign)f.Fast[1].Statements[0]).Target).Field = f.Version);
        Bad("WrongClosedOwner", f => ((HField)((HAssign)f.Heads[1].Statements[^4]).Value).DeclaringType = f.ListDefinition.Sig);
        Bad("DifferentFastItem", f => ((HAssign)f.Fast[1].Statements[1]).Value = f.L(f.Values[0]));
        Bad("DifferentSlowItem", f => ((HAssign)f.Slow[1].Statements[0]).Value = new HConst("changed", f.String));
        Bad("WrongSharedItem", f => ((HAssign)f.Slow[1].Statements[0]).Target = f.L(f.Values[0]));
        Bad("WrongAddressIndex", f => ((HElement)((HAddressOf)((HAssign)f.Fast[1].Statements[2]).Value).Target).Index = f.L(f.Counts[0]));
        Bad("DifferentAddressPhi", f => ((HAssign)f.Fast[1].Statements[2]).Target = f.L(f.Body.NewLocal(f.Byref, "wrong")));
        Bad("InterveningHirEffect", f => f.Fast[1].Statements.Insert(2, f.Log("unexpected")));
        Bad("InterveningSlowEffect", f => f.Slow[1].Statements.Insert(1, f.Log("unexpected")));
        Bad("SharedTailEffect", f => f.Barrier.Statements.Insert(1, f.Log("unexpected")));
        Bad("DifferentTailContinuation", f => ((HJump)f.ResizeTail.Statements[^1]).Target = f.Select);
        Bad("ThirdFastIncoming", f => ((HBranch)f.Entry.Statements[^1]).WhenTrue = f.Fast[0]);
        Bad("ThirdSlowIncoming", f => ((HBranch)f.Entry.Statements[^1]).WhenTrue = f.Slow[0]);
        Bad("ThirdBarrierIncoming", f => ((HBranch)f.Entry.Statements[^1]).WhenTrue = f.Barrier);
        Bad("ThirdResizeIncoming", f => ((HBranch)f.Entry.Statements[^1]).WhenTrue = f.ResizeTail);
        Bad("ArrayEscapes", f => f.Continuation.Statements.Insert(0, new HEval(new HOpaque("escape", f.L(f.Arrays[1])))));
        Bad("CountEscapes", f => f.Continuation.Statements.Insert(0, new HEval(new HOpaque("escape", f.L(f.Counts[1])))));
        Bad("PointerEscapes", f => f.Continuation.Statements.Insert(0, new HEval(new HOpaque("escape", f.L(f.Pointer)))));
        Bad("SharedItemEscapes", f => f.Continuation.Statements.Insert(0, new HEval(new HOpaque("escape", f.L(f.ItemPhi)))));
        Bad("SourceAddressFlag", f => f.Values[0].AddressTaken = true);
        Bad("ReceiverAddressFlag", f => f.Receiver.AddressTaken = true);
        Bad("SyntacticSourceAddress", f => f.Entry.Statements.Insert(0, new HEval(new HOpaque("escape", new HAddressOf(f.L(f.Values[0])) { Type = f.Byref }))));
        Bad("ProtectedHead", f => f.Heads[0].Scope = 0);
        Bad("ProtectedTail", f => f.Barrier.Scope = 1);
        Bad("UnrelatedEh", f => f.Body.TryRegions[0] = new HTryRegion { Index = 0, Entry = f.Entry, HandlerEntry = f.Continuation, Exception = f.Receiver });
        Bad("NonPublicAdd", f => f.Add.Flags = 1);
        Bad("OverridableAdd", f => f.Add.Flags = 6 | MethodDef.Virtual);
        Bad("OverridableCount", f => f.Count.Flags = 6 | MethodDef.Virtual);
        Bad("GenericResize", f => f.Resize.GenericParameters = [new GenericParam { Name = "TMethod", IsMethodParameter = true, OwnerMethod = f.Resize }]);
        Bad("AmbiguousResizeCall", f => ((HCall)((HEval)f.ResizeTail.Statements[0]).Expression).Alternatives.Add(f.Resize));
        Bad("PublicResizeWrongContract", f => f.Resize.Flags = 6);
        Bad("UnregisteredField", f => f.ListDefinition.Fields = [f.Size, f.Version]);
        Bad("WrongAssembly", f => f.ListDefinition.Assembly.Name = "GamePretendingToBeBcl");
        Bad("ForeignElementParameter", f => f.Add.Parameters[0].Type = f.Model.Sigs.GenericParam(
            new GenericParam { Index = 9, Position = 0, Name = "U", OwnerType = f.Host }));
        Bad("WrongItemsParameterOwner", f => f.Items.Type = f.Model.Sigs.SzArray(f.Model.Sigs.GenericParam(
            new GenericParam { Index = 9, Position = 0, Name = "U", OwnerType = f.Host })));
        Bad("VariantListMetadata", f => f.ListDefinition.GenericParameters[0].Flags = GenericParam.Covariant);
        Bad("ListImplementationItself", f => f.Caller.DeclaringType = f.ListDefinition);
        Bad("UnknownMarkerSameText", f => ((CallInfo)f.NativeCall.Aux!).Target = 0x8810);
        Bad("WrongMarkerText", f => ((HOpaque)((HEval)f.Barrier.Statements[0]).Expression).Text = "unknown");
        Bad("UncertifiedHelper", f =>
        {
            ((CallInfo)f.NativeCall.Aux!).Target = 0x8810;
            f.Analysis.Helpers.Add(0x8810, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "not mark-only"));
        });
        Bad("ReturningHelper", f =>
        {
            ((CallInfo)f.NativeCall.Aux!).Target = 0x8820;
            f.Analysis.Helpers.Add(0x8820,
                new HelperInfo(HelperKind.WriteBarrier, 1, false, true, "returns a real value") { ManagedStoreBarrierOnly = true });
        });
        Bad("WrongPhysicalSlot", f => ((CallInfo)f.NativeCall.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Bad("IndirectHelper", f => ((CallInfo)f.NativeCall.Aux!).Indirect = true);
        Bad("IntrinsicHelper", f => ((CallInfo)f.NativeCall.Aux!).Intrinsic = "unknown");
        Bad("TailHelper", f => f.NativeCall.Op = Op.TailCall);
        Bad("LiveReturn", f =>
        {
            Node projection = f.Native.NewNode(Op.Proj, VT.I64, f.NativeBarrier, f.NativeCall); projection.Imm = CallResult.IntReturn;
            f.NativeBarrier.Nodes.Insert(1, projection);
            f.Native.Blocks[f.Continuation.Id].Nodes[^1].In = [projection];
        });
        Bad("WrongPhiAddress", f => f.NativePointer.In[1] = f.NativePointer.In[0]);
        Bad("StaleNativePredOrder", f => f.NativeBarrier.Preds.Reverse());
        Bad("MissingNativeIncoming", f => f.NativeBarrier.Preds.RemoveAt(1));
        Bad("ExtraNativeIncoming", f => SharedTailFixture.Link(f.Native.Entry, f.NativeBarrier));
        Bad("WrongNativeStorePc", f => f.NativeElementStores[1].Addr += 4);
        Bad("WrongNativeStoreWidth", f => f.NativeElementStores[1].In[1] = f.NativeSizeStores[1].In[1]);
        Bad("WrongNativeAddress", f => f.NativeElementStores[1].In[0] = f.NativeElementStores[0].In[0]);
        Bad("NativeInterveningCall", f =>
        {
            Block b = f.NativeElementStores[1].Block!;
            Node call = f.Native.NewNode(Op.Call, VT.None, b); call.Aux = new CallInfo { Target = 0x9990 };
            b.Nodes.Insert(b.Nodes.IndexOf(f.NativeElementStores[1]), call);
        });
        Bad("NativeAddressEscape", f =>
        {
            Block b = f.Native.Blocks[f.Continuation.Id];
            Node use = f.Native.NewNode(Op.Return, VT.None, b, f.NativeElementStores[1].In[0]); b.Nodes.Insert(0, use);
        });
        Bad("NativeProtected", f => f.NativeElementStores[1].Block!.Scope = 0);
        Bad("MarkerPcMismatch", f => f.Barrier.Statements[0].Address += 4);
        Bad("DuplicateMarkerPc", f =>
        {
            Node duplicate = f.Native.NewNode(Op.Call, VT.None, f.Native.Entry, f.NativePointer);
            duplicate.Addr = f.NativeCall.Addr; duplicate.Aux = f.NativeCall.Aux; f.Native.Entry.Nodes.Insert(0, duplicate);
        });
        Bad("AddressCopyPcMismatch", f => f.Fast[1].Statements[2].Address += 4);
        int cases = runtime.Run();
        Console.WriteLine($"LIST_APPEND_SHARED_TAIL_SMOKE_PASS positive={_positive} negative={_negative} clr={cases} checks={_checks} actual_body_emitter=true whole_hir=true native_barrier_proof=true atomic_shared_group=true");
    }
}
