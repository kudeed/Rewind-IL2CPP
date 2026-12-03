using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ArrayReceiverStoreCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); }
        void Accept(Fixture f, string label)
        {
            var before = f.Inner.Old.Block.Nodes.ToArray();
            var hir = f.Inner.Old.Hir.Statements.ToArray();
            Check(f.Inner.Match(), label);
            Check(before.SequenceEqual(f.Inner.Old.Block.Nodes) && hir.SequenceEqual(f.Inner.Old.Hir.Statements),
                "array proof observes existing load/store without mutation");
            positive++;
        }
        Accept(new(), "stable array local and index local");
        Accept(new(arrayArgument: true), "stable array argument and index local");
        Accept(new(constantIndex: true), "exact Int32 constant index");
        Accept(new(clonedBinding: true), "same stable identities through copied HElement expression");
        Accept(new(unannotatedIndex: true), "unannotated phi index with an exact Int32 local declaration");
        Accept(new(clonedBinding: true, unannotatedIndex: true), "unannotated index through identical local binding");
        var tail = new Fixture(); tail.Inner.Old.Call.Op = Op.TailCall;
        Accept(tail, "void tail after exact loaded receiver store");
        void Reject(string label, Action<Fixture> change, bool recapture = false)
        {
            var f = new Fixture(); Check(f.Inner.Match(), label + ": positive baseline");
            change(f); if (recapture) f.Inner.Record();
            Check(!f.Inner.Match(), label); negative++;
        }
        Reject("different array identity", f => f.Element.Array = new HLocal(new HVar { Type = f.ArrayType }) { Type = f.ArrayType });
        Reject("index rewritten", f => f.Element.Index = new HArg(99) { Type = f.Int });
        Reject("index type changed", f => f.Element.Index.Type = f.Inner.Old.Long);
        Reject("local index declaration differs", f => ((HLocal)f.Element.Index).Variable.Type = f.Inner.Old.Long);
        Reject("array-producing call is not a retained stable receiver", f => f.Element.Array =
            new HCall { Type = f.ArrayType }, true);
        Reject("arithmetic index is outside the proof", f => f.Element.Index =
            new HBinary(HBinaryOp.Add, new HArg(0) { Type = f.Int }, new HConst(1, f.Int)) { Type = f.Int }, true);
        Reject("receiver element annotation differs", f => f.Element.Type = f.Inner.Old.Object);
        Reject("array local declaration differs", f => ((HLocal)f.Element.Array).Variable.Type = f.Inner.Old.Object);
        Reject("native receiver read removed", f => f.Inner.Old.Block.Nodes.Remove(f.Inner.Old.NativeRoot));
        Reject("native receiver source changed", f => f.Inner.Old.NativeRoot.In[0] = f.Inner.Old.Constant(0x8000));
        Reject("native read after store", f => { f.Inner.Old.Block.Nodes.Remove(f.Inner.Old.NativeRoot);
            f.Inner.Old.Block.Nodes.Insert(f.Inner.Old.Block.Nodes.IndexOf(f.Inner.Old.Call), f.Inner.Old.NativeRoot); });
        Reject("intervening aliasing store before retained store", f => f.BeforeStore(new Node
            { Op = Op.Store, In = [f.Inner.Old.NativeRoot.In[0], f.Inner.Old.Constant(0)] }));
        Reject("intervening read before retained store", f => f.BeforeStore(new Node
            { Op = Op.Load, Type = VT.I64, In = [f.Inner.Old.NativeRoot.In[0]] }));
        Reject("intervening call before retained store", f => f.BeforeStore(new Node
            { Op = Op.Call, Aux = new CallInfo { Target = 0x1234 } }));
        Reject("unknown memory contract on receiver read", f => f.Inner.Old.NativeRoot.Aux = "volatile");
        Reject("live return in another block", f => f.Inner.Old.Projection(CallResult.IntReturn2, true));
        Reject("different GC slot", f => f.Inner.Old.Call.In[0] = f.Inner.Old.At(f.Inner.Old.NativeRoot, 24));
        Reject("missing typed assignment", f => f.Inner.Old.Hir.Statements.Clear());
        Reject("nonvoid tail", f => { f.Inner.Old.Call.Op = Op.TailCall; f.Inner.Old.ManagedVoid = false; });
        var unannotated = new Fixture(unannotatedIndex: true);
        ((HLocal)unannotated.Element.Index).Variable.Type = unannotated.Inner.Old.Long;
        Check(!unannotated.Inner.Match(), "unannotated local declaration cannot become long"); negative++;
        var conflicting = new Fixture(unannotatedIndex: true);
        conflicting.Element.Index.Type = conflicting.Inner.Old.Long;
        Check(!conflicting.Inner.Match(), "phi index annotation cannot conflict with its declaration"); negative++;
        var different = new Fixture(unannotatedIndex: true);
        different.Element.Index = new HLocal(new HVar { Type = different.Int });
        Check(!different.Inner.Match(), "unannotated index local identity cannot change"); negative++;
        Reject("address-taken index is outside the stable local proof", f => ((HLocal)f.Element.Index).Variable.AddressTaken = true);
        var constant = new Fixture(constantIndex: true);
        ((HConst)constant.Element.Index).Value = 2;
        Check(!constant.Inner.Match(), "constant index bits cannot mutate after capture"); negative++;
        Console.WriteLine($"ARRAY_RECEIVER_STORE_SMOKE_PASS positive={positive} negative={negative}");
    }

    private sealed class Fixture
    {
        internal readonly RetainedReferenceStoreFixture Inner = new("nested");
        internal readonly TypeSig Int, ArrayType;
        internal readonly HElement Element;
        internal Fixture(bool arrayArgument = false, bool constantIndex = false, bool clonedBinding = false, bool unannotatedIndex = false)
        {
            var sigs = Inner.Old.Data.Model.Sigs;
            Int = sigs.Primitive(Il2CppTypeEnum.I4);
            TypeSig receiver = Inner.Root.Type!;
            ArrayType = sigs.SzArray(receiver);
            HExpr array = arrayArgument ? new HArg(0) { Type = ArrayType } :
                new HLocal(new HVar { Type = ArrayType }) { Type = ArrayType };
            HExpr index = constantIndex ? new HConst(1, Int) :
                new HLocal(new HVar { Type = Int }) { Type = unannotatedIndex ? null : Int };
            Element = new HElement { Array = array, Index = index, Type = receiver };
            Inner.Root = Inner.RootBinding = Element;
            if (clonedBinding)
            {
                Inner.RootBinding = new HElement {
                    Array = array is HLocal local ? new HLocal(local.Variable) { Type = ArrayType } : new HArg(0) { Type = ArrayType },
                    Index = index is HLocal i ? new HLocal(i.Variable) { Type = unannotatedIndex ? null : Int } : new HConst(1, Int),
                    Type = receiver };
            }
            ((HField)Inner.Old.Assignment.Target).Object = Element;
            Inner.Record();
        }
        internal void BeforeStore(Node node)
        {
            node.Block = Inner.Old.Block;
            Inner.Old.Block.Nodes.Insert(Inner.Old.Block.Nodes.IndexOf(Inner.Old.Store), node);
        }
    }
}
