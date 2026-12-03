using System.Collections;
using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class CapturedRethrowCases
{
    private const BindingFlags Fields = BindingFlags.Instance | BindingFlags.NonPublic;
    private sealed class Fixture
    {
        internal readonly HirBuilder Builder = (HirBuilder)System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(typeof(HirBuilder));
        internal readonly HMethod Body = new();
        internal readonly HBlock Block = new() { Id = 0, Scope = 1 };
        internal readonly Node Read = new() { Op = Op.Load, Type = VT.I64, Addr = 0x1040 };
        internal readonly TypeSig Type = new PrimitiveSig(Il2CppTypeEnum.Object, null);
        internal readonly HVar Caught, Saved;
        internal readonly HLocal Before, Snapshot;
        internal readonly HAssign Definition;
        internal IDictionary Meanings => (IDictionary)Get("_sem");
        internal IDictionary Captures => (IDictionary)Get("_capturedValues");
        internal Fixture()
        {
            foreach (string name in new[] { "_sem", "_refinedTypeMetadataPhis", "_heldProblems", "_heldUnder",
                "_heldPhiReads", "_capturedValues", "_phiOfVar" })
            {
                FieldInfo field = typeof(HirBuilder).GetField(name, Fields)!;
                field.SetValue(Builder, Activator.CreateInstance(field.FieldType));
            }
            typeof(HirBuilder).GetField("_h", Fields)!.SetValue(Builder, Body);
            Caught = new HVar { Name = "caught", Type = Type };
            Saved = new HVar { Name = "saved", Type = Type };
            Before = new HLocal(Caught) { Type = Type };
            Snapshot = new HLocal(Saved) { Type = Type };
            Definition = new HAssign(Snapshot, Before) { Address = Read.Addr };
            Block.Statements.Add(Definition); Body.Blocks.Add(Block);
            Body.TryRegions.Add(0, new HTryRegion { Index = 0, Exception = Caught });
            Captures[Read] = ((HExpr)Before, (HExpr)Snapshot);
            Bind(Snapshot);
        }
        internal object Get(string field) => typeof(HirBuilder).GetField(field, Fields)!.GetValue(Builder)!;
        internal void Bind(HExpr expression)
        {
            Type value = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!;
            Meanings[Read] = Activator.CreateInstance(value, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic,
                null, new object[] { expression }, null)!;
        }
        internal HVar? Resolve() => (HVar?)typeof(HirBuilder).GetMethod("CaughtExceptionOf", Fields)!.Invoke(Builder, [Read]);
    }
    internal static void Run()
    {
        int assertions = 0;
        void Check(bool ok, string why) { assertions++; if (!ok) throw new InvalidDataException(why); }
        var clean = new Fixture();
        Check(ReferenceEquals(clean.Resolve(), clean.Caught), "An exact captured native read retains the caught exception identity");
        Check(clean.Block.Statements.Count == 1 && ReferenceEquals(clean.Definition.Value, clean.Before),
            "Proof lookup preserves the original capture and evaluation");
        var direct = new Fixture(); direct.Captures.Clear(); direct.Bind(direct.Before);
        Check(ReferenceEquals(direct.Resolve(), direct.Caught), "The existing direct caught-local path remains valid");
        void Reject(string name, Action<Fixture> change)
        {
            var fixture = new Fixture(); change(fixture);
            Check(fixture.Resolve() == null, name + " must not acquire caught identity");
        }
        Reject("unregistered same-type local", f => { f.Captures.Clear(); });
        Reject("missing capture assignment", f => f.Block.Statements.Clear());
        Reject("second assignment", f => f.Block.Statements.Add(new HAssign(f.Snapshot, new HConst(null, f.Type))));
        Reject("changed assignment origin", f => f.Definition.Value = new HConst(null, f.Type));
        Reject("stale native position", f => f.Definition.Address += 4);
        Reject("address-taken temporary", f => f.Saved.AddressTaken = true);
        Reject("phi-owned temporary", f => ((IDictionary)f.Get("_phiOfVar"))[f.Saved] = f.Read);
        Reject("other saved local", f => f.Bind(new HLocal(new HVar { Name = "saved", Type = f.Type }) { Type = f.Type }));
        Reject("changed capture origin", f => f.Captures[f.Read] = ((HExpr)new HLocal(f.Saved) { Type = f.Type }, (HExpr)f.Snapshot));
        Reject("wrong catch region identity", f => f.Body.TryRegions[0].Exception = new HVar { Name = "caught", Type = f.Type });
        Reject("changed expression type", f => f.Bind(new HLocal(f.Saved) { Type = new PrimitiveSig(Il2CppTypeEnum.I8, null) }));
        Check(clean.Resolve() != null, "Negative cases cannot leak into another function's proof state");
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new { group = "captured-rethrow", assertions,
            actual_game_executed = false, native_arm64_executed = false }));
    }
}
