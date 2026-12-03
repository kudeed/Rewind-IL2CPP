using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
var type = new PrimitiveSig(Il2CppTypeEnum.I8, null);
(HMethod Method, HVar Variable, HBlock Entry, HBlock Test, HBlock Good, HBlock Bad) Case()
{
    var v = new HVar { Type = type, Name = "guard", AddressTaken = true };
    var entry = new HBlock(); var test = new HBlock(); var good = new HBlock(); var bad = new HBlock();
    entry.Statements.Add(new HAssign(new HLocal(v), new HConst(6004495994766836050L, type)));
    entry.Statements.Add(new HJump(test));
    test.Statements.Add(new HBranch(new HCompare(HCompareOp.Ne, new HConst(6004495994766836050L, type), new HLocal(v)), bad, good));
    good.Statements.Add(new HReturn(null)); bad.Statements.Add(new HEval(new HOpaque("original failure"))); bad.Statements.Add(new HReturn(null));
    return (new HMethod { Blocks = [entry, test, good, bad], Locals = [v] }, v, entry, test, good, bad);
}
var positive = Case();
Check(EntryConstantGuards.Run(positive.Method), "entry constant across blocks must fold");
Check(positive.Test.Statements[0] is HJump j && j.Target == positive.Good, "exact original integer selects good edge");
HirCleanup.Run(positive.Method);
Check(!positive.Method.Blocks.Contains(positive.Bad), "existing reachability removes only dead failure block");
foreach (string kind in new[] { "address", "second-write", "early-read", "different-width", "float", "not-entry", "opaque-alias", "implicit-this", "implicit-argument", "non-numeric-type" })
{
    var c = Case();
    switch (kind)
    {
        case "address": c.Good.Statements.Insert(0, new HEval(new HAddressOf(new HLocal(c.Variable)))); break;
        case "second-write": c.Bad.Statements.Insert(0, new HAssign(new HLocal(c.Variable), new HConst(4L, type))); break;
        case "early-read": c.Entry.Statements.Insert(0, new HEval(new HLocal(c.Variable))); break;
        case "different-width": ((HCompare)((HBranch)c.Test.Statements[0]).Condition).Left = new HConst(1, type); break;
        case "float": ((HAssign)c.Entry.Statements[0]).Value = new HConst(double.NaN, type); break;
        case "not-entry": c.Entry.Scope = 0; break;
        case "opaque-alias": c.Good.Statements.Insert(0, new HEval(new HOpaque("unknown", new HLocal(c.Variable)))); break;
        case "implicit-this": c.Good.Statements.Insert(0, new HEval(new HCall { This = new HLocal(c.Variable) })); break;
        case "implicit-argument": c.Good.Statements.Insert(0, new HEval(new HCall { Arguments = [new HLocal(c.Variable)] })); break;
        case "non-numeric-type": var otherType = new PrimitiveSig(Il2CppTypeEnum.Object, null); c.Variable.Type = otherType; ((HAssign)c.Entry.Statements[0]).Value.Type = otherType; break;
    }
    Check(!EntryConstantGuards.Run(c.Method), "must reject " + kind);
    Check(c.Test.Statements[0] is HBranch && c.Method.Blocks.Contains(c.Bad), "original failure preserved " + kind);
}
var eh = Case(); var handler = new HBlock { Scope = 1 }; eh.Test.Scope = 0;
handler.Statements.Add(new HThrow(null)); eh.Method.Blocks.Add(handler);
eh.Method.TryRegions.Add(0, new HTryRegion { Index = 0, Entry = eh.Test, HandlerEntry = handler, Exception = new HVar { Type = type } });
Check(EntryConstantGuards.Run(eh.Method), "entry definition dominates later protected region");
HirCleanup.Run(eh.Method);
Check(eh.Method.TryRegions.Count == 1 && eh.Method.Blocks.Contains(handler), "keep reachable handler and exception behavior");
Console.WriteLine("PASS entry integer guards: exact value, alias, width, definitions, EH");
