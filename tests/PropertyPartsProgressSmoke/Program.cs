using System.Runtime.CompilerServices;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

using var watchdog = new System.Threading.Timer(_ => {
    Console.Error.WriteLine("PROPERTY_PARTS_PROGRESS_FAIL: pass did not terminate within three seconds.");
    Environment.Exit(1);
}, null, TimeSpan.FromSeconds(3), Timeout.InfiniteTimeSpan);

static void Check(bool value, string message) { if (!value) throw new InvalidOperationException(message); }
static TypeDef Type(string name)
{
    var value = new TypeDef { Name = name, Namespace = "Fixture", IsValueType = true };
    value.Sig = new TypeDefSig(value);
    return value;
}
var number = new PrimitiveSig(Il2CppTypeEnum.I4, null);
var nothing = new PrimitiveSig(Il2CppTypeEnum.Void, null);
var parts = Type("Parts");
var holder = Type("Holder");
var root = Type("Root");
var caller = Type("Caller");
var x = new FieldDef { Name = "X", DeclaringType = parts, Type = number, Attrs = 6 };
var y = new FieldDef { Name = "Y", DeclaringType = parts, Type = number, Attrs = 6 };
parts.Fields = [x, y];
var backing = new FieldDef { Name = "<Position>k__BackingField", DeclaringType = holder, Type = parts.Sig, Attrs = 1 };
var held = new FieldDef { Name = "Held", DeclaringType = root, Type = holder.Sig, Attrs = 6 };
var getter = new MethodDef { Name = "get_Position", DeclaringType = holder, ReturnType = parts.Sig, Flags = 6 };
var setter = new MethodDef { Name = "set_Position", DeclaringType = holder, ReturnType = nothing, Flags = 6,
    Parameters = [new ParamDef { Name = "value", Type = parts.Sig }] };
holder.Fields = [backing];
holder.Methods = [getter, setter];
holder.Properties = [new PropertyDef { Name = "Position", DeclaringType = holder, Getter = getter, Setter = setter }];
root.Fields = [held];
var current = new MethodDef { Name = "WriteParts", DeclaringType = caller, ReturnType = nothing, Flags = MethodDef.Static };
var program = (ProgramAnalysis)RuntimeHelpers.GetUninitializedObject(typeof(ProgramAnalysis));
// Auto-property metadata fully proves the fixture accessors; no native decoder or program tables are used.
HExpr LocalOwner() => new HLocal(new HVar { Type = holder.Sig, Name = "owner" }) { Type = holder.Sig };
HExpr IndirectOwner() => new HField { Field = held, Type = holder.Sig,
    Object = new HDeref(new HArg(0) { Type = new ByRefSig(root.Sig) }) { Type = root.Sig } };
HExpr EffectOwner() => new HField { Field = held, Type = holder.Sig,
    Object = new HOpaque("effectful_receiver", []) { Type = root.Sig } };
HAssign Assign(HExpr owner, FieldDef field, int value) => new(
    new HField { Field = field, Type = number, Object = new HField {
        Field = backing, Object = owner, Type = parts.Sig } },
    new HConst(value, number));
int cases = 0;
void RejectEmptyRun(string label, HExpr owner, bool prefix, FieldDef field)
{
    var original = Assign(owner, field, 17);
    var block = new HBlock();
    if (prefix) block.Statements.Add(new HEval(new HConst(0, number)));
    block.Statements.Add(original);
    int before = block.Statements.Count;
    var method = new HMethod { Method = current, Blocks = [block] };
    AccessorFolding.Run(method, program);
    Check(block.Statements.Count == before, label + ": inserted phantom statements");
    Check(method.Locals.Count == 0, label + ": allocated a phantom temporary");
    Check(ReferenceEquals(block.Statements[^1], original), label + ": lost the original assignment");
    Check(block.Statements.OfType<HEval>().All(e => e.Expression is not HCall), label + ": invented accessor calls");
    cases++;
}
RejectEmptyRun("indirect receiver at zero", IndirectOwner(), false, x);
RejectEmptyRun("indirect receiver after prefix", IndirectOwner(), true, x);
RejectEmptyRun("effectful receiver preserved", EffectOwner(), true, x);
var staticPart = new FieldDef { Name = "StaticX", DeclaringType = parts, Type = number, Attrs = FieldDef.Static | 6 };
RejectEmptyRun("static part is not a consumable instance write", LocalOwner(), true, staticPart);

void Fold(string label, HExpr owner, bool whole)
{
    var block = new HBlock { Statements = [Assign(owner, x, 17)] };
    if (whole) block.Statements.Add(Assign(owner, y, 23));
    var method = new HMethod { Method = current, Blocks = [block] };
    AccessorFolding.Run(method, program);
    Check(method.Locals.Count == 1, label + ": expected one copy temporary");
    Check(block.Statements.Count == (whole ? 4 : 3), label + ": incorrect rebuilt statement count");
    var copy = (HAssign)block.Statements[0];
    Check(whole ? copy.Value is HTypeExpr { Op: HTypeOp.Default }
                : copy.Value is HCall call && ReferenceEquals(call.Method, getter),
          label + ": wrong initial copy");
    Check(block.Statements[^1] is HEval { Expression: HCall set } && ReferenceEquals(set.Method, setter),
          label + ": missing property writeback");
    Check(block.Statements.OfType<HAssign>().Count(a => a.Target is HField f &&
        (ReferenceEquals(f.Field, x) || ReferenceEquals(f.Field, y))) == (whole ? 2 : 1),
          label + ": missing original field values");
    cases++;
}
Fold("partial local", LocalOwner(), false);
Fold("complete local", LocalOwner(), true);
Fold("partial argument", new HArg(0) { Type = holder.Sig }, false);
Fold("nested argument place", new HField { Field = held, Type = holder.Sig,
    Object = new HArg(0) { Type = root.Sig } }, true);
Console.WriteLine($"PROPERTY_PARTS_PROGRESS_PASS cases={cases}; rejected runs preserve original stores; valid partial/full runs preserve getter/copy/setter.");
