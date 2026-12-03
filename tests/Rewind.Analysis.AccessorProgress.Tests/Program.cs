using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private static int assertions;
    private static readonly Dictionary<string, Action> Groups = new()
    {
        ["property-empty-run"] = EmptyRun,
        ["property-valid-runs"] = ValidRuns,
    };
    private static int Main(string[] args)
    {
        string? report = null, journal = null; var selected = new HashSet<string>();
        for (int i = 0; i < args.Length; i++)
            if (args[i] == "--group" && i + 1 < args.Length) selected.UnionWith(args[++i].Split(',', StringSplitOptions.RemoveEmptyEntries));
            else if (args[i] == "--journal" && i + 1 < args.Length) journal = args[++i];
            else if (args[i] == "--report" && i + 1 < args.Length) report = args[++i];
            else throw new ArgumentException("Usage: accessor progress --group name[,name] [--journal path] [--report path]");
        if (selected.Count == 0 || selected.Any(g => !Groups.ContainsKey(g))) throw new ArgumentException("Choose known new accessor progress groups.");
        var results = new List<object>(); int failures = 0;
        foreach (var (name, run) in Groups)
        {
            if (!selected.Contains(name)) continue;
            int before = assertions; string? error = null;
            try { run(); } catch (Exception e) { error = e.ToString(); failures++; }
            var result = new { group = name, passed = error == null, assertions = assertions - before, error };
            results.Add(result);
            if (journal != null) File.AppendAllText(journal, JsonSerializer.Serialize(result) + Environment.NewLine);
        }
        string json = JsonSerializer.Serialize(new
        {
            suite = "accessor-progress-r29-delta", assertions, failures, groups = results,
            analysis_binary_sha256 = Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(typeof(AccessorFolding).Assembly.Location)))
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failures == 0 ? 0 : 1;
    }
    private static void Check(bool condition, string text)
    {
        assertions++; if (!condition) throw new InvalidOperationException(text);
    }

    private sealed class Fixture
    {
        public readonly SigFactory Sigs = new();
        public readonly ProgramAnalysis Analysis = (ProgramAnalysis)RuntimeHelpers.GetUninitializedObject(typeof(ProgramAnalysis));
        public readonly HMethod Method;
        public readonly HBlock Block = new();
        public readonly TypeDef Pair, Holder, Container;
        public readonly FieldDef X, Y, Storage, Member;
        public readonly MethodDef Getter, Setter;
        public PrimitiveSig Int => Sigs.Primitive(Il2CppTypeEnum.I4);
        public PrimitiveSig Void => Sigs.Primitive(Il2CppTypeEnum.Void);

        public Fixture()
        {
            var assembly = new AssemblyModel { Name = "AccessorProgress" }; int next = 1;
            TypeDef Type(string name)
            {
                var type = new TypeDef { Index = next++, Name = name, Assembly = assembly, IsValueType = true };
                type.Sig = Sigs.TypeDef(type); return type;
            }
            Pair = Type("Pair"); Holder = Type("Holder"); Container = Type("Container");
            X = new FieldDef { Name = "X", Type = Int, DeclaringType = Pair, Attrs = 6 };
            Y = new FieldDef { Name = "Y", Type = Int, DeclaringType = Pair, Attrs = 6 };
            Pair.Fields = [X, Y];
            Storage = new FieldDef { Name = "<Value>k__BackingField", Type = Pair.Sig, DeclaringType = Holder, Attrs = 1 };
            Holder.Fields = [Storage];
            Member = new FieldDef { Name = "Holder", Type = Holder.Sig, DeclaringType = Container, Attrs = 6 };
            Container.Fields = [Member];
            Getter = new MethodDef { Name = "get_Value", DeclaringType = Holder, ReturnType = Pair.Sig };
            Setter = new MethodDef { Name = "set_Value", DeclaringType = Holder, ReturnType = Void,
                Parameters = [new ParamDef { Name = "value", Type = Pair.Sig }] };
            Holder.Properties = [new PropertyDef { Name = "Value", DeclaringType = Holder, Getter = Getter, Setter = Setter }];
            // AutoAccessor supplies the two exact methods without Code/ELF/MethodPipeline or Recover.
            var caller = Type("Caller");
            Method = new HMethod { Method = new MethodDef { Name = "Update", DeclaringType = caller, ReturnType = Void, Flags = MethodDef.Static } };
            Method.Blocks.Add(Block);
        }
        public HField Inner(HExpr owner) => new() { Object = owner, Field = Storage, DeclaringType = Holder.Sig, Type = Pair.Sig };
        public HField Part(HExpr owner, FieldDef part) => new() { Object = Inner(owner), Field = part, DeclaringType = Pair.Sig, Type = Int };
        public HLocal OwnerLocal()
        {
            HVar local = Method.NewLocal(Holder.Sig, "holder"); return new HLocal(local) { Type = Holder.Sig };
        }
        public HExpr UnsupportedOwner(string kind)
        {
            HExpr root = kind switch
            {
                "deref" => new HDeref(new HArg(0) { Type = Sigs.Pointer(Container.Sig) }) { Type = Container.Sig },
                "element" => new HElement { Array = new HArg(0) { Type = Sigs.SzArray(Container.Sig) }, Index = new HConst(0, Int), Type = Container.Sig },
                "call" => new HCall { Method = new MethodDef { Name = "NextContainer", DeclaringType = Method.Method.DeclaringType,
                    ReturnType = Container.Sig, Flags = MethodDef.Static }, Type = Container.Sig },
                _ => throw new ArgumentException(kind)
            };
            return new HField { Object = root, Field = Member, DeclaringType = Container.Sig, Type = Holder.Sig };
        }
        public void Run() => AccessorFolding.Run(Method, Analysis);
    }

    private static void EmptyRun()
    {
        // Each owner passes the outer HField shape check, but its root is deliberately outside Same's
        // supported comparison shapes. Before the fix no first assignment is consumed; each revisit
        // creates another local/getter/setter before the unchanged original store.
        foreach (string kind in new[] { "deref", "element", "call", "static-part" })
        {
            var f = new Fixture();
            HExpr owner = kind == "static-part" ? f.OwnerLocal() : f.UnsupportedOwner(kind);
            if (kind == "static-part") f.X.Attrs |= FieldDef.Static;
            HVar before = f.Method.NewLocal(f.Int, "before");
            var first = new HAssign(new HLocal(before) { Type = f.Int }, new HConst(91, f.Int)) { Address = 0x1000 };
            var original = new HAssign(f.Part(owner, f.X), new HConst(7, f.Int)) { Address = 0x1004 };
            var last = new HReturn(null) { Address = 0x1008 };
            f.Block.Statements.AddRange([first, original, last]);
            int locals = f.Method.Locals.Count;
            f.Run();
            Check(f.Block.Statements.Count == 3, kind + ": zero consumed statements cannot grow the block");
            Check(f.Method.Locals.Count == locals, kind + ": rejected rewrite allocates no copy local");
            Check(ReferenceEquals(f.Block.Statements[0], first) && ReferenceEquals(f.Block.Statements[1], original) &&
                ReferenceEquals(f.Block.Statements[2], last), kind + ": the original write and surrounding order are retained");
            Check(original.Target is HField { Object: HField { Object: var actual } } && ReferenceEquals(actual, owner),
                kind + ": rejection does not invent a different owner or repeat an effectful receiver");
            Check(original.Address == 0x1004 && original.Value is HConst { Value: 7 }, kind + ": original native site/value survive");
            f.Run();
            Check(f.Method.Locals.Count == locals && f.Block.Statements.Count == 3, kind + ": repeated folding remains bounded");
        }
    }

    private sealed class Record
    {
        public readonly Dictionary<FieldDef, object> Fields = [];
        public Record Copy()
        {
            var copy = new Record();
            foreach (var (field, value) in Fields) copy.Fields[field] = value is Record record ? record.Copy() : value;
            return copy;
        }
    }
    private sealed class Machine(Fixture fixture, HVar owner)
    {
        public readonly Dictionary<HVar, object> Locals = [];
        public int Gets, Sets;
        private static object Copy(object value) => value is Record record ? record.Copy() : value;
        public void Start(int x, int y)
        {
            var pair = new Record(); pair.Fields[fixture.X] = x; pair.Fields[fixture.Y] = y;
            var holder = new Record(); holder.Fields[fixture.Storage] = pair; Locals[owner] = holder;
        }
        private Record Place(HExpr value) => value switch
        {
            HLocal local => (Record)Locals[local.Variable],
            HField field => (Record)Place(field.Object!).Fields[field.Field],
            _ => throw new InvalidOperationException("Unexpected property receiver")
        };
        private object Value(HExpr value)
        {
            switch (value)
            {
                case HConst c: return c.Value!;
                case HLocal local: return Copy(Locals[local.Variable]);
                case HField field: return Copy(Place(field.Object!).Fields[field.Field]);
                case HTypeExpr { Op: HTypeOp.Default, Target: var type }:
                {
                    var record = new Record();
                    foreach (FieldDef field in type.Definition!.Fields.Where(f => !f.IsStatic)) record.Fields[field] = 0;
                    return record;
                }
                case HCall c when ReferenceEquals(c.Method, fixture.Getter):
                    Gets++; return Copy(Place(c.This!).Fields[fixture.Storage]);
                default: throw new InvalidOperationException("Unexpected property-copy expression");
            }
        }
        public void Run()
        {
            foreach (HStmt statement in fixture.Block.Statements)
            {
                switch (statement)
                {
                    case HAssign { Target: HLocal local, Value: var value }: Locals[local.Variable] = Value(value); break;
                    case HAssign { Target: HField field, Value: var value }: Place(field.Object!).Fields[field.Field] = Value(value); break;
                    case HEval { Expression: HCall c } when ReferenceEquals(c.Method, fixture.Setter):
                        Sets++; Place(c.This!).Fields[fixture.Storage] = Value(c.Arguments[0]); break;
                    case HReturn: break;
                    default: throw new InvalidOperationException("Unexpected property-copy statement");
                }
            }
        }
        public (int X, int Y) Result()
        {
            var pair = (Record)((Record)Locals[owner]).Fields[fixture.Storage];
            return ((int)pair.Fields[fixture.X], (int)pair.Fields[fixture.Y]);
        }
    }

    private static void ValidRuns()
    {
        foreach (bool whole in new[] { false, true })
        {
            var f = new Fixture(); HLocal owner = f.OwnerLocal();
            f.Block.Statements.Add(new HAssign(f.Part(owner, f.X), new HConst(7, f.Int)) { Address = 0x2000 });
            if (whole) f.Block.Statements.Add(new HAssign(f.Part(owner, f.Y), new HConst(9, f.Int)) { Address = 0x2004 });
            f.Block.Statements.Add(new HReturn(null));
            int count = f.Method.Locals.Count; f.Run();
            Check(f.Method.Locals.Count == count + 1, "a valid nonempty run creates exactly one value copy");
            Check(f.Block.Statements.Count == (whole ? 5 : 4), "a valid run is replaced once by copy/parts/setter");
            var machine = new Machine(f, owner.Variable); machine.Start(10, 20); machine.Run();
            Check(machine.Result() == (7, whole ? 9 : 20), "the property value agrees with the original field assignments");
            Check(machine.Gets == (whole ? 0 : 1) && machine.Sets == 1,
                "partial updates retain untouched fields; complete updates need no getter");
            int statements = f.Block.Statements.Count, locals = f.Method.Locals.Count; f.Run();
            Check(f.Block.Statements.Count == statements && f.Method.Locals.Count == locals,
                "completed property folding does not manufacture another run on the next pass");
        }
    }
}
