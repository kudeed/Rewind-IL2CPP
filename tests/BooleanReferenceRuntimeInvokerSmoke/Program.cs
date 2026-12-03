using System.Collections;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    internal static int Checks;
    internal static void Check(bool condition, string message)
    { Checks++; if (!condition) throw new InvalidOperationException(message); }
    private static int Main()
    {
        int positive = 0, negative = 0, runtime = 0;
        foreach (string mode in new[] { "plain", "low-byte", "field", "paired-field", "open-field", "final-virtual", "nested-closed", "initialized" })
        {
            var f = new Fixture(mode); string original = f.Function.Dump();
            var (builder, body) = f.Build();
            Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
                !Expressions(body).OfType<HOpaque>().Any(), mode + ": typed whole HIR; " + string.Join("; ", body.Problems));
            HCall[] invocations = Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Remove)).ToArray();
            Check(invocations.Length == (f.Paired ? 2 : 1) && Plans(builder).Count == invocations.Length,
                mode + ": exact number of accepted invocations");
            Check(invocations.All(call => call.Arguments.Length == 1 && call.Arguments[0] is HArg &&
                ReferenceEquals(call.Type, f.Bool) && call.DeclaringType?.Key == f.CollectionType.Key &&
                call.Virtual == f.Remove.IsVirtual), mode + ": fixed argument, exact declaring identity and final-only virtual contract");
            Check(body.Notes.Count(n => n.StartsWith("proven Boolean reference-argument invoker")) == invocations.Length,
                mode + ": each new invocation is independently identified");
            Check(original == f.Function.Dump(), mode + ": no native MIR instruction, capture or input was changed");
            Check(((IDictionary)Fixture.Member(builder, "_referenceInvokerLoads")!).Count == 0 &&
                !((IEnumerable)Fixture.Member(builder, "_runtimeInvokerStores")!).Cast<object>().Any(node => f.Stores.Contains((Node)node)),
                mode + ": no speculative +16 cache opening or premature table-store suppression");
            CheckReturnWord(f, builder, body, mode);
            Check(Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Before)) == 1 &&
                Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.After)) == 1,
                mode + ": real before/after effects remain exactly once");
            if (!f.Open && !f.Nested) runtime += Runtime.Verify(f, body);
            positive++;
        }
        foreach (var (name, change) in Rejections())
        {
            var f = new Fixture("plain"); change(f);
            string original = f.Function.Dump();
            var (builder, body) = f.Build();
            Check(Plans(builder).Count == 0 && !body.Notes.Any(n => n.StartsWith("proven Boolean reference-argument invoker")),
                name + ": unsupported candidate must remain explicit");
            Check(original == f.Function.Dump(), name + ": rejected prepass leaves MIR unchanged");
            Isolation(builder, name);
            negative++;
        }
        {
            var f = new Fixture("plain"); var (builder, body) = f.Build(new Dictionary<int, TypeSig> { [-40] = f.Bool });
            Check(Plans(builder).Count == 0 && !body.Notes.Any(n => n.StartsWith("proven Boolean reference-argument invoker")),
                "conflicting typed frame object refuses instead of relabeling it"); negative++;
        }
        foreach (var (name, mutate, check) in new (string, Action<Fixture>, string)[]
        {
            ("changed call input array", f => f.FirstCall.In = f.FirstCall.In.ToArray(), "Proof"),
            ("changed native node", f => f.FirstRead.Type = VT.I16, "Proof"),
            ("changed frame address", f => f.FirstCall.In[5].In[1].Imm++, "Proof"),
            ("changed predecessor graph", f => f.Entry.Preds.Add(f.Entry), "Proof"),
            ("changed scope", f => f.Entry.Scope = 0, "Proof"),
            ("changed method identity", f => f.Model.Methods[0] = f.Wrong, "Candidate"),
            ("changed parameter owner", f => f.Collection.GenericParameters[0].OwnerType = f.Other, "Candidate"),
            ("changed original usage slot", f => f.Usages[0x3000] = f.Usages[0x3008], "Candidate"),
            ("changed caller native bytes", f => f.Image.Word(0x1018, 0xD4200000), "CallerCurrent"),
        })
        {
            var f = new Fixture("plain"); var (builder, _) = f.Build();
            Check(Plans(builder).Count == 1, name + ": accepted before mutation");
            object plan = Plans(builder)[f.FirstCall]!; mutate(f);
            bool current = check switch
            {
                "Proof" => (bool)Fixture.Member(plan, "Proof")!.GetType().GetMethod("Unchanged", Fixture.Private)!
                    .Invoke(Fixture.Member(plan, "Proof"), [f.Function])!,
                "Candidate" => ((Func<bool>)Fixture.Member(Fixture.Member(plan, "Candidate")!, "Current")!)(),
                _ => ((Func<bool>)Fixture.Member(plan, check)!)(),
            };
            Check(!current, name + ": exact retained witness becomes invalid"); negative++;
        }
        {
            var f = new Fixture("nested-closed"); var (builder, _) = f.Build();
            object candidate = Fixture.Member(Plans(builder)[f.FirstCall]!, "Candidate")!;
            Func<bool> current = (Func<bool>)Fixture.Member(candidate, "Current")!;
            Check(current(), "closed nested signature is valid before its raw array changes");
            var nested = (GenericInstSig)f.Inst.ClassArguments[0]; string key = nested.Key;
            nested.Arguments[0] = f.Other.Sig;
            Check(nested.Key == key && !current(), "unchanged interned key does not hide a nested class-argument replacement");
            negative++;
        }
        {
            var f = new Fixture("nested-closed"); var nested = (GenericInstSig)f.ItemType;
            string key = nested.Key; nested.Arguments[0] = f.Other.Sig;
            var (builder, body) = f.Build();
            Check(nested.Key == key && Plans(builder).Count == 0 &&
                !body.Notes.Any(n => n.StartsWith("proven Boolean reference-argument invoker")),
                "pre-capture nested array mutation cannot freeze a stale interned key as a valid signature");
            Isolation(builder, "pre-capture stale nested signature"); negative++;
        }
        foreach (bool field in new[] { false, true })
        {
            var f = new Fixture("nested-closed"); TypeSig signature = field ? f.Links.Type : f.ItemType;
            Type epochType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.BooleanInvokerSignatureEpoch")!;
            object epoch = epochType.GetMethod("Capture", Fixture.Static)!.Invoke(null, [f.Model, new[] { signature }])!;
            Check(epoch != null && (bool)epochType.GetMethod("Unchanged", Fixture.Private)!.Invoke(epoch, null)!,
                "raw nested signature epoch captures the original declaration");
            var nested = field ? (GenericInstSig)((GenericInstSig)signature).Arguments[0] : (GenericInstSig)signature;
            string key = signature.Key; nested.Arguments[0] = f.Other.Sig;
            Check(signature.Key == key && !(bool)epochType.GetMethod("Unchanged", Fixture.Private)!.Invoke(epoch, null)!,
                "raw field/closed argument mutation rejects even though every outer key stays cached");
            negative++;
        }
        {
            var f = new Fixture("plain"); var (builder, body) = f.Build();
            var semantics = (IDictionary)Fixture.Member(builder, "_sem")!;
            object junk = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SJunk")!
                .GetField("Instance", Fixture.Static)!.GetValue(null)!;
            semantics[f.Receiver] = junk;
            int statements = body.Blocks.Sum(block => block.Statements.Count);
            bool emitted = (bool)typeof(HirBuilder).GetMethod("TryEmitBooleanReferenceInvoker", Fixture.Private)!
                .Invoke(builder, [f.FirstCall])!;
            Check(!emitted && statements == body.Blocks.Sum(block => block.Statements.Count) && !f.FirstStore.Dead &&
                !((IEnumerable)Fixture.Member(builder, "_runtimeInvokerStores")!).Cast<object>().Contains(f.FirstStore) &&
                !((IDictionary)Fixture.Member(builder, "_referenceInvokerLoads")!).Contains(f.FirstCall.In[0]),
                "late HIR receiver refusal keeps the original table store and an unwhitelisted metadata load");
            int problems = body.Problems.Count;
            typeof(HirBuilder).GetMethod("EmitIndirectCall", Fixture.Private)!.Invoke(builder, [f.FirstCall, false]);
            Check(body.Problems.Count > problems && Expressions(body).OfType<HOpaque>().Any(),
                "late refusal takes the explicit ordinary opaque-call diagnostic fallback");
            negative++;
        }
        foreach (string mode in new[] { "plain", "paired-field" })
        {
            var enabled = new Fixture(mode); enabled.FirstCall.In[5] = enabled.Argument;
            var disabled = new Fixture(mode); disabled.FirstCall.In[5] = disabled.Argument;
            string? previous = Environment.GetEnvironmentVariable("REWIND_NO_BOOLEAN_REFERENCE_INVOKERS");
            try
            {
                Environment.SetEnvironmentVariable("REWIND_NO_BOOLEAN_REFERENCE_INVOKERS", null);
                HMethod a = enabled.Build().Body;
                Environment.SetEnvironmentVariable("REWIND_NO_BOOLEAN_REFERENCE_INVOKERS", "1");
                HMethod b = disabled.Build().Body;
                Check(HirPrinter.Print(a) == HirPrinter.Print(b) && a.Problems.SequenceEqual(b.Problems) && a.Notes.SequenceEqual(b.Notes),
                    mode + ": failed result-cell prefilter matches disabled planner exactly");
            }
            finally { Environment.SetEnvironmentVariable("REWIND_NO_BOOLEAN_REFERENCE_INVOKERS", previous); }
            negative++;
        }
        Console.WriteLine($"BOOLEAN_REFERENCE_INVOKER_PASS positive={positive} negative={negative} whole_runtime={runtime} checks={Checks}");
        return 0;
    }

    private static IEnumerable<(string Name, Action<Fixture> Change)> Rejections()
    {
        yield return ("return must be canonical Bool", f => f.Remove.ReturnType = f.Int);
        yield return ("one reference parameter only", f => f.Remove.Parameters = []);
        yield return ("two parameters rejected", f => f.Remove.Parameters = [.. f.Remove.Parameters, new ParamDef { Position = 1, Type = f.ItemType }]);
        yield return ("byref parameter rejected", f => f.Remove.Parameters[0].Type = f.Model.Sigs.ByRef(f.ItemType));
        yield return ("scalar parameter rejected", f => f.Remove.Parameters[0].Type = f.Int);
        yield return ("foreign generic declaration", f => f.Remove.Parameters[0].Type = f.Model.Sigs.GenericParam(
            new GenericParam { Index = 41, Position = 0, Name = "T", OwnerType = f.Other }));
        yield return ("noncanonical generic parameter", f => f.Remove.Parameters[0].Type = f.Model.Sigs.GenericParam(
            new GenericParam { Index = 42, Position = 0, Name = "T", OwnerType = f.Collection }));
        yield return ("foreign MethodInst identity", f => f.Inst.Method = f.Wrong);
        yield return ("static method rejected", f => f.Remove.Flags |= MethodDef.Static);
        yield return ("nonfinal virtual target rejected", f => f.Remove.Flags |= MethodDef.Virtual);
        yield return ("abstract target rejected", f => f.Remove.Flags |= MethodDef.Abstract);
        yield return ("constructor rejected", f => f.Remove.Name = ".ctor");
        yield return ("value receiver rejected", f => f.Collection.IsValueType = true);
        yield return ("same metadata is not same SSA pointer", f => f.FirstCall.In[2] = f.Slot(0x3000));
        yield return ("different metadata record", f => f.FirstCall.In[2] = f.Slot(0x3008));
        yield return ("wrong invoker field offset", f => f.FirstCall.In[0].In[0].In[1].Imm = 24);
        yield return ("wrong native BLR register", f => f.Image.Word(f.FirstCall.Addr, 0xD63F0120));
        yield return ("wrong native code load", f => f.Image.Word(f.FirstCall.In[1].Addr, 0xF9400420));
        yield return ("wrong native invoker load", f => f.Image.Word(f.FirstCall.In[0].Addr, 0xF9400C28));
        yield return ("positive return address", f => f.FirstCall.In[5].In[1].Imm = 16);
        yield return ("argument table unaligned", f => f.FirstCall.In[4].In[1].Imm = -47);
        yield return ("return aliases argument table", f => f.FirstCall.In[5].In[1].Imm = -44);
        yield return ("partial argument store", f => f.FirstStore.In[1] = f.Constant(0, VT.I32));
        yield return ("missing argument store", f => f.FirstStore.Dead = true);
        yield return ("deferred argument producer", f => f.FirstStore.In[1] = f.Insert(f.FirstStore, Op.Load, VT.I64, 0x1054, f.Argument));
        yield return ("private pointer escapes as stored data", f => f.Insert(f.FirstCall, Op.Store, VT.None, 0x1058,
            f.FirstCall.In[4], f.FirstCall.In[5]));
        yield return ("true wide read is not a snapshot", f => f.Insert(f.FirstRead, Op.Load, VT.I64, 0x1064,
            f.Insert(f.FirstRead, Op.Add, VT.I64, 0x1064, f.Sp, f.Constant(-40))));
        yield return ("wrong byte read offset", f => f.FirstRead.In[0].In[1].Imm = -35);
        yield return ("second real byte read", f => f.Insert(f.FirstRead, Op.Load, VT.I8, 0x1064, f.FirstRead.In[0]));
        yield return ("synthetic stack provenance missing", f =>
            ((IDictionary)Fixture.Member(f.FirstCall.Aux!, "SpeculativeStackInputs")!).Remove(f.Snapshots[1]));
        yield return ("synthetic snapshot escapes to store", f => f.Insert(f.FirstRead, Op.Store, VT.None, 0x1064,
            f.FirstCall.In[4], f.Snapshots[1]));
        yield return ("FP capture contains a real load", f => f.FirstCall.In[10] = f.Insert(f.FirstCall, Op.Load, VT.I32, 0x105C,
            f.Insert(f.FirstCall, Op.Add, VT.I64, 0x105C, f.Sp, f.Constant(-64))));
        yield return ("real return-register use is retained", f =>
        {
            Node projection = f.Function.NewNode(Op.Proj, VT.I64, f.Entry, f.FirstCall);
            projection.Imm = CallResult.IntReturn; projection.Addr = f.FirstCall.Addr;
            f.Entry.Nodes.Insert(f.Entry.Nodes.IndexOf(f.FirstCall) + 1, projection);
            f.Insert(f.FirstRead, Op.Store, VT.None, 0x1064, f.FirstCall.In[4], projection);
        });
    }

    private static void CheckReturnWord(Fixture f, HirBuilder builder, HMethod body, string mode)
    {
        var raw = (Dictionary<int, int>)Fixture.Member(builder, "_rawCells")!;
        var frames = (Dictionary<(int Offset, string TypeKey), HVar>)Fixture.Member(builder, "_frameVars")!;
        HVar[] words = frames.Where(p => p.Key.Offset == -40).Select(p => p.Value).ToArray();
        string Types(IEnumerable<KeyValuePair<int, TypeSig>> values) => string.Join(",", values.OrderBy(p => p.Key)
            .Select(p => p.Key + ":" + p.Value.DisplayName + "[" + p.Value.Key + "]"));
        string state = "refinedFlag=" + builder.FrameTypesRefined + " body=[" + Types(body.FrameTypes) +
            "] requested=[" + Types(builder.RefinedFrameTypes) + "] wordTypes=[" +
            string.Join(",", words.Select(w => w.Type?.DisplayName ?? "(none)")) + "] rawWidth=" + raw.GetValueOrDefault(-40);
        Console.WriteLine("BOOLEAN_FRAME_STATE " + mode + " " + state);
        bool OverlapsReturn(KeyValuePair<int, TypeSig> pair)
        {
            var size = f.Analysis.Layouts.SizeOf(pair.Value);
            return !size.Known || pair.Key < -32 && -40 < (long)pair.Key + Math.Max(1, size.Size);
        }
        Check(raw.GetValueOrDefault(-40) == 8 && words.Length == 1 && ReferenceEquals(words[0].Type, f.Long) &&
            Fixture.Entries(Plans(builder)).All(p => ReferenceEquals(Fixture.Member(p.Value!, "Word"), words[0])),
            mode + ": every byte result retains the same canonical original I64 word; " + state);
        Check(!body.FrameTypes.Any(OverlapsReturn) && !builder.RefinedFrameTypes.Any(OverlapsReturn),
            mode + ": return bytes never acquire a typed or refined frame hint; " + state);
        Check(builder.RefinedFrameTypes.All(p => p.Key == -48 && ReferenceEquals(p.Value, f.ItemType)),
            mode + ": any separate refinement comes only from the preserved original reference argument-table Store; " + state);
    }

    private static IDictionary Plans(HirBuilder builder) => (IDictionary)Fixture.Member(builder, "_booleanReferenceInvokers")!;
    private static void Isolation(HirBuilder builder, string name)
    {
        string[] fields = ["_sem", "_frameVars", "_referenceInvokerLoads", "_booleanReferenceInvokers"];
        var snapshots = fields.Select(field => (Field: field, Dictionary: (IDictionary)Fixture.Member(builder, field)!))
            .Select(p => (p.Field, p.Dictionary, Entries: Fixture.Entries(p.Dictionary))).ToArray();
        HMethod body = (HMethod)Fixture.Member(builder, "_h")!; int locals = body.Locals.Count;
        string before = HirPrinter.Print(body);
        typeof(HirBuilder).GetMethod("PlanBooleanReferenceInvokers", Fixture.Private)!.Invoke(builder, null);
        Check(before == HirPrinter.Print(body) && body.Locals.Count == locals && snapshots.All(snapshot =>
            snapshot.Dictionary.Count == snapshot.Entries.Length && snapshot.Entries.All(entry =>
                snapshot.Dictionary.Contains(entry.Key) && ReferenceEquals(snapshot.Dictionary[entry.Key], entry.Value))),
            name + ": rejected planner never evaluates nodes or mutates semantic/frame/whitelist dictionaries");
    }

    internal static IEnumerable<HExpr> Expressions(HMethod body) => body.Blocks.SelectMany(b => b.Statements).SelectMany(statement => statement switch
    {
        HAssign assignment => Walk(assignment.Target).Concat(Walk(assignment.Value)), HEval evaluation => Walk(evaluation.Expression),
        HReturn { Value: { } value } => Walk(value), HBranch branch => Walk(branch.Condition),
        HThrow { Exception: { } value } => Walk(value), HSwitch selection => Walk(selection.Value), _ => [],
    });
    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HOpaque opaque => opaque.Operands, HBinary binary => [binary.Left, binary.Right], HCompare compare => [compare.Left, compare.Right],
            HConv conversion => [conversion.Operand], HUnary unary => [unary.Operand], HField { Object: { } owner } => [owner],
            HCall call => call.This is { } receiver ? new[] { receiver }.Concat(call.Arguments) : call.Arguments,
            HAddressOf address => [address.Target], HDeref dereference => [dereference.Pointer],
            HSelect select => [select.Condition, select.WhenTrue, select.WhenFalse], _ => [],
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}
