using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Real saved access-held shapes: 06000CBD and 06001C04 have same-scope
// List.Add diamonds with a pure slow-arm bridge. 060013B0 reads public Count
// before _items/_version and uses that original count after the join.
internal static class Program
{
    private static readonly MethodInfo Match = typeof(HirBuilder).Assembly
        .GetType("Rewind.Analysis.Recover.ListAppendFolding", true)!
        .GetMethod("TryFold", BindingFlags.Static | BindingFlags.NonPublic)!;
    private static int positive, negative, checks;
    private static bool Fold(Fixture f) => (bool)Match.Invoke(null, [f.Body, f.Sigs, f.Head, null])!;
    private static void Check(bool pass, string label)
    { checks++; if (!pass) throw new InvalidOperationException("List.Add region: " + label); }

    private static void Main()
    {
        void Accept(Fixture f, string label)
        {
            HStmt prefix = f.Head.Statements[0]; int scope = f.Head.Scope;
            var regions = f.Body.TryRegions.Values.Select(r => (Region: r, r.Entry, r.HandlerEntry, r.Outer, r.Finally)).ToArray();
            Check(Fold(f), label);
            Check(f.Head.Scope == scope && ReferenceEquals(f.Head.Statements[0], prefix), label + " original prefix/scope");
            HCall[] calls = f.Head.Statements.OfType<HEval>().Select(e => e.Expression).OfType<HCall>()
                .Where(c => ReferenceEquals(c.Method, f.Add)).ToArray();
            Check(calls is [var call] && call.This is HLocal receiver && receiver.Variable == f.List &&
                call.Arguments is [HArg { Index: 0 }] && ReferenceEquals(call.DeclaringType, f.ListType),
                label + " exactly one public Add with original receiver/item");
            Check(!f.Body.Blocks.Contains(f.Fast) && !f.Body.Blocks.Contains(f.Slow), label + " complete arms removed");
            Check(regions.All(r => ReferenceEquals(r.Region.Entry, r.Entry) &&
                ReferenceEquals(r.Region.HandlerEntry, r.HandlerEntry) && r.Region.Outer == r.Outer &&
                r.Region.Finally == r.Finally && f.Body.Blocks.Contains(r.Entry) && f.Body.Blocks.Contains(r.HandlerEntry)),
                label + " EH identity and nesting preserved");
            Check(f.CountBefore ? f.Head.Statements.Contains(f.CountRead) && f.Body.Locals.Contains(f.Count) :
                !f.Body.Locals.Contains(f.Count), label + " public Count snapshot preserved when observed");
            Check(f.Head.Statements[^1] is HJump jump && jump.Target == f.Exit, label + " common continuation retained");
            string after = HirPrinter.Canonical(f.Body);
            Check(!Fold(f) && after == HirPrinter.Canonical(f.Body), label + " idempotence"); positive++;
        }
        void Reject(string label, Action<Fixture> mutate, bool before = false)
        {
            var f = new Fixture(true, 1, before); mutate(f);
            string prior = HirPrinter.Canonical(f.Body);
            HBlock[] blocks = f.Body.Blocks.ToArray();
            HStmt[] statements = f.Body.Blocks.SelectMany(b => b.Statements).ToArray();
            Check(!Fold(f), label);
            Check(prior == HirPrinter.Canonical(f.Body) && f.Body.Blocks.SequenceEqual(blocks) &&
                f.Body.Blocks.SelectMany(b => b.Statements).SequenceEqual(statements), label + " no mutation on refusal");
            negative++;
        }

        Accept(new Fixture(false, 0), "ordinary diamond regression");
        Accept(new Fixture(true, 1), "06000CBD protected diamond with slow bridge");
        Accept(new Fixture(true, 2), "06001C04 equivalent split continuation");
        Accept(new Fixture(false, 0, true), "060013B0 public Count before items/version");
        Accept(new Fixture(true, 1, true), "public Count snapshot in protected scope");
        foreach (HCompareOp op in new[] { HCompareOp.LeUn, HCompareOp.GtUn, HCompareOp.GeUn, HCompareOp.LtUn })
        {
            var f = new Fixture(true, 1); f.Capacity(op);
            f.List.Index = 37; f.List.Name = "other_receiver";
            f.Array.Index = 911; f.Array.Name = "other_array";
            f.Count.Index = 49; f.Count.Name = "other_count";
            foreach (HBlock block in f.Body.Blocks) block.Id = 1000 - 7 * block.Id;
            f.Body.Blocks.Remove(f.Fast); f.Body.Blocks.Insert(1, f.Fast);
            Accept(f, "unsigned capacity/block/local variant " + op);
        }
        var nested = new Fixture(true, 1); nested.Nested(); Accept(nested, "nested protected scope");
        var final = new Fixture(true, 1); final.Body.TryRegions[0].Finally = true;
        final.Handler.Statements = [new HEndFinally()]; Accept(final, "finally retained");
        var shared = new Fixture(true, 1);
        shared.Body.Blocks.Add(new HBlock { Id = 66, Scope = 0, Statements = [new HJump(shared.Bridges[0])] });
        Accept(shared, "shared bridge remains for its other predecessor");

        Reject("signed comparison", f => ((HCompare)f.Branch.Condition).Op = HCompareOp.Le);
        Reject("wrong unsigned strictness", f => ((HCompare)f.Branch.Condition).Op = HCompareOp.LtUn);
        Reject("wrong branch polarity", f => (f.Branch.WhenTrue, f.Branch.WhenFalse) = (f.Branch.WhenFalse, f.Branch.WhenTrue));
        Reject("fast scope differs", f => f.Fast.Scope = -1);
        Reject("slow scope differs", f => f.Slow.Scope = 1);
        Reject("fast is protected entry", f => f.Body.TryRegions[0].Entry = f.Fast);
        Reject("slow is handler entry", f => f.Body.TryRegions[0].HandlerEntry = f.Slow);
        Reject("missing region", f => f.Body.TryRegions.Clear());
        Reject("cyclic outer region", f => f.Body.TryRegions[0].Outer = 0);
        Reject("missing handler", f => f.Body.Blocks.Remove(f.Handler));
        Reject("bridge is protected entry", f => f.Body.TryRegions[0].Entry = f.Bridges[0]);
        Reject("bridge changes scope", f => f.Bridges[0].Scope = -1);
        Reject("bridge contains call", f => f.Bridges[0].Statements.Insert(0,
            new HEval(new HCall { Method = f.Observe, Type = f.Void })));
        Reject("bridge cycle", f => ((HJump)f.Bridges[0].Statements[0]).Target = f.Bridges[0]);
        Reject("different nonempty continuation", f =>
        {
            var other = new HBlock { Id = 77, Statements =
                [new HEval(new HCall { Method = f.Observe, Type = f.Void }), new HReturn(null)] };
            f.Body.Blocks.Add(other); f.Slow.Statements[^1] = new HJump(other);
        });
        Reject("another entry to fast arm", f =>
            f.Body.Blocks.Add(new HBlock { Id = 88, Scope = 0, Statements = [new HJump(f.Fast)] }));
        Reject("array local observed by handler", f => f.Handler.Statements.Insert(0, new HEval(Fixture.L(f.Array))));
        Reject("private count local observed by handler", f => f.Handler.Statements.Insert(0, new HEval(Fixture.L(f.Count))));
        Reject("retained count has another receiver", f => ((HCall)f.CountRead.Value).This = new HArg(1) { Type = f.ListType }, true);
        Reject("retained getter not public", f => f.CountMethod.Flags = 1, true);
        Reject("retained getter has hidden generic arguments", f => ((HCall)f.CountRead.Value).MethodArguments = [f.Int], true);
        Reject("retained getter returns wrong type", f => f.CountMethod.ReturnType = f.Void, true);
        Reject("retained count taken by address", f => f.Count.AddressTaken = true, true);
        Reject("catch-visible computation cannot move before faulting read", f =>
        {
            var local = f.Body.NewLocal(f.Int, "visible_in_catch");
            f.Head.Statements.Insert(f.Head.Statements.Count - 1, new HAssign(Fixture.L(local),
                new HBinary(HBinaryOp.Add, new HArg(0) { Type = f.Int }, new HConst(1, f.Int)) { Type = f.Int }));
            f.Handler.Statements.Insert(0, new HEval(Fixture.L(local)));
        });
        Reject("post-store address copy is retained", f => f.Fast.Statements.Insert(2,
            new HAssign(Fixture.L(f.Body.NewLocal(f.Sigs.ByRef(f.Int))),
                new HAddressOf(((HAssign)f.Fast.Statements[1]).Target) { Type = f.Sigs.ByRef(f.Int) })));
        Reject("different source on slow edge", f =>
            ((HCall)((HEval)f.Slow.Statements[0]).Expression).Arguments[0] = new HConst(42, f.Int));
        Reject("wrong version increment", f =>
            ((HBinary)((HAssign)f.Head.Statements[^3]).Value).Right = new HConst(2, f.Int));
        Reject("head not owned by method", f => f.Body.Blocks.Remove(f.Head));
        Console.WriteLine($"LIST_APPEND_REGION_PASS positive={positive} negative={negative} checks={checks}");
    }

    private sealed class Fixture
    {
        internal readonly SigFactory Sigs = new();
        internal readonly HMethod Body;
        internal readonly HBlock Entry = new() { Id = 0 }, Head = new() { Id = 1 }, Fast = new() { Id = 2 },
            Slow = new() { Id = 3 }, Exit = new() { Id = 4 }, Handler = new() { Id = 5 };
        internal readonly List<HBlock> Bridges = [];
        internal readonly HVar List, Array, Count;
        internal readonly GenericInstSig ListType;
        internal readonly TypeSig Int, Void, Bool;
        internal readonly MethodDef Add, Resize, CountMethod, Observe;
        internal readonly HAssign CountRead;
        internal readonly HBranch Branch;
        internal readonly bool CountBefore;
        internal Fixture(bool protectedScope, int bridgeCount, bool countBefore = false)
        {
            CountBefore = countBefore;
            Int = Sigs.Primitive(Il2CppTypeEnum.I4); Void = Sigs.Primitive(Il2CppTypeEnum.Void);
            Bool = Sigs.Primitive(Il2CppTypeEnum.Boolean);
            var definition = new TypeDef { Index = 1, Namespace = "System.Collections.Generic", Name = "List`1",
                Assembly = new AssemblyModel { Name = "mscorlib" }, Flags = 1 };
            var parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = definition };
            definition.GenericParameters = [parameter]; definition.Sig = Sigs.TypeDef(definition);
            TypeSig element = Sigs.GenericParam(parameter);
            ListType = Sigs.GenericInst(definition, [Int]);
            var arrayType = Sigs.SzArray(Int);
            var items = new FieldDef { Index = 0, Name = "_items", Type = Sigs.SzArray(element), DeclaringType = definition, Attrs = 1, Offset = 16 };
            var version = new FieldDef { Index = 1, Name = "_version", Type = Int, DeclaringType = definition, Attrs = 1, Offset = 28 };
            var size = new FieldDef { Index = 2, Name = "_size", Type = Int, DeclaringType = definition, Attrs = 1, Offset = 24 };
            definition.Fields = [items, size, version];
            MethodDef Method(string name, TypeSig result, ushort flags, params TypeSig[] args) => new()
            {
                Name = name, DeclaringType = definition, ReturnType = result, Flags = flags,
                Parameters = args.Select((t, i) => new ParamDef { Index = i, Position = i, Type = t }).ToArray()
            };
            Add = Method("Add", Void, 6, element); Resize = Method("AddWithResize", Void, 1, element);
            CountMethod = Method("get_Count", Int, 6); definition.Methods = [Add, Resize, CountMethod];
            var owner = new TypeDef { Index = 2, Name = "OriginalCaller", Assembly = new AssemblyModel { Name = "Game" }, Flags = 1 };
            owner.Sig = Sigs.TypeDef(owner);
            var caller = new MethodDef { Name = "Run", DeclaringType = owner, ReturnType = Void, Flags = 6,
                Parameters = [new ParamDef { Position = 0, Type = Int }, new ParamDef { Position = 1, Type = ListType }] };
            Observe = new MethodDef { Name = "Observe", DeclaringType = owner, ReturnType = Void, Flags = MethodDef.Static | 6 };
            owner.Methods = [caller, Observe]; Body = new HMethod { Method = caller };
            List = Body.NewLocal(ListType, "list"); Array = Body.NewLocal(arrayType, "array"); Count = Body.NewLocal(Int, "old_count");
            HField Field(FieldDef field) => new() { Field = field, Object = L(List), DeclaringType = ListType,
                Type = ReferenceEquals(field, items) ? arrayType : Int };
            HBinary Increment(HExpr value) => new(HBinaryOp.Add, value, new HConst(1, Int)) { Type = Int };
            CountRead = new HAssign(L(Count), new HCall { Method = CountMethod, This = L(List), DeclaringType = ListType, Type = Int })
                { Address = 0x1010 };
            Branch = new HBranch(new HConst(false, Bool), Slow, Fast) { Address = 0x1020 };
            Head.Statements.Add(new HAssign(L(List), new HArg(1) { Type = ListType }) { Address = 0x1000 });
            if (countBefore) Head.Statements.Add(CountRead);
            Head.Statements.Add(new HAssign(L(Array), Field(items)) { Address = 0x1014 });
            Head.Statements.Add(new HAssign(Field(version), Increment(Field(version))) { Address = 0x1018 });
            if (!countBefore) Head.Statements.Add(CountRead);
            Head.Statements.Add(Branch); Capacity(HCompareOp.LeUn);
            HExpr item = new HArg(0) { Type = Int };
            Fast.Statements = [new HAssign(Field(size), Increment(L(Count))) { Address = 0x1030 },
                new HAssign(new HElement { Array = L(Array), Index = L(Count), Type = Int }, item) { Address = 0x1034 },
                new HJump(Exit) { Address = 0x1038 }];
            Slow.Statements = [new HEval(new HCall { Method = Resize, DeclaringType = ListType, This = L(List),
                Arguments = [item], Type = Void }) { Address = 0x1040 }, new HJump(Exit) { Address = 0x1044 }];
            Entry.Statements = [new HJump(Head)];
            Exit.Statements = [new HEval(new HCall { Method = Observe, Type = Void }), new HReturn(null)];
            if (countBefore) Exit.Statements.Insert(0, new HEval(L(Count)));
            Handler.Statements = [new HReturn(null)];
            Body.Blocks = [Entry, Head, Fast, Slow, Exit, Handler];
            for (int n = 0; n < bridgeCount; n++) Bridges.Add(new HBlock { Id = 6 + n });
            for (int n = 0; n < Bridges.Count; n++) Bridges[n].Statements = [new HJump(n + 1 < Bridges.Count ? Bridges[n + 1] : Exit)];
            if (Bridges.Count != 0) Slow.Statements[^1] = new HJump(Bridges[0]) { Address = 0x1044 };
            Body.Blocks.AddRange(Bridges);
            if (protectedScope)
            {
                Head.Scope = Fast.Scope = Slow.Scope = 0; foreach (HBlock bridge in Bridges) bridge.Scope = 0;
                Handler.Scope = 1;
                Body.TryRegions[0] = new HTryRegion { Index = 0, Entry = Head, HandlerEntry = Handler,
                    Exception = Body.NewLocal(Sigs.Primitive(Il2CppTypeEnum.Object), "exception") };
            }
        }
        internal static HLocal L(HVar variable) => new(variable) { Type = variable.Type };
        internal void Capacity(HCompareOp op)
        {
            var length = new HArrayLength(L(Array)) { Type = Int };
            bool countFirst = op is HCompareOp.GeUn or HCompareOp.LtUn;
            Branch.Condition = new HCompare(op, countFirst ? L(Count) : length, countFirst ? length : L(Count)) { Type = Bool };
            bool slowTrue = op is HCompareOp.LeUn or HCompareOp.GeUn;
            Branch.WhenTrue = slowTrue ? Slow : Fast; Branch.WhenFalse = slowTrue ? Fast : Slow;
        }
        internal void Nested()
        {
            var outerEntry = new HBlock { Id = 90, Scope = 0, Statements = [new HJump(Head)] };
            var outerHandler = new HBlock { Id = 91, Scope = 1, Statements = [new HReturn(null)] };
            Body.Blocks.AddRange([outerEntry, outerHandler]); Entry.Statements = [new HJump(outerEntry)];
            HTryRegion inner = Body.TryRegions[0]; inner.Index = 1; inner.Outer = 0;
            Body.TryRegions[1] = inner;
            Body.TryRegions[0] = new HTryRegion { Index = 0, Entry = outerEntry, HandlerEntry = outerHandler,
                Exception = Body.NewLocal(Sigs.Primitive(Il2CppTypeEnum.Object), "outer_exception") };
            Head.Scope = Fast.Scope = Slow.Scope = 2; foreach (HBlock bridge in Bridges) bridge.Scope = 2;
            Handler.Scope = 3;
        }
    }
}
