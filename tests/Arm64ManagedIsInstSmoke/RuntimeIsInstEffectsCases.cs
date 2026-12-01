using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class RuntimeIsInstEffectsCases
{
    internal static void Run()
    {
        var sigs = new SigFactory();
        TypeSig obj = sigs.Primitive(Il2CppTypeEnum.Object);
        TypeSig boolean = sigs.Primitive(Il2CppTypeEnum.Boolean);
        TypeSig nothing = sigs.Primitive(Il2CppTypeEnum.Void);
        var owner = new TypeDef { Namespace = "Fixture", Name = "Host" };
        owner.Sig = sigs.TypeDef(owner);
        var target = new TypeDef { Namespace = "Fixture", Name = "IQuery", Flags = TypeDef.Interface | TypeDef.Abstract };
        target.Sig = sigs.TypeDef(target);
        MethodDef Method(string name) => new()
        {
            DeclaringType = owner, Name = name, Flags = MethodDef.Static, ReturnType = nothing,
            Parameters = [new ParamDef { Name = "input", Type = obj }],
        };
        HTypeExpr Test(bool effects = true) => new(effects ? HTypeOp.RuntimeIsInst : HTypeOp.IsInst,
            target.Sig, new HArg(0) { Type = obj }) { Type = target.Sig };
        HExpr Condition(HExpr test) => new HCompare(HCompareOp.Ne, test, new HConst(null, obj)) { Type = boolean };

        HTypeExpr runtime = Test(), pure = Test(false);
        Check(!HirBuilder.IsPure(runtime) && HirBuilder.IsPure(pure), "only the full runtime operation is effectful");
        Check(!HirCleanup.Same(runtime, runtime) && HirCleanup.Same(pure, pure), "shared node identity cannot delete a runtime query");
        HExpr condition = Condition(runtime);
        Check(!HirCleanup.Same(condition, condition), "nested shared condition retains its runtime effects");
        HTypeExpr copy = (HTypeExpr)HirCopy.Of(runtime);
        Check(copy.Op == HTypeOp.RuntimeIsInst && !ReferenceEquals(copy, runtime) &&
              !ReferenceEquals(copy.Operand, runtime.Operand), "deep clone retains the operation and one independent operand");
        var replacement = new HLocal(new HVar { Type = obj }) { Type = obj };
        HTypeExpr replaced = (HTypeExpr)HirCopy.Of(runtime, e => ReferenceEquals(e, runtime.Operand) ? replacement : null);
        Check(replaced.Op == HTypeOp.RuntimeIsInst && ReferenceEquals(replaced.Operand, replacement), "operand replacement retains runtime semantics");

        var before = new HCall { Method = Method("Before"), Type = nothing };
        var after = new HCall { Method = Method("After"), Type = nothing };
        var block = new HBlock { Id = 0 };
        var method = new HMethod { Method = Method("Unused"), Blocks = [block] };
        block.Statements.Add(new HEval(before) { Address = 0x100 });
        ManagedClassIsInstProof.Capture(method, block, Test(), 0x104);
        block.Statements.Add(new HEval(after) { Address = 0x108 });
        block.Statements.Add(new HReturn(null) { Address = 0x10C });
        HirCleanup.Run(method);
        Check(block.Statements is [HEval { Expression: HCall }, HEval { Address: 0x104,
            Expression: HTypeExpr { Op: HTypeOp.RuntimeIsInst } }, HEval { Expression: HCall }, HReturn],
            "unused result retains exactly one evaluation between the original surrounding effects");
        Check(ReferenceEquals(((HEval)block.Statements[0]).Expression, before) &&
              ReferenceEquals(((HEval)block.Statements[2]).Expression, after), "surrounding effects remain in order");

        var first = new HBlock { Id = 0 };
        var repeat = new HBlock { Id = 1 };
        var yes = new HBlock { Id = 2, Statements = [new HReturn(null)] };
        var no = new HBlock { Id = 3, Statements = [new HReturn(null)] };
        first.Statements.Add(new HBranch(condition, yes, repeat));
        repeat.Statements.Add(new HBranch(condition, yes, no));
        var branches = new HMethod { Method = Method("Repeated"), Blocks = [first, repeat, yes, no] };
        HirCleanup.Run(branches);
        Check(first.Statements[^1] is HBranch a && ReferenceEquals(a.WhenFalse, repeat) &&
              branches.Blocks.Contains(repeat) && repeat.Statements[^1] is HBranch,
            "a second effectful condition is not removed as a redundant test");

        var sameExit = new HBlock { Id = 0 };
        var exit = new HBlock { Id = 1, Statements = [new HReturn(null)] };
        sameExit.Statements.Add(new HBranch(Condition(Test()), exit, exit));
        var diamond = new HMethod { Method = Method("SameSuccessor"), Blocks = [sameExit, exit] };
        HirCleanup.Run(diamond);
        Check(sameExit.Statements[^1] is HBranch, "equal successors do not erase condition effects");

        var source = new HVar { Type = obj, AddressTaken = true };
        var destination = new HVar { Type = obj };
        var move = new HAssign(new HLocal(destination) { Type = obj }, new HLocal(source) { Type = obj });
        var ordered = new HBlock { Id = 0, Statements =
        [
            move, new HEval(Test()), new HReturn(new HLocal(destination) { Type = obj }),
        ] };
        var moves = new HMethod { Method = Method("AddressExposed"), Blocks = [ordered] };
        moves.Locals.Add(source); moves.Locals.Add(destination);
        LateMoves.Run(moves);
        Check(ReferenceEquals(ordered.Statements[0], move), "address-exposed input is not re-read after a runtime query");

        Console.WriteLine("RUNTIME_ISINST_EFFECTS_PASS");
    }

    private static void Check(bool value, string message)
    {
        if (!value) throw new InvalidOperationException(message);
    }
}
