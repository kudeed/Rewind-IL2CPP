using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Metadata;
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
        var target = new TypeDef { Index = 1, Namespace = "Fixture", Name = "IQuery", Flags = TypeDef.Interface | TypeDef.Abstract };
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
        moves.Method.ReturnType = obj;
        moves.Locals.Add(source); moves.Locals.Add(destination);
        LateMoves.Run(moves);
        Check(ReferenceEquals(ordered.Statements[0], move), "address-exposed input is not re-read after a runtime query");

        CheckArgumentSnapshots(sigs, owner, target, obj);
        CheckInliningPass();
        Console.WriteLine("RUNTIME_ISINST_EFFECTS_PASS");
    }

    private static void CheckArgumentSnapshots(SigFactory sigs, TypeDef owner, TypeDef target, TypeSig obj)
    {
        // Exercise the actual BeforeEach -> Scan -> Threatens path used by synthesized-call
        // argument validation. These checks do not infer COM behavior from a desktop runtime.
        var flags = System.Reflection.BindingFlags.Static | System.Reflection.BindingFlags.NonPublic;
        Type folding = typeof(InlineFolding);
        var beforeEach = folding.GetMethod("BeforeEach", flags)!;
        var scan = folding.GetMethod("Scan", flags)!;
        var threatens = folding.GetMethod("Threatens", flags)!;
        Type sensitivityType = folding.GetNestedType("Sensitivity", System.Reflection.BindingFlags.NonPublic)!;
        TypeSig number = sigs.Primitive(Il2CppTypeEnum.I4);
        var field = new FieldDef { DeclaringType = owner, Name = "Mutable", Attrs = FieldDef.Static, Type = number };
        HField Read() => new() { Field = field, Type = number };
        HTypeExpr Test(bool effectful) => new(effectful ? HTypeOp.RuntimeIsInst : HTypeOp.IsInst,
            target.Sig, new HArg(0) { Type = obj }) { Type = target.Sig };
        bool Threatened(HStmt earlier, HExpr candidate)
        {
            var use = new HReturn(new HArg(1) { Type = number });
            var block = new HBlock { Id = 0, Statements = [earlier, use] };
            var flow = new HMethod { Method = new MethodDef
            {
                DeclaringType = owner, Name = "Snapshot", Flags = MethodDef.Static, ReturnType = number,
                Parameters = [new ParamDef { Name = "object", Type = obj }, new ParamDef { Name = "value", Type = number }],
            }, Blocks = [block] };
            var before = (System.Collections.IDictionary)beforeEach.Invoke(null, [flow])!;
            object sensitivity = Activator.CreateInstance(sensitivityType, nonPublic: true)!;
            scan.Invoke(null, [candidate, false, sensitivity]);
            return (bool)threatens.Invoke(null, [before[use], sensitivity])!;
        }
        foreach (bool effectful in new[] { false, true })
        {
            Check(Threatened(new HEval(Test(effectful)), Read()) == effectful,
                "a mutable field argument cannot be read before an earlier runtime query callback");
            Check(Threatened(new HAssign(Read(), new HConst(1, number)), Test(effectful)) == effectful,
                "the runtime query itself cannot be hoisted across a write to externally visible state");
        }
    }

    private static void CheckInliningPass()
    {
        // A private field supplies the real Pass/Measure member anchor. The positive pure
        // twin ensures this is an eligible synthesized call, not a vacuous no-match case.
        foreach (bool effectful in new[] { false, true })
        {
            const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
            var image = new InlineImage();
            var metadata = typeof(MetadataFile).GetConstructor(hidden, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!;
            var binary = typeof(Il2CppBinary).GetConstructor(hidden, null,
                [typeof(NativeImage), typeof(int)], null)!;
            var model = new Il2CppModel(image,
                (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
                (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
            var assembly = new AssemblyModel { Name = "RuntimeIsInstInlineFixture" };
            int nextType = 0;
            TypeDef NewType(string name, uint flags = 1)
            {
                var type = new TypeDef { Index = nextType++, Name = name, Namespace = "Fixture", Flags = flags, Assembly = assembly };
                type.Sig = model.Sigs.TypeDef(type);
                return type;
            }
            TypeDef owner = NewType("Owner"), callerType = NewType("Caller"), global = NewType("Global");
            TypeDef target = NewType("IQuery", 1 | TypeDef.Interface | TypeDef.Abstract);
            TypeSig obj = model.Sigs.Primitive(Il2CppTypeEnum.Object),
                number = model.Sigs.Primitive(Il2CppTypeEnum.I4),
                boolean = model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
            var bias = new FieldDef { Name = "privateBias", DeclaringType = owner, Type = number, Attrs = 1 | FieldDef.Static };
            var mutable = new FieldDef { Index = 1, Name = "mutableValue", DeclaringType = global, Type = number, Attrs = 6 | FieldDef.Static };
            var callee = new MethodDef { Name = "F", DeclaringType = owner, ReturnType = number, Flags = 6 | MethodDef.Static,
                Parameters = [new ParamDef { Name = "o", Position = 0, Type = obj },
                    new ParamDef { Name = "v", Position = 1, Type = number }] };
            var caller = new MethodDef { Index = 1, Name = "Call", DeclaringType = callerType, ReturnType = number, Flags = 6 | MethodDef.Static,
                Parameters = [new ParamDef { Name = "o", Position = 0, Type = obj }] };
            owner.Fields = [bias]; owner.Methods = [callee];
            global.Fields = [mutable]; callerType.Methods = [caller];
            model.Types = [owner, callerType, global, target]; assembly.Types.AddRange(model.Types); model.Assemblies = [assembly];
            model.Fields = [bias, mutable]; model.Methods = [callee, caller];
            HField Field(FieldDef value) => new() { Field = value, Type = value.Type };
            HMethod Flow(MethodDef method, HExpr value)
            {
                var flow = new HMethod { Method = method };
                HVar capture = flow.NewLocal(target.Sig, "query");
                HLocal Local() => new(capture) { Type = target.Sig };
                var entry = new HBlock { Id = 0 };
                // Pass requires its foreign-member anchor to be in a statement
                // already consumed by FlowMatch.Walk. Return expressions are only
                // compared later by Finish, so a return-only anchor never reaches
                // argument-order validation (even for the intended pure control).
                HVar capturedBias = flow.NewLocal(number, "bias");
                HLocal Bias() => new(capturedBias) { Type = number };
                var yes = new HBlock { Id = 1, Statements =
                [
                    new HAssign(Bias(), Field(bias)),
                    new HReturn(new HBinary(HBinaryOp.Add, value, Bias()) { Type = number }),
                ] };
                var no = new HBlock { Id = 2, Statements = [new HReturn(new HConst(0, number))] };
                entry.Statements.Add(new HAssign(Local(), new HTypeExpr(
                    effectful ? HTypeOp.RuntimeIsInst : HTypeOp.IsInst, target.Sig,
                    new HArg(0) { Type = obj }) { Type = target.Sig }));
                entry.Statements.Add(new HBranch(new HCompare(HCompareOp.Ne, Local(),
                    new HConst(null, obj)) { Type = boolean }, yes, no));
                flow.Blocks = [entry, yes, no];
                return flow;
            }
            var analysis = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            var pipeline = new MethodPipeline(analysis);
            HMethod templateFlow = Flow(callee, new HArg(1) { Type = number });
            object template = typeof(InlineFolding).GetMethod("MakeFlow", BindingFlags.Static | BindingFlags.NonPublic)!
                .Invoke(null, [callee, templateFlow]) ?? throw new InvalidOperationException("production MakeFlow rejected the test template");
            Type listType = typeof(List<>).MakeGenericType(template.GetType());
            var templates = (System.Collections.IList)Activator.CreateInstance(listType)!;
            templates.Add(template);
            int levels = (int)typeof(InlineFolding).GetField("Levels", BindingFlags.Static | BindingFlags.NonPublic)!.GetValue(null)!;
            // Seed only the normal template cache. Run still performs member discovery, flow
            // matching, binding, BeforeEach/Threatens validation, and CFG replacement.
            for (int level = -1; level <= levels; level++) pipeline.Kept.Templates[(owner, level)] = templates;
            HMethod site = Flow(caller, Field(mutable));
            new InlineFolding(pipeline, analysis).Run(site);
            int folded = 0, queries = 0;
            foreach (HStmt statement in site.Blocks.SelectMany(b => b.Statements))
                FinallyFolding.Visit(statement, e =>
                {
                    if (e is HCall c && ReferenceEquals(c.Method, callee)) folded++;
                    if (e is HTypeExpr { Op: HTypeOp.RuntimeIsInst }) queries++;
                });
            Check(effectful ? folded == 0 && queries == 1 : folded == 1,
                "the full Pass retains a mutable field read after the runtime query; its pure twin remains foldable; " +
                $"effectful={effectful}, folded={folded}, runtimeQueries={queries}");
        }
    }

    private sealed class InlineImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal InlineImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }

    private static void Check(bool value, string message)
    {
        if (!value) throw new InvalidOperationException(message);
    }
}
