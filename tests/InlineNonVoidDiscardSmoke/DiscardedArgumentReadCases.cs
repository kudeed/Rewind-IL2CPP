using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class DiscardedArgumentReadCases
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _positive, _negative, _runtime, _emittedConversions, _checks;
    private sealed record Sample(Fixture Fixture, HVar Temporary, HAssign Read, HBlock CallBlock);

    private static void Check(bool condition, string why)
    { _checks++; Program.Check(condition, "adjacent returned-call argument: " + why); }

    private static Sample Make(bool split = false, bool generic = false, bool reference = false,
        bool shared = false, bool heldReturn = false)
    {
        var f = new Fixture(generic: generic, reference: reference, sharedReference: shared, heldReturn: heldReturn);
        HVar token = f.Variable(f.TemplateBody, "materializedToken", f.Short);
        var read = new HAssign(f.L(token), f.Read(f.Token, true)) { Address = 0x5100C };
        f.ReturnedCall.Arguments = [f.L(token)];
        HBlock callBlock = f.TemplateNonempty;
        if (split)
        {
            callBlock = f.Block(f.TemplateBody);
            callBlock.Statements.AddRange(f.TemplateNonempty.Statements);
            f.TemplateNonempty.Statements.Clear();
            f.TemplateNonempty.Statements.Add(read);
            f.TemplateNonempty.Statements.Add(new HJump(callBlock) { Address = 0x51010 });
        }
        else f.TemplateNonempty.Statements.Insert(0, read);
        return new Sample(f, token, read, callBlock);
    }

    private static (InlineFolding Inline, object Template, object Counts) Context(Fixture f)
    {
        var inline = new InlineFolding(new MethodPipeline(f.Analysis), f.Analysis);
        typeof(InlineFolding).GetField("_currentHir", Hidden)!.SetValue(inline, f.Caller);
        typeof(InlineFolding).GetField("_current", Hidden)!.SetValue(inline, f.Caller.Method);
        object? template = typeof(InlineFolding).GetMethod("MakeFlow", BindingFlags.Static | BindingFlags.NonPublic)!
            .Invoke(null, [f.Wrapper, f.TemplateBody]);
        Check(template != null, "complete original MakeFlow remains available");
        Type type = template!.GetType();
        type.GetField("ClassArguments")!.SetValue(template, f.Generic ? new[] { f.NativeResult } : Array.Empty<TypeSig>());
        type.GetField("SiteArguments")!.SetValue(template, f.Generic ? new[] { f.SiteResult } : Array.Empty<TypeSig>());
        type.GetField("Declaring")!.SetValue(template, f.Generic ? f.SiteOwner : null);
        Type counts = typeof(InlineFolding).GetNestedType("Counts", BindingFlags.NonPublic)!;
        return (inline, template, counts.GetMethod("Of")!.Invoke(null, [f.Caller])!);
    }

    private static object? Invoke(InlineFolding inline, string name, object?[] arguments)
    {
        try { return typeof(InlineFolding).GetMethod(name, Hidden)!.Invoke(inline, arguments); }
        catch (TargetInvocationException failure) when (failure.InnerException != null)
        { System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(failure.InnerException).Throw(); throw; }
    }

    private static void OriginalMismatchAndView(Sample sample)
    {
        Fixture f = sample.Fixture;
        string caller = HirPrinter.Print(f.Caller), callee = HirPrinter.Print(f.TemplateBody);
        HBlock[] blocks = f.Caller.Blocks.ToArray(), templateBlocks = f.TemplateBody.Blocks.ToArray();
        HStmt[][] statements = blocks.Select(b => b.Statements.ToArray()).ToArray();
        HStmt[][] templateStatements = templateBlocks.Select(b => b.Statements.ToArray()).ToArray();
        HExpr[] arguments = f.ReturnedCall.Arguments;
        var context = Context(f);
        object?[] projectionArguments = [context.Template, null];
        object? projected = Invoke(context.Inline, "ProjectDiscardedResult", projectionArguments);
        Check(projected != null && (string?)projectionArguments[1] == "complete-return-projection",
            "the exact original nonvoid flow reaches complete-return-projection");
        object?[] matchArguments = [f.Caller, f.Entry, 0, projected, context.Counts, null];
        Check(!(bool)Invoke(context.Inline, "TryFoldFlowCore", matchArguments)! && (string?)matchArguments[5] == "no-flow-match",
            "the original materialized comparison really reaches no-flow-match");
        Check(HirPrinter.Print(f.Caller) == caller && HirPrinter.Print(f.TemplateBody) == callee &&
            f.Caller.Blocks.SequenceEqual(blocks) && f.TemplateBody.Blocks.SequenceEqual(templateBlocks) &&
            blocks.Select((b, i) => b.Statements.SequenceEqual(statements[i])).All(x => x) &&
            templateBlocks.Select((b, i) => b.Statements.SequenceEqual(templateStatements[i])).All(x => x) &&
            ReferenceEquals(f.ReturnedCall.Arguments, arguments), "the first failed attempt changes neither graph nor cached expression container");
        object? view = Invoke(context.Inline, "ProjectDiscardedArgumentReads", [projected]);
        Check(view != null, "the bounded alternative view is produced without another callee recovery");
        var body = (HMethod)view!.GetType().GetField("Flow")!.GetValue(view)!;
        bool dangling = false;
        Check(InlineProofTraversal.TryVisit(body, e => dangling |= e is HLocal local && ReferenceEquals(local.Variable, sample.Temporary)) &&
            !dangling && !body.Locals.Contains(sample.Temporary), "the removed comparison temporary has no surviving use or declaration");
        Check(HirPrinter.Print(f.TemplateBody) == callee && ReferenceEquals(f.ReturnedCall.Arguments, arguments) &&
            f.TemplateBody.Locals.Contains(sample.Temporary) && sample.CallBlock.Statements.Any(s =>
                s is HReturn { Value: HCall } or HAssign { Value: HCall }), "the original callee retains its load, temporary and original call");
    }

    private static Fixture Accept(string label, Sample sample, bool expectOriginalMismatch = true)
    {
        Fixture f = sample.Fixture;
        if (expectOriginalMismatch) OriginalMismatchAndView(sample);
        string original = HirPrinter.Print(f.TemplateBody);
        HExpr[] arguments = f.ReturnedCall.Arguments;
        HStmt continuation = f.Join.Statements[0];
        Check(f.Fold(), label + ": actual MakeFlow / discarded projection / FlowMatch / Finish accepts");
        Check(HirPrinter.Print(f.TemplateBody) == original && ReferenceEquals(f.ReturnedCall.Arguments, arguments),
            label + ": cached callee and its argument container are unchanged");
        var expressions = new List<HExpr>();
        Check(InlineProofTraversal.TryVisit(f.Caller, expressions.Add), label + ": final caller traversal is complete");
        HCall[] publicCalls = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Wrapper)).ToArray();
        Check(publicCalls.Length == 1 && publicCalls[0].Type?.Key == f.SiteResult.Key && !publicCalls[0].Type!.IsVoid &&
            (publicCalls[0].DeclaringType ?? publicCalls[0].Method.DeclaringType.Sig).Key == f.SiteOwner.Key &&
            publicCalls[0].This is HLocal receiver && ReferenceEquals(receiver.Variable, f.Receiver),
            label + ": exact original public target, closed receiver and nonvoid result are retained");
        Check(f.Caller.Blocks.SelectMany(b => b.Statements).Any(s => s is HEval e && ReferenceEquals(e.Expression, publicCalls[0])) &&
            !expressions.OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Consume)) &&
            !expressions.OfType<HField>().Any(field => field.Field == f.Source || field.Field == f.Token || field.Field == f.Result),
            label + ": the complete implementation becomes one nonvoid call whose result is discarded");
        Check(f.Caller.Blocks.SelectMany(b => b.Statements).Count(s => ReferenceEquals(s, continuation)) == 1 &&
            f.Events.Count(e => e is { Phase: "projection", Gate: "complete-return-projection" }) == 1 &&
            f.Events.Count(e => e is { Phase: "consumption", Gate: "accepted" }) == 1,
            label + ": original continuation remains once and the existing two observations keep their contract");
        _positive++;
        return f;
    }

    private static void Reject(string label, Action<Sample> change, Func<Sample>? make = null, string? gate = null)
    {
        Sample sample = make?.Invoke() ?? Make(split: true);
        change(sample); Fixture f = sample.Fixture;
        string caller = HirPrinter.Print(f.Caller), callee = HirPrinter.Print(f.TemplateBody);
        HBlock[] blocks = f.Caller.Blocks.ToArray();
        HStmt[][] statements = blocks.Select(b => b.Statements.ToArray()).ToArray();
        HExpr[] arguments = f.ReturnedCall.Arguments;
        Check(!f.Fold(), label + ": held");
        Check(HirPrinter.Print(f.Caller) == caller && HirPrinter.Print(f.TemplateBody) == callee &&
            f.Caller.Blocks.SequenceEqual(blocks) && blocks.Select((b, i) => b.Statements.SequenceEqual(statements[i])).All(x => x) &&
            ReferenceEquals(f.ReturnedCall.Arguments, arguments), label + ": failed comparison is atomic for caller and cached template");
        if (gate != null) Check(f.Events.Any(e => e.Gate == gate), label + ": exact gate " + gate);
        _negative++;
    }

    private static HCall Trail(Fixture f) => new() { Method = f.Trail, Type = f.Void };

    private static void LaterThrow(Sample sample)
    {
        Fixture f = sample.Fixture;
        TypeSig small = f.Model.Sigs.Primitive(Il2CppTypeEnum.I1);
        HExpr Convert() => new HConv(HConvKind.OvfI1, new HConst(128, f.Integer)) { Type = small };
        f.Consume.Parameters = f.Consume.Parameters.Append(new ParamDef { Position = 1, Type = small }).ToArray();
        f.ReturnedCall.Arguments = [f.ReturnedCall.Arguments[0], Convert()];
        f.ActualCall.Arguments = [f.ActualCall.Arguments[0], Convert()];
    }

    private static int TokenRead(MethodDefinition method, FieldDefinition token)
    {
        int[] positions = method.Body.Instructions.Select((instruction, index) => (instruction, index))
            .Where(x => x.instruction.OpCode == OpCodes.Ldfld && x.instruction.Operand is FieldReference field &&
                (ReferenceEquals(field, token) || ReferenceEquals(field.Resolve(), token)))
            .Select(x => x.index).ToArray();
        Check(positions.Length == 1, "emitted body has the one exact original token field read");
        return positions[0];
    }

    private static void EmittedPrefixRejections()
    {
        Reject("plain base operand requires a real earlier castclass", sample =>
        {
            Fixture f = sample.Fixture;
            // ValueAs proves nominal assignability through TypeDef.BaseType. Primitive
            // object/string signatures have no Definition and cannot witness this cast.
            TypeSig source = f.Producer.Sig, item = f.ReferenceItem.Sig;
            f.ReferenceItem.BaseType = source;
            f.Wrapper.Parameters = [new ParamDef { Position = 0, Name = "value", Type = source }];
            f.Caller.Method.Parameters = f.Caller.Method.Parameters.Append(new ParamDef { Position = 1, Name = "value", Type = source }).ToArray();
            f.Consume.Parameters = [new ParamDef { Position = 0, Name = "item", Type = item }, new ParamDef { Position = 1, Name = "token", Type = f.Short }];
            f.ReturnedCall.Arguments = [new HArg(0) { Type = source }, f.ReturnedCall.Arguments[0]];
            f.ActualCall.Arguments = [new HArg(1) { Type = source }, f.ActualCall.Arguments[0]];
            Emitted.Inspect(f, (callee, caller, token) =>
            {
                string itemName = f.ReferenceItem.Namespace + "." + f.ReferenceItem.Name;
                string sourceName = f.Producer.Namespace + "." + f.Producer.Name;
                TypeDefinition emittedItem = callee.Module.Types.Single(t => t.FullName == itemName);
                TypeDefinition emittedSource = callee.Module.Types.Single(t => t.FullName == sourceName);
                Check(emittedItem.BaseType is { } emittedBase && ReferenceEquals(emittedBase.Resolve(), emittedSource),
                    "emitted nominal subclass retains the exact fixture base declaration");
                int oldCast = callee.Body.Instructions.Select((instruction, index) => (instruction, index))
                    .Single(x => x.instruction.OpCode == OpCodes.Castclass && x.instruction.Operand is TypeReference type &&
                        ReferenceEquals(type.Resolve(), emittedItem)).index;
                int callerCast = caller.Body.Instructions.Select((instruction, index) => (instruction, index))
                    .Single(x => x.instruction.OpCode == OpCodes.Castclass && x.instruction.Operand is TypeReference type &&
                        ReferenceEquals(type.Resolve(), emittedItem)).index;
                Check(TokenRead(callee, token) < oldCast && callerCast < TokenRead(caller, token),
                    "real ValueAs emits the conversion on opposite sides of the field read; the comparison cannot commute them");
            });
            _emittedConversions++;
        });
        Reject("value-this is a real ldobj read, not a plain operand", sample =>
        {
            Fixture f = sample.Fixture;
            f.Consume.Parameters = [new ParamDef { Position = 0, Name = "whole", Type = f.SiteOwner }, new ParamDef { Position = 1, Name = "token", Type = f.Short }];
            f.ReturnedCall.Arguments = [new HArg(-1) { Type = f.NativeOwner }, f.ReturnedCall.Arguments[0]];
            f.ActualCall.Arguments = [f.L(f.Receiver), f.ActualCall.Arguments[0]];
            Emitted.Inspect(f, (callee, _, token) =>
            {
                int[] loads = callee.Body.Instructions.Select((instruction, index) => (instruction, index))
                    .Where(x => x.instruction.OpCode == OpCodes.Ldobj).Select(x => x.index).ToArray();
                Check(loads.Length != 0 && loads.All(index => index > TokenRead(callee, token)),
                    "real value-this evaluation emits ldobj after the materialized token read");
            });
            _emittedConversions++;
        });
    }

    private static void Structural()
    {
        Accept("same-block scalar read", Make());
        Accept("private jump and returned-call temporary", Make(split: true, heldReturn: true));
        Accept("closed generic Boolean", Make(split: true, generic: true));
        Accept("closed generic reference", Make(generic: true, reference: true));
        Accept("shared object template and closed reference caller", Make(split: true, generic: true, reference: true, shared: true));
        Sample renamed = Make(split: true);
        Fixture r = renamed.Fixture;
        foreach (HVar local in r.Caller.Locals.Concat(r.TemplateBody.Locals)) local.Name = "different_" + local.Index;
        r.TemplateBody.Blocks = [r.TemplateEntry, renamed.CallBlock, r.TemplateNonempty, r.TemplateEmpty];
        r.Caller.Blocks = [r.Caller.Blocks[0], r.Join, r.Empty, r.Nonempty, r.Entry];
        var branch = (HBranch)r.Entry.Statements[^1];
        branch.Condition = new HUnary(HUnaryOp.LogicalNot, branch.Condition) { Type = r.Bool };
        (branch.WhenTrue, branch.WhenFalse) = (branch.WhenFalse, branch.WhenTrue);
        Accept("renamed locals, block order and reversed branch", renamed);
        Sample later = Make(split: true); LaterThrow(later);
        Accept("a later argument still throws after the retained field read", later);

        Sample materialized = Make(split: true);
        Fixture m = materialized.Fixture;
        HVar token = m.Variable(m.Caller, "callerToken", m.Short);
        m.Nonempty.Statements.Insert(0, new HAssign(m.L(token), m.ActualCall.Arguments[0]));
        m.ActualCall.Arguments[0] = m.L(token);
        Accept("the original materialized spelling still uses the original route", materialized, expectOriginalMismatch: false);

        Reject("effect between original read and call", s => s.CallBlock.Statements.Insert(0, new HEval(Trail(s.Fixture))));
        Reject("extra caller effect", s => s.Fixture.Nonempty.Statements.Insert(0, new HEval(Trail(s.Fixture))));
        Reject("temporary has a second read", s => s.CallBlock.Statements.Insert(0, new HEval(s.Fixture.L(s.Temporary))));
        Reject("temporary has a second definition", s => s.Fixture.TemplateEmpty.Statements.Insert(0,
            new HAssign(s.Fixture.L(s.Temporary), new HConst((short)0, s.Fixture.Short))));
        Reject("temporary is also passed by reference", s =>
        {
            Fixture f = s.Fixture; TypeSig reference = f.Model.Sigs.ByRef(f.Short);
            f.Consume.Parameters = f.Consume.Parameters.Append(new ParamDef { Position = 1, Type = reference }).ToArray();
            f.ReturnedCall.Arguments = [f.ReturnedCall.Arguments[0], new HAddressOf(f.L(s.Temporary)) { Type = reference }];
            f.ActualCall.Arguments = [f.ActualCall.Arguments[0], new HAddressOf(f.Read(f.Token, false)) { Type = reference }];
        });
        Reject("mutable field is outside the readonly relation", s =>
            s.Fixture.Token.Attrs = (ushort)(s.Fixture.Token.Attrs & ~FieldDef.InitOnly));
        Reject("reference-object field is not a value-place read", s =>
        {
            Fixture f = s.Fixture;
            var field = new FieldDef { Index = f.Model.Fields.Length, Token = 0x04000010, Name = "otherRead", DeclaringType = f.Producer,
                Type = f.Short, Offset = 16, Attrs = FieldDef.InitOnly | 1 };
            f.Producer.Fields = f.Producer.Fields.Append(field).ToArray(); f.Model.Fields = f.Model.Fields.Append(field).ToArray();
            HField Read(HVar root, TypeSig owner) => new() { Field = field, Object = f.L(root), DeclaringType = owner, Type = f.Short };
            s.Read.Value = Read(f.TemplateSource, f.NativeProducer);
            f.ActualCall.Arguments[0] = Read(f.ActualSource, f.SiteProducer);
        });
        Reject("a previous argument reads memory", s =>
        {
            Fixture f = s.Fixture;
            f.Consume.Parameters = [new ParamDef { Position = 0, Type = f.NativeResult }, new ParamDef { Position = 1, Type = f.Short }];
            f.ReturnedCall.Arguments = [f.Read(f.Result, true), f.ReturnedCall.Arguments[0]];
            f.ActualCall.Arguments = [f.Read(f.Result, false), f.ActualCall.Arguments[0]];
        });
        Reject("a previous argument can throw", s =>
        {
            Fixture f = s.Fixture; TypeSig small = f.Model.Sigs.Primitive(Il2CppTypeEnum.I1);
            HExpr Convert() => new HConv(HConvKind.OvfI1, new HConst(128, f.Integer)) { Type = small };
            f.Consume.Parameters = [new ParamDef { Position = 0, Type = small }, new ParamDef { Position = 1, Type = f.Short }];
            f.ReturnedCall.Arguments = [Convert(), f.ReturnedCall.Arguments[0]];
            f.ActualCall.Arguments = [Convert(), f.ActualCall.Arguments[0]];
        });
        Reject("receiver evaluation is a call", s =>
        {
            Fixture f = s.Fixture;
            var factory = new MethodDef { Name = "Factory", DeclaringType = f.User, ReturnType = f.SiteProducer, Flags = 6 | MethodDef.Static };
            f.ReturnedCall.This = new HCall { Method = factory, Type = f.NativeProducer };
            f.ActualCall.This = new HCall { Method = factory, Type = f.SiteProducer };
        });
        Reject("actual field declaration annotation disagrees", s =>
            ((HField)s.Fixture.ActualCall.Arguments[0]).DeclaringType = s.Fixture.SiteOwner, gate: "discarded-argument-read-contract");
        Reject("actual field type annotation disagrees", s =>
            s.Fixture.ActualCall.Arguments[0].Type = s.Fixture.Integer, gate: "discarded-argument-read-contract");
        Reject("nested generic field owner is not the declared closed owner", s =>
            ((HField)((HField)s.Fixture.ActualCall.Arguments[0]).Object!).Type = s.Fixture.Model.Sigs.GenericInst(s.Fixture.TaskOwner, [s.Fixture.Integer]),
            () => Make(split: true, generic: true), "discarded-argument-read-contract");
        Reject("original parameter metadata disagrees with the read", s => s.Fixture.Consume.Parameters[0].Type = s.Fixture.Integer);
        Reject("method generic arguments are not admitted by this relation", s => s.Fixture.ActualCall.MethodArguments = [s.Fixture.Bool]);
        Reject("an escaped caller receiver keeps the original read rejection", s =>
            s.Fixture.Join.Statements.Insert(0, new HEval(new HAddressOf(s.Fixture.L(s.Fixture.Receiver))
                { Type = s.Fixture.Model.Sigs.ByRef(s.Fixture.SiteOwner) })), gate: "discarded-value-has-observable-read");
        Reject("implicit constructor byref keeps the original read rejection", s =>
        {
            Fixture f = s.Fixture;
            var ctor = new MethodDef { Name = ".ctor", DeclaringType = f.User, ReturnType = f.Void, Flags = 6,
                Parameters = [new ParamDef { Position = 0, Type = f.Model.Sigs.ByRef(f.SiteOwner) }] };
            f.Join.Statements.Insert(0, new HEval(new HNewObject { Constructor = ctor, Arguments = [f.L(f.Receiver)], Type = f.User.Sig }));
        }, gate: "discarded-value-has-observable-read");
        Reject("suspension-arm byref stays conservatively held", s =>
        {
            Fixture f = s.Fixture; int argument = f.Caller.Method.Parameters.Length;
            f.Caller.Method.Parameters = f.Caller.Method.Parameters.Append(new ParamDef { Position = argument, Type = f.Bool }).ToArray();
            var park = new MethodDef { Name = "Park", DeclaringType = f.User, ReturnType = f.Void, Flags = 6 | MethodDef.Static,
                Parameters = [new ParamDef { Position = 0, Type = f.Model.Sigs.ByRef(f.SiteOwner) }] };
            HBlock pending = f.Block(f.Caller);
            pending.Statements.Add(new HEval(new HCall { Method = park, Arguments = [f.L(f.Receiver)], Type = f.Void }));
            pending.Statements.Add(new HReturn(null));
            f.Caller.Blocks[0].Statements[^1] = new HBranch(new HArg(argument) { Type = f.Bool }, f.Entry, pending);
        }, gate: "discarded-value-has-observable-read");
        Reject("runtime external entry into the consumed arm", s =>
        {
            Fixture f = s.Fixture; int argument = f.Caller.Method.Parameters.Length;
            f.Caller.Method.Parameters = f.Caller.Method.Parameters.Append(new ParamDef { Position = argument, Type = f.Bool }).ToArray();
            HBlock prefix = f.Caller.Blocks[0];
            prefix.Statements.Insert(1, new HAssign(f.L(f.ActualSource), f.Read(f.Source, false)));
            prefix.Statements[^1] = new HBranch(new HArg(argument) { Type = f.Bool }, f.Entry, f.Nonempty);
        }, gate: "discarded-flow-has-external-entry");
        Reject("the result is still observed", s =>
        {
            Fixture f = s.Fixture; HVar value = f.Variable(f.Caller, "usedResult", f.Bool);
            f.Caller.Method.ReturnType = f.Bool;
            f.Empty.Statements.Insert(0, new HAssign(f.L(value), f.Read(f.Result, false)));
            f.Nonempty.Statements[0] = new HAssign(f.L(value), f.ActualCall);
            f.Join.Statements[^1] = new HReturn(f.L(value));
        });
        Reject("caller protected scope changes", s => s.Fixture.Nonempty.Scope = 2);
    }

    private static void Runtime()
    {
        for (int variant = 0; variant < 3; variant++)
        {
            Sample before = Make(split: variant != 0, heldReturn: variant == 1);
            Sample after = Make(split: variant != 0, heldReturn: variant == 1);
            if (variant == 2) { LaterThrow(before); LaterThrow(after); }
            Check(after.Fixture.Fold(), "runtime comparison enters the actual full consumer");
            Func<bool, bool, short, bool, string> original = Emitted.Build(before.Fixture, folded: false);
            Func<bool, bool, short, bool, string> restored = Emitted.Build(after.Fixture, folded: true);
            foreach (bool source in new[] { false, true })
                foreach (bool throws in new[] { false, true })
                    foreach (short token in new short[] { -32768, -1, 0, 32767 })
                        foreach (bool fallback in new[] { false, true })
                        {
                            string expected = original(source, throws, token, fallback), actual = restored(source, throws, token, fallback);
                            Check(expected == actual, "original complete callee and restored public call preserve CLR effects/throw/order: " + expected + " / " + actual);
                            if (variant == 2 && source)
                                Check(actual.StartsWith("OverflowException:", StringComparison.Ordinal) && !actual.Contains("consume:", StringComparison.Ordinal) &&
                                    !actual.Contains("trail", StringComparison.Ordinal), "later argument throws before the returned call or continuation");
                            else
                            {
                                string events = source ? "consume:" + token + (throws ? "|InvalidOperationException:producer failure" : "|trail|ok") : "trail|ok";
                                Check(actual == events, "independent expected token/effect/exception sequence");
                            }
                            _runtime++;
                        }
        }
    }

    internal static void Run()
    {
        Structural(); EmittedPrefixRejections(); Runtime();
        Console.WriteLine($"INLINE_DISCARDED_ARGUMENT_READ_PASS positive={_positive} negative={_negative} runtime={_runtime} " +
            $"emitted_conversion_cases={_emittedConversions} checks={_checks}");
    }
}
