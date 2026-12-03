using System.Collections;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    internal static int Checks;
    internal static void Check([System.Diagnostics.CodeAnalysis.DoesNotReturnIf(false)] bool condition, string message)
    { Checks++; if (!condition) throw new InvalidOperationException(message); }

    private static int Main()
    {
        int positive = 0, negative = 0, freshness = 0, runtime = 0, builders = 0;
        foreach (string mode in new[] { "flag", "flag-effect", "low-mask", "low-int", "low-uint" })
        {
            var f = new Fixture(mode); object? captured = f.Capture();
            Check(captured != null && f.Current(captured), mode + ": complete canonical ABI/field witness");
            object proof = captured!;
            HExpr expression = f.Low && mode != "low-mask" ? f.LowValue(proof, f.Caller.ReturnType)! :
                f.MaskValue(proof, mode == "low-mask" ? 0xFFFFFFFFUL : 0x100000000UL, f.ULong)!;
            HField[] fields = Walk(expression).OfType<HField>().ToArray();
            Check(fields.Length == 1 && ReferenceEquals(fields[0].Field, f.Low ? f.Code : f.Flag) &&
                ReferenceEquals(fields[0].Object, f.Argument), mode + ": exactly one original argument field is read");
            Check(!Walk(expression).Any(e => e is HOpaque or HSelect or HCompare) &&
                (!f.Low ? Walk(expression).OfType<HBinary>().Any(e => e.Op == HBinaryOp.And) : true),
                mode + ": no complete struct bits, padding read, or truth normalization");
            string original = f.Function.Dump(); var (builder, body) = f.Build();
            Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
                !Expressions(body).OfType<HOpaque>().Any(), mode + ": production builder remains typed; " + string.Join(";", body.Problems));
            if (mode is "flag" or "flag-effect" or "low-mask")
                Check(body.Notes.Count(n => n.StartsWith("reconstructed scalar field mask from aggregate argument:")) == 1,
                    mode + ": exact mask hook is exercised by the normal builder");
            else
            {
                // The ordinary Trunc path may already project byte zero. Exercise the new numeric
                // fallback independently on this builder's actual cached argument, then emit that
                // returned expression in the same complete native-equivalent body for the CLR oracle.
                HArg argument = f.CachedArgument(builder);
                HExpr projected = (HExpr)typeof(HirBuilder).GetMethod("StructAsNumber", Fixture.Private)!
                    .Invoke(builder, [argument, f.Caller.ReturnType])!;
                Check(projected is HField || projected is HConv { Operand: HField }, mode + ": numeric fallback returns the exact low field");
                Check(body.Notes.Any(n => n.StartsWith("reconstructed exact Int32 field from aggregate argument:")),
                    mode + ": the narrow StructAsNumber hook is independently exercised");
                HReturn returned = body.Blocks.SelectMany(b => b.Statements).OfType<HReturn>().Single();
                returned.Value = projected;
            }
            Check(original == f.Function.Dump(), mode + ": native MIR and its source/effect order are unchanged");
            Check(Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Before)) == (f.Effect ? 1 : 0),
                mode + ": the original preceding effect remains exactly once");
            runtime += Runtime.Verify(f, body); builders++; positive++;
        }
        foreach (var (name, mutate) in Rejections())
        {
            var f = new Fixture(); mutate(f);
            Check(f.Capture() == null, name + ": malformed or unsupported original binding is refused"); negative++;
        }
        foreach (var (name, mutate) in new (string, Action<Fixture>)[]
        {
            ("cached low field raw offset", f => f.Code.Offset = 17),
            ("cached flag field raw offset", f => f.Flag.Offset = 21),
            ("cached raw instance size", f => f.Message.Sizes = new RawTypeSizes(32, 8, 0, 0)),
            ("cached raw field type", f => f.Code.Type = f.UInt),
        })
        {
            var f = new Fixture(); _ = f.Analysis.Layouts.Of(f.Message.Sig); mutate(f);
            Check(f.Capture() == null, name + ": a previous valid layout cannot hide changed raw metadata"); negative++;
        }
        {
            var f = new Fixture(); TypeDef prefix = f.PreparePrefix(); f.AddPrefixArgument(prefix);
            int originalPosition = f.Lifted.Abi.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1).Position;
            Check(f.Capture() == null, "an otherwise valid preceding 8B argument is outside the single-parameter proof");
            f.ExpandPrefix(prefix);
            MethodAbi current = new Aapcs64Abi(f.Model, new LayoutCalculator(f.Model)).For(f.Caller, [], []);
            int currentPosition = current.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1).Position;
            Check(originalPosition == 2 && currentPosition == 3 && f.Capture() == null,
                "cached Prefix8-to-16 ABI cannot retain the old x2 Message binding when current native ABI requires x3"); negative += 2;
        }
        {
            var f = new Fixture(); TypeDef prefix = f.PreparePrefix(); object proof = f.Capture()!;
            Check(proof != null && f.Current(proof), "single argument remains valid while the unrelated Prefix type exists");
            f.AddPrefixArgument(prefix);
            Check(!f.Current(proof) && f.LowValue(proof, f.Int) == null,
                "adding a preceding 8B parameter after capture invalidates the original parameter list and native position");
            f.ExpandPrefix(prefix);
            Check(!f.Current(proof) && f.MaskValue(proof, 0x100000000UL, f.ULong) == null,
                "a subsequent Prefix8-to-16 change cannot revive the stale argument witness"); freshness += 2;
        }
        foreach (var (name, mutate) in FreshnessCases())
        {
            var f = new Fixture(); object proof = f.Capture()!; Check(proof != null, name + ": starts with a valid witness");
            mutate(f);
            Check(!f.Current(proof) && f.LowValue(proof, f.Int) == null && f.MaskValue(proof, 0x100000000UL, f.ULong) == null,
                name + ": stale witness cannot read either scalar field"); freshness++;
        }
        {
            var f = new Fixture(); object proof = f.Capture()!; var other = new Fixture();
            foreach (ulong mask in new[] { 0UL, 1UL, 0x200000000UL, 0xFF00000000UL, 0x100FFFFFFFFUL, ulong.MaxValue })
            { Check(f.MaskValue(proof, mask, f.ULong) == null, "unsupported or padding mask stays explicit: " + mask); negative++; }
            foreach (TypeSig target in new[] { f.Long, f.ULong, f.Bool, other.Int })
            { Check(f.LowValue(proof, target) == null, "low field is not a full-width, Boolean, or foreign scalar conversion"); negative++; }
            Check(f.MaskValue(proof, 0x100000000UL, other.ULong) == null,
                "a same-kind scalar from another signature factory cannot relabel the result"); negative++;
        }
        {
            var f = new Fixture(); f.Operation.In[1].Imm = 0x200000000L;
            var (builder, body) = f.Build();
            Check(body.Problems.Any(p => p.Contains("used as a number")) &&
                Expressions(body).OfType<HOpaque>().Any(e => e.Text == "struct_bits"),
                "a real neighboring-bit consumer retains the original struct_bits diagnostic");
            string before = HirPrinter.Print(body);
            var semantics = (IDictionary)Fixture.Member(builder, "_sem")!; int count = semantics.Count;
            object? result = typeof(HirBuilder).GetMethod("ScalarArgumentFieldMask", Fixture.Private)!.Invoke(builder, [f.Operation]);
            Check(result == null && count == semantics.Count && before == HirPrinter.Print(body),
                "failed mask prefilter does not evaluate its source or mutate finished HIR"); negative++;
        }
        Console.WriteLine($"SCALAR_ARGUMENT_FIELD_BITS_PASS positive={positive} negative={negative} freshness={freshness} builders={builders} whole_runtime={runtime} checks={Checks}");
        return 0;
    }

    private static IEnumerable<(string Name, Action<Fixture> Change)> Rejections()
    {
        yield return ("pointer width", f => f.Image.SetPointerSize(4));
        yield return ("source register width", f => f.Source.Type = VT.I32);
        yield return ("dead source", f => f.Source.Dead = true);
        yield return ("not a Param producer", f => f.Source.Op = Op.Const);
        yield return ("missing canonical source", f => f.Function.Params.Clear());
        yield return ("wrong source register", f => f.Source.Imm = 1);
        yield return ("argument index", f => f.Argument.Index = 1);
        yield return ("annotation without declaration", f => f.Argument.Type = f.Object.Sig);
        yield return ("byref declaration", f => f.Caller.Parameters[0].Type = f.Model.Sigs.ByRef(f.Message.Sig));
        yield return ("parameter position", f => f.Caller.Parameters[0].Position = 1);
        yield return ("unknown ABI", f => f.Lifted.Abi.Known = false);
        yield return ("fully shared runtime ABI", f => f.Lifted.Abi.UsesFullySharedRuntime = true);
        yield return ("fully shared result ABI", f => f.Lifted.Abi.UsesFullySharedReturnBuffer = true);
        yield return ("indirect aggregate ABI", f => f.Lifted.Abi.Params[0] = f.Lifted.Abi.Params[0] with { Pass = PassKind.Indirect });
        yield return ("pair aggregate ABI", f => f.Lifted.Abi.Params[0] = f.Lifted.Abi.Params[0] with { Pass = PassKind.IntegerPair, Count = 2 });
        yield return ("wrong ABI extent", f => f.Lifted.Abi.Params[0] = f.Lifted.Abi.Params[0] with { Size = 4 });
        yield return ("stack ABI instead of register", f => f.Lifted.Abi.Params[0] = f.Lifted.Abi.Params[0] with { Position = 8 });
        yield return ("wrong ABI type", f => f.Lifted.Abi.Params[0] = f.Lifted.Abi.Params[0] with { Type = f.Long });
        yield return ("consistent but wrong cached ABI position", f =>
        {
            f.Lifted.Abi.Params[0] = f.Lifted.Abi.Params[0] with { Position = 1 };
            f.Source.Imm = 1; f.Function.Params.Clear(); f.Function.Params[1] = f.Source;
        });
        yield return ("trailing metadata ABI position", f => f.Lifted.Abi.Params[^1] = f.Lifted.Abi.Params[^1] with { Position = 6 });
        yield return ("return ABI kind", f => f.Lifted.Abi.Return = ReturnKind.StructInRegister);
        yield return ("return ABI extent", f => f.Lifted.Abi.ReturnSize = 4);
        yield return ("non-fixed aggregate return", f =>
        {
            f.Caller.ReturnType = f.Message.Sig;
            f.Lifted.Abi = new Aapcs64Abi(f.Model, new LayoutCalculator(f.Model)).For(f.Caller, [], []);
        });
        yield return ("generic caller", f => f.Caller.GenericParameters = [new GenericParam { OwnerMethod = f.Caller, IsMethodParameter = true }]);
        yield return ("generic owner", f => f.Message.GenericParameters = [new GenericParam { OwnerType = f.Message }]);
        yield return ("hidden type", f => f.Message.Flags &= ~TypeDef.VisibilityMask);
        yield return ("explicit layout", f => f.Message.Flags = (f.Message.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout);
        yield return ("enum carrier", f => f.Message.IsEnum = true);
        yield return ("byref-like carrier", f => f.Message.IsByRefLike = true);
        yield return ("reference carrier", f => f.Message.IsValueType = false);
        yield return ("packed carrier", f => f.Message.PackingSize = 1);
        yield return ("raw instance size", f => f.Message.Sizes = new RawTypeSizes(32, 8, 0, 0));
        yield return ("raw native size", f => f.Message.Sizes = new RawTypeSizes(24, 16, 0, 0));
        yield return ("private low field", f => f.Code.Attrs = 1);
        yield return ("static flag field", f => f.Flag.Attrs |= FieldDef.Static);
        yield return ("unsigned low field is a different layout", f => f.Code.Type = f.UInt);
        yield return ("float low field", f => f.Code.Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4));
        yield return ("byte is not declared Boolean", f => f.Flag.Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.U1));
        yield return ("wrong raw low offset", f => f.Code.Offset = 17);
        yield return ("wrong raw flag offset", f => f.Flag.Offset = 21);
        yield return ("overlapping raw fields", f => f.Flag.Offset = 16);
        yield return ("field owner identity", f => f.Flag.DeclaringType = f.Host);
        yield return ("canonical field table identity", f => f.Model.Fields[0] = f.Flag);
        yield return ("duplicated field entry", f => f.Message.Fields = [f.Code, f.Code]);
        yield return ("missing field", f => f.Message.Fields = [f.Code]);
        yield return ("cached layout extent", f => f.Analysis.Layouts.Of(f.Message.Sig).Size = 16);
        yield return ("cached layout padding boundary", f => f.Analysis.Layouts.Of(f.Message.Sig).DataSize = 8);
        yield return ("cached layout alignment", f => f.Analysis.Layouts.Of(f.Message.Sig).Align = 8);
        yield return ("unknown cached layout", f => f.Analysis.Layouts.Of(f.Message.Sig).Known = false);
        yield return ("native caller address mismatch", f => f.Caller.Address += 4);
        yield return ("native range outside image", f => f.Function.End = 0x3000);
    }

    private static IEnumerable<(string Name, Action<Fixture> Change)> FreshnessCases()
    {
        yield return ("field offset", f => f.Code.Offset++);
        yield return ("field primitive type", f => f.Flag.Type = f.Int);
        yield return ("field visibility", f => f.Flag.Attrs = 1);
        yield return ("field token", f => f.Flag.Token++);
        yield return ("field owner", f => f.Code.DeclaringType = f.Host);
        yield return ("field array identity", f => f.Message.Fields = f.Message.Fields.ToArray());
        yield return ("canonical field table", f => f.Model.Fields[0] = f.Flag);
        yield return ("raw size epoch", f => f.Message.Sizes = new RawTypeSizes(24, 8, 8, 0));
        yield return ("raw packing epoch", f => f.Message.PackingSize = 4);
        yield return ("layout fields identity", f => f.Analysis.Layouts.Of(f.Message.Sig).Fields = f.Analysis.Layouts.Of(f.Message.Sig).Fields.ToArray());
        yield return ("layout data size", f => f.Analysis.Layouts.Of(f.Message.Sig).DataSize = 8);
        yield return ("ABI record identity", f => f.Lifted.Abi.Params[0] = f.Lifted.Abi.Params[0] with { });
        yield return ("ABI flag", f => f.Lifted.Abi.UsesFullySharedRuntime = true);
        yield return ("caller parameter declaration", f => f.Caller.Parameters[0].Type = f.Long);
        yield return ("caller metadata flags", f => f.Caller.Flags ^= MethodDef.Static);
        yield return ("argument view", f => f.Argument.Type = f.Object.Sig);
        yield return ("argument index", f => f.Argument.Index = -1);
        yield return ("source parameter node", f => f.Source.Type = VT.I32);
        yield return ("operation inputs", f => f.Operation.In = f.Operation.In.ToArray());
        yield return ("CFG epoch", f => f.Function.Blocks[0].Preds.Add(f.Function.Blocks[0]));
        yield return ("original native bytes", f => f.Image.Word(0x1010, 0xD503201Fu));
    }

    internal static IEnumerable<HExpr> Expressions(HMethod body) => body.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } value } => Walk(value), HBranch branch => Walk(branch.Condition), _ => [],
    });
    internal static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HField { Object: { } owner } => [owner], HConv c => [c.Operand], HUnary u => [u.Operand],
            HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right],
            HSelect s => [s.Condition, s.WhenTrue, s.WhenFalse], HOpaque o => o.Operands,
            HCall c => c.This is { } owner ? new[] { owner }.Concat(c.Arguments) : c.Arguments, _ => [],
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}
