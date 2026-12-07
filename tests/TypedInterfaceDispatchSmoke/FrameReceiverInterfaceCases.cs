using System.Collections.Concurrent;
using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static partial class FrameReceiverInterfaceCases
{
    private sealed record Case(Fixture F, Node Receiver, Node Address, Node? Mutation,
        TypeSig FrameType, TypeSig InterfaceType, TypeDef Frame, FieldDef? Nested);

    internal static void Run()
    {
        int before = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (nested, mutate) in new[] { (false, false), (true, false), (true, true) })
        {
            Case c = Create(nested, mutate); var (builder, original) = Build(c);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 &&
                Program.Expressions(original).OfType<HCall>().Count(x => ReferenceEquals(x.Method, c.F.Invoke)) == 1,
                "closed frame field receiver supplies an actual typed invocation");
            Program.Check(Fold(c, builder) == 1 && !c.Receiver.Dead && c.F.Start.Nodes.Contains(c.Receiver) &&
                (c.Mutation == null || c.F.Start.Nodes.IndexOf(c.Receiver) < c.F.Start.Nodes.IndexOf(c.Mutation)),
                "collapse retains the original receiver read before any frame mutation");
            DeadCode.Run(c.F.Function); HMethod body = c.F.Build();
            Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(body).OfType<HOpaque>().Any(),
                "whole frame receiver rebuild has no native gap: " + string.Join("; ", body.Problems));
            Program.Check(Program.Expressions(body).OfType<HField>().Count(x => ReferenceEquals(x.Field, c.F.PairFields[0])) == 1,
                "the original interface field is read once, not reread during dispatch");
            runtime += Runtime(c, body); positive++;
        }

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("different-closed-interface", c => Usage(c.F)[0x6000] = new MetadataUsage(UsageKind.TypeInfo, 2)
                { Type = c.F.Model.Sigs.GenericInst(c.F.Interface, [c.F.Payload.Sig]) }),
            ("foreign-owner-variable", c =>
            {
                var foreign = new GenericParam { Index = 9900, Position = 0, OwnerType = c.F.Host };
                c.F.PairFields[0].Type = c.F.Model.Sigs.GenericInst(c.F.Interface, [c.F.Model.Sigs.GenericParam(foreign)]);
            }),
            ("ordinary-object-is-not-frame", c => c.Receiver.In[0] = c.F.PayloadNode),
            ("native-offset-is-not-source-field", c => c.Receiver.In[0] =
                c.F.Insert(c.Receiver, Op.Add, VT.I64, c.Address, c.F.Constant(c.F.Start, 8))),
        })
        {
            Case c = Create(); mutate(c); var (builder, _) = Build(c); string ir = c.F.IrSnapshot();
            Program.Check(Fold(c, builder) == 0 && c.F.IrSnapshot() == ir, name + ": no graph mutation"); negative++;
        }

        foreach (string name in new[] { "field-offset", "sibling-offset", "sibling-type", "sibling-attributes",
            "field-set", "packing", "layout-size", "generic-owner", "closed-owner-arguments",
            "snapshot-address-escape", "snapshot-reassignment", "unbound-frame-root", "frame-conflict",
            "hidden-cache-address", "native-address" })
        {
            Case c = Create(nested: true); var (builder, body) = Build(c);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, name + ": starts with a real source witness");
            Stale(c, builder, body, name);
            string ir = c.F.IrSnapshot();
            Program.Check(Fold(c, builder) == 0 && c.F.IrSnapshot() == ir,
                name + ": stale frame source cannot authorize search removal"); negative++;
        }

        foreach (string pass in new[] { "floating", "integer", "stack" })
        {
            Case c = Create(); Physical(c); var (builder, _) = Build(c);
            Program.Check(builder.TypedInterfaceFloatingSnapshots.Count == 1 &&
                builder.TypedInterfaceIntegerSnapshots.Count == 1 && builder.TypedInterfaceStackSnapshots.Count == 1,
                pass + ": a successful frame-sourced invocation produces ordinary exact ABI witnesses");
            Program.Check(Trim(c, builder, pass) > 0, pass + ": unchanged frame source permits pure unused snapshot removal");
            foreach (string stale in new[] { "snapshot-reassignment", "closed-owner-arguments", "frame-conflict" })
            {
                c = Create(); Physical(c); var rebuilt = Build(c); builder = rebuilt.Builder;
                Program.Check(builder.TypedInterfaceFloatingSnapshots.Count == 1 &&
                    builder.TypedInterfaceIntegerSnapshots.Count == 1 && builder.TypedInterfaceStackSnapshots.Count == 1,
                    pass + "/" + stale + ": starts with actual source-bound ABI witnesses");
                Stale(c, builder, rebuilt.Body, stale); string ir = c.F.IrSnapshot();
                Program.Check(Trim(c, builder, pass) == 0 && c.F.IrSnapshot() == ir,
                    pass + "/" + stale + ": source freshness also guards snapshot trimming"); negative++;
            }
        }
        RunCopiedPhiCases();
        RunPostRebuildInterfaceCases();
        Console.WriteLine($"FRAME_INTERFACE_RECEIVER_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - before}; actual_game_hits_not_claimed");
    }

    private sealed record CopiedCase(Case Original, Node Phi, Node Reload, Node Copy,
        Node DestinationAddress, Block Prefix, Block ReloadBlock);

    private static CopiedCase CreateCopiedPhi(bool reverse = false, int stackBias = 0, NativeImage? image = null)
    {
        Case original = Create(nested: true, image: image);
        Fixture f = original.F;
        original.Address.In[1].Imm += stackBias;
        f.Pair.Namespace = "Cysharp.Threading.Tasks";
        f.Pair.Name = "UniTask`1";
        f.PairFields[0].Name = "source";
        Node sp = f.Function.Params[f.Function.Regs.StackPointer];
        Node offset = f.Insert(original.Receiver, Op.Const, VT.I64); offset.Imm = -64 + stackBias;
        Node destination = f.Insert(original.Receiver, Op.Add, VT.I64, sp, offset);
        Node initialize = f.Insert(original.Receiver, Op.Call, VT.None, destination, f.Function.Params[3]);
        initialize.Aux = new CallInfo { Target = Fixture.StageAddress,
            Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Node copy = f.Insert(f.Klass, Op.Store, VT.None, destination, original.Receiver);

        var prefix = new Block { Start = 0xF000, End = 0xF100, Scope = f.Start.Scope };
        var direct = new Block { Start = 0xF100, End = 0xF200, Scope = f.Start.Scope };
        var reloadBlock = new Block { Start = 0xF200, End = 0xF300, Scope = f.Start.Scope };
        Node[] preparation = f.Start.Nodes.Take(f.Start.Nodes.IndexOf(f.Klass)).ToArray();
        foreach (Node node in preparation)
        {
            f.Start.Nodes.Remove(node);
            node.Block = prefix; node.Addr = prefix.Start + (ulong)(4 * prefix.Nodes.Count);
            prefix.Nodes.Add(node);
        }
        Node condition = f.Add(prefix, Op.CmpNe, VT.I1, f.Function.Params[1], f.Constant(prefix, 0));
        f.Add(prefix, Op.Branch, VT.None, condition);
        prefix.Succs.Add(direct); direct.Preds.Add(prefix);
        prefix.Succs.Add(reloadBlock); reloadBlock.Preds.Add(prefix);
        f.Add(direct, Op.Jump, VT.None);
        Node reload = f.Add(reloadBlock, Op.Load, VT.I64, destination);
        f.Add(reloadBlock, Op.Jump, VT.None);
        direct.Succs.Add(f.Start); reloadBlock.Succs.Add(f.Start);
        f.Start.Preds.AddRange(reverse ? [reloadBlock, direct] : [direct, reloadBlock]);
        Node phi = f.Function.NewNode(Op.Phi, VT.I64, f.Start,
            reverse ? [reload, original.Receiver] : [original.Receiver, reload]);
        f.Start.Phis.Add(phi);
        f.Klass.In[0] = phi; f.Lookup.In[0] = phi; f.Dispatch.In[1] = phi;
        f.Function.Blocks.InsertRange(0, [prefix, direct, reloadBlock]);
        f.Function.Address = prefix.Start;
        for (int i = 0; i < f.Function.Blocks.Count; i++) f.Function.Blocks[i].Id = i;
        return new(original with { Mutation = initialize }, phi, reload, copy, destination, prefix, reloadBlock);
    }

    private static void RunCopiedPhiCases()
    {
        int before = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (bool reverse in new[] { false, true })
        foreach (int stackBias in new[] { 0, -64 })
        {
            CopiedCase c = CreateCopiedPhi(reverse, stackBias);
            var copyDiagnostics = new List<string>();
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = (_, _) => true;
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = line =>
            {
                using var value = System.Text.Json.JsonDocument.Parse(line);
                copyDiagnostics.Add(value.RootElement.GetProperty("phase").GetString() + ":" +
                    value.RootElement.GetProperty("gate").GetString());
            };
            HirBuilder builder; HMethod body;
            try { (builder, body) = Build(c.Original); }
            finally
            {
                InterfaceSearchCollapseDiagnostic.DiagnosticSink = null;
                InterfaceSearchCollapseDiagnostic.DiagnosticSelection = null;
            }
            if (builder.TypedInterfaceSearchCollapses.Count != 1)
            {
                Console.WriteLine("COPIED_RECEIVER_GATES " + string.Join(" | ", copyDiagnostics));
                Console.WriteLine("COPIED_RECEIVER_FAILURE_HIR\n" + HirPrinter.Print(body));
                Console.WriteLine("COPIED_RECEIVER_FAILURE_IR " + c.Original.F.IrSnapshot());
                var search = RetainedInterfaceSearchProof.Find(c.Original.F.Dispatch,
                    c.Original.F.Analysis.Klass, c.Original.F.Analysis.Helpers.KindAt);
                Console.WriteLine("COPIED_RECEIVER_SEARCH_MATCH " + (search != null));
                if (search != null)
                {
                    object?[] inputs = [c.Phi, search, null, null];
                    object? captured = typeof(HirBuilder).GetMethod("CaptureCopiedInterfaceFieldPhi", Fixture.Private)!
                        .Invoke(builder, inputs);
                    Console.WriteLine("COPIED_RECEIVER_POST_BUILD_CAPTURE " + captured);
                }
            }
            Program.Check(c.Phi.Block!.Phis.Contains(c.Phi) && !c.Phi.Block.Nodes.Contains(c.Phi) &&
                builder.TypedInterfaceSearchCollapses.Count == 1,
                "copied UniTask receiver in the real Phi list retains its full successful invocation witness");
            var blocks = (Dictionary<Block, HBlock>)typeof(HirBuilder).GetField("_hblock", Fixture.Private)!.GetValue(builder)!;
            blocks[c.Original.F.Join].Statements.Insert(0, new HEval(new HConst(7L, c.Original.F.Long)));
            Program.Check(Fold(c.Original, builder) == 1 && !c.Copy.Dead && !c.Reload.Dead &&
                c.Prefix.Nodes.Contains(c.Copy) && c.ReloadBlock.Nodes.Contains(c.Reload),
                "normal HIR additions do not invalidate copied receiver proof; original copy and reload remain");
            DeadCode.Run(c.Original.F.Function);
            HMethod rebuilt = c.Original.F.Build();
            Program.Check(rebuilt.Problems.Count == 0 && rebuilt.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(rebuilt).OfType<HOpaque>().Any(),
                "both copied receiver paths rebuild without native gaps: " + string.Join("; ", rebuilt.Problems));
            runtime += Runtime(c.Original, rebuilt, copied: true);
            positive++;
        }
        foreach (var (name, change) in new (string, Action<CopiedCase>)[]
        {
            ("different-original-value", c => c.Copy.In[1] = c.Original.F.Function.Params[3]),
            ("different-native-reload-slot", c => c.Reload.In[0] = c.Original.Address),
            ("overwritten-destination", c => c.Original.F.Insert(c.Reload, Op.Store, VT.None,
                c.DestinationAddress, c.Original.F.Function.Params[3])),
            ("intervening-frame-call", c =>
            {
                Node call = c.Original.F.Insert(c.Reload, Op.Call, VT.None,
                    c.DestinationAddress, c.Original.F.Function.Params[3]);
                call.Aux = new CallInfo { Target = Fixture.StageAddress,
                    Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            }),
            ("wrong-predecessor-value", c => (c.Phi.In[0], c.Phi.In[1]) = (c.Phi.In[1], c.Phi.In[0])),
        })
        {
            CopiedCase c = CreateCopiedPhi(); change(c);
            var (builder, _) = Build(c.Original);
            string unchanged = c.Original.F.IrSnapshot();
            Program.Check(Fold(c.Original, builder) == 0 && c.Original.F.IrSnapshot() == unchanged,
                name + ": unequal or unproved receiver copy cannot authorize collapse");
            negative++;
        }
        foreach (string name in new[] { "phi-storage", "phi-input", "native-copy", "field-offset",
            "source-reassignment", "hir-destination-overwrite", "hir-copy-value",
            "coalesced-load-value", "coalesced-load-target", "coalesced-new-native-use" })
        {
            CopiedCase c = CreateCopiedPhi(); var (builder, body) = Build(c.Original);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                name + ": begins with an actual successful copied receiver proof");
            var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(builder)!;
            var blocks = (Dictionary<Block, HBlock>)typeof(HirBuilder).GetField("_hblock", Fixture.Private)!.GetValue(builder)!;
            HLocal source = (HLocal)((SVal)semantics[c.Original.Receiver]).Expr;
            HAssign copied = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Single(a =>
                a.Address == c.Copy.Addr && a.Target is HField field &&
                ReferenceEquals(field.Field, c.Original.F.PairFields[0]) &&
                a.Value is HLocal value && ReferenceEquals(value.Variable, source.Variable));
            switch (name)
            {
                case "phi-storage":
                    c.Phi.Block!.Phis.Remove(c.Phi); c.Phi.Block.Nodes.Add(c.Phi); break;
                case "phi-input":
                    (c.Phi.In[0], c.Phi.In[1]) = (c.Phi.In[1], c.Phi.In[0]); break;
                case "native-copy": c.Copy.In[1] = c.Original.F.Function.Params[3]; break;
                case "field-offset": c.Original.F.PairFields[0].Offset += 8; break;
                case "source-reassignment":
                    blocks[c.Prefix].Statements.Add(new HAssign(new HLocal(source.Variable) { Type = source.Type },
                        new HConst(null, source.Type))); break;
                case "hir-destination-overwrite":
                    blocks[c.Prefix].Statements.Insert(blocks[c.Prefix].Statements.IndexOf(copied) + 1,
                        new HAssign(copied.Target, new HConst(null, copied.Target.Type))); break;
                case "hir-copy-value": copied.Value = new HConst(null, copied.Value.Type); break;
                case "coalesced-load-value":
                case "coalesced-load-target":
                    HAssign retained = blocks[c.ReloadBlock].Statements.OfType<HAssign>()
                        .Single(a => a.Address == c.Reload.Addr);
                    if (name == "coalesced-load-value") retained.Value = new HConst(null, retained.Value.Type);
                    else retained.Target = new HLocal(source.Variable) { Type = source.Type };
                    break;
                case "coalesced-new-native-use":
                    Node zero = c.Original.F.Constant(c.ReloadBlock, 0);
                    c.Original.F.Insert(c.ReloadBlock.Terminator!, Op.Add, VT.I64, c.Reload, zero);
                    break;
            }
            string unchanged = c.Original.F.IrSnapshot();
            Program.Check(Fold(c.Original, builder) == 0 && c.Original.F.IrSnapshot() == unchanged,
                name + ": stale source, native copy or frame metadata cannot reuse its prior witness");
            negative++;
        }
        negative += CopiedCurrentDiagnosticCases();
        CopiedFieldTypeDiagnosticCases();
        Console.WriteLine($"COPIED_FRAME_INTERFACE_RECEIVER_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - before}; actual_game_hits_not_claimed");
    }

    private static int CopiedCurrentDiagnosticCases()
    {
        int cases = 0;
        foreach (bool reverse in new[] { false, true })
        {
            CopiedCase c = CreateCopiedPhi(reverse);
            Node branch = AddPreservedClassFlag(c);
            string native = c.Original.F.IrSnapshot();
            var observed = ObserveCopiedBuild(c, enabled: true, throwing: false);
            Program.Check(observed.Builder.TypedInterfaceSearchCollapses.Count == 0 &&
                c.Original.F.IrSnapshot() == native && Fold(c.Original, observed.Builder) == 0,
                "preserved class metadata flag remains an unproved branch; passive observation never grants a receiver witness");
            bool actual = observed.Lines.Any(line =>
            {
                using var json = System.Text.Json.JsonDocument.Parse(line);
                var value = json.RootElement;
                if (value.GetProperty("phase").GetString() != "copied-frame-receiver-current" ||
                    value.GetProperty("gate").GetString() != "hir-intervening-expression") return false;
                var site = value.GetProperty("copied_receiver");
                return value.GetProperty("call_pc").GetString() == $"0x{c.Original.F.Dispatch.Addr:X}" &&
                    site.GetProperty("source_id").GetInt32() == c.Original.Receiver.Id &&
                    site.GetProperty("reload_id").GetInt32() == c.Reload.Id &&
                    site.GetProperty("hir_pc").GetString() == $"0x{branch.Addr:X}" &&
                    site.GetProperty("statement_kind").GetString() == nameof(HBranch) &&
                    site.GetProperty("expression_kind").GetString() == nameof(HOpaque) &&
                    site.GetProperty("opaque_kind").GetString() == "undefined";
            });
            Program.Check(actual,
                "fresh-copy subgate identifies the attempted source/reload direction and original class-flag branch PC");
            cases++;
        }
        foreach (bool throwing in new[] { false, true })
        {
            CopiedCase c = CreateCopiedPhi();
            AddPreservedClassFlag(c);
            string native = c.Original.F.IrSnapshot();
            int failures = InterfaceSearchCollapseDiagnostic.DiagnosticFailures;
            var observed = ObserveCopiedBuild(c, enabled: throwing, throwing: throwing);
            Program.Check(observed.Builder.TypedInterfaceSearchCollapses.Count == 0 &&
                c.Original.F.IrSnapshot() == native && observed.Lines.Count == 0 &&
                (throwing ? InterfaceSearchCollapseDiagnostic.DiagnosticFailures > failures :
                    InterfaceSearchCollapseDiagnostic.DiagnosticFailures == failures),
                throwing ? "a throwing passive collector cannot turn the class-flag refusal into acceptance" :
                    "a disabled passive selector leaves the exact class-flag refusal and graph unchanged");
            cases++;
        }
        return cases;
    }

    private static Node AddPreservedClassFlag(CopiedCase c)
    {
        Fixture f = c.Original.F;
        // This is the saved post-normalization native chain: the known class-init
        // helper has already gone, but method->klass byte flag #309 still controls
        // direct versus reloaded receiver. Do not replace it with an arbitrary bool.
        Usage(f)[0x6400] = new MetadataUsage(UsageKind.MethodDef, f.Stage.Index) { Method = f.Stage };
        Node branch = c.Prefix.Terminator!;
        Node method = f.Insert(branch, Op.SlotValue, VT.I64); method.Imm = 0x6400;
        Node klassAt = f.Insert(branch, Op.Const, VT.I64); klassAt.Imm = 32;
        Node klassAddress = f.Insert(branch, Op.Add, VT.I64, method, klassAt);
        Node klass = f.Insert(branch, Op.Load, VT.I64, klassAddress);
        Node flagAt = f.Insert(branch, Op.Const, VT.I64); flagAt.Imm = 309;
        Node flagAddress = f.Insert(branch, Op.Add, VT.I64, klass, flagAt);
        Node flag = f.Insert(branch, Op.Load, VT.I8, flagAddress);
        Node value = f.Insert(branch, Op.ZExt, VT.I32, flag);
        Node mask = f.Insert(branch, Op.Const, VT.I32); mask.Imm = 1;
        Node bit = f.Insert(branch, Op.And, VT.I32, value, mask);
        Node zero = f.Insert(branch, Op.Const, VT.I32);
        branch.In = [f.Insert(branch, Op.CmpNe, VT.I1, bit, zero)];
        for (int i = 0; i < c.Prefix.Nodes.Count; i++) c.Prefix.Nodes[i].Addr = c.Prefix.Start + (ulong)(4 * i);
        return branch;
    }

    private static (HirBuilder Builder, List<string> Lines) ObserveCopiedBuild(CopiedCase c, bool enabled, bool throwing)
    {
        Action<string>? oldSink = InterfaceSearchCollapseDiagnostic.DiagnosticSink;
        Func<ulong, ulong, bool>? oldSelection = InterfaceSearchCollapseDiagnostic.DiagnosticSelection;
        var lines = new List<string>();
        var forward = new Dictionary<(ulong, ulong), bool>();
        try
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = (function, pc) =>
            {
                bool prior = oldSink != null && oldSelection?.Invoke(function, pc) == true;
                forward[(function, pc)] = prior;
                return prior || enabled && function == c.Original.F.Function.Address &&
                    pc == c.Original.F.Dispatch.Addr;
            };
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = text =>
            {
                using var json = System.Text.Json.JsonDocument.Parse(text);
                var value = json.RootElement;
                ulong function = Convert.ToUInt64(value.GetProperty("function").GetString()![2..], 16);
                ulong pc = Convert.ToUInt64(value.GetProperty("call_pc").GetString()![2..], 16);
                if (enabled && function == c.Original.F.Function.Address && pc == c.Original.F.Dispatch.Addr)
                {
                    if (throwing) throw new InvalidOperationException("passive-copy-collector-sentinel");
                    lines.Add(text);
                }
                if (forward.TryGetValue((function, pc), out bool prior) && prior) oldSink!(text);
            };
            return (Build(c.Original).Builder, lines);
        }
        finally
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = oldSink;
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = oldSelection;
        }
    }

    private static GenericParam Parameter(TypeDef owner) => new()
        { Index = 2000 + owner.Index, Position = 0, Name = "T", OwnerType = owner };
    private static ConcurrentDictionary<ulong, MetadataUsage?> Usage(Fixture f) =>
        (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;

    private static Case Create(bool nested = false, bool mutate = false, NativeImage? image = null)
    {
        var f = new Fixture(Result.Scalar, image: image);
        f.Interface.GenericParameters = [Parameter(f.Interface)];
        TypeSig iface = f.Model.Sigs.GenericInst(f.Interface, [f.Long]);
        Usage(f)[0x6000] = new MetadataUsage(UsageKind.TypeInfo, 2) { Type = iface };
        f.Caller.Parameters[0].Type = iface;
        f.Caller.Parameters = [.. f.Caller.Parameters, new ParamDef { Position = 3, Name = "replacement", Type = iface }];
        Node replacement = f.Function.NewNode(Op.Param, VT.I64, null); replacement.Imm = 3;
        f.Function.Params[3] = replacement;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        f.Pair.GenericParameters = [Parameter(f.Pair)];
        f.PairFields[0].Type = f.Model.Sigs.GenericInst(f.Interface, [f.Model.Sigs.GenericParam(f.Pair.GenericParameters[0])]);
        TypeDef frame = f.Pair; FieldDef? inner = null;
        if (nested)
        {
            frame = new TypeDef { Index = f.Model.Types.Length, Assembly = f.Host.Assembly, Namespace = "Fixture",
                Name = "FrameWrapper`1", Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed,
                IsValueType = true, Sizes = new RawTypeSizes(32, 16, 0, 0) };
            frame.GenericParameters = [Parameter(frame)]; frame.Sig = f.Model.Sigs.TypeDef(frame);
            inner = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = frame, Name = "Frame",
                Type = f.Model.Sigs.GenericInst(f.Pair, [f.Model.Sigs.GenericParam(frame.GenericParameters[0])]),
                Offset = 16, Attrs = 6 };
            frame.Fields = [inner]; frame.Assembly.Types.Add(frame);
            f.Model.Types = [.. f.Model.Types, frame]; f.Model.Fields = [.. f.Model.Fields, inner];
        }
        TypeSig frameType = f.Model.Sigs.GenericInst(frame, [f.Long]);
        f.Stage.Parameters = [new ParamDef { Position = 0, Name = "frame", Type = f.Model.Sigs.ByRef(frameType) },
            new ParamDef { Position = 1, Name = "receiver", Type = iface }];
        Node stage = f.Argument.In[0];
        Node sp = f.Function.NewNode(Op.Param, VT.I64, null); sp.Imm = f.Function.Regs.StackPointer;
        f.Function.Params[f.Function.Regs.StackPointer] = sp;
        Node offset = f.Insert(stage, Op.Const, VT.I64); offset.Imm = -32;
        Node address = f.Insert(stage, Op.Add, VT.I64, sp, offset);
        stage.In = [address, f.ReceiverNode];
        stage.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Node receiver = f.Insert(f.Klass, Op.Load, VT.I64, address);
        f.Klass.In[0] = receiver; f.Lookup.In[0] = receiver; f.Dispatch.In[1] = receiver;
        Node? mutation = null;
        if (mutate)
        {
            mutation = f.Insert(f.Klass, Op.Call, VT.None, address, replacement);
            mutation.Aux = new CallInfo { Target = Fixture.StageAddress,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        }
        return new(f, receiver, address, mutation, frameType, iface, frame, inner);
    }

    private static (HirBuilder Builder, HMethod Body) Build(Case c)
    {
        var builder = new HirBuilder(c.F.Analysis, new LiftedMethod { Method = c.F.Caller, Function = c.F.Function,
            Abi = c.F.Analysis.Abi.For(c.F.Caller, [], []), Normalization = new NormalizeResult() });
        return (builder, builder.Build());
    }
    private static int Fold(Case c, HirBuilder builder) => TypedInterfaceSearchCollapse.Fold(
        c.F.Function, builder.TypedInterfaceSearchCollapses, c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt);
    private static int Trim(Case c, HirBuilder builder, string pass) => pass switch
    {
        "floating" => TypedInterfaceFloatingSnapshot.Trim(c.F.Function, builder.TypedInterfaceFloatingSnapshots),
        "integer" => TypedInterfaceIntegerSnapshot.Trim(c.F.Function, builder.TypedInterfaceIntegerSnapshots),
        _ => TypedInterfaceStackSnapshot.Trim(c.F.Function, builder.TypedInterfaceStackSnapshots)
    };

    private static void Stale(Case c, HirBuilder builder, HMethod body, string name)
    {
        var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(builder)!;
        HLocal snapshot = ((SVal)semantics[c.Receiver]).Expr as HLocal ?? throw new InvalidOperationException("captured receiver missing");
        HAssign write = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Single(a =>
            a.Target is HLocal local && ReferenceEquals(local.Variable, snapshot.Variable));
        switch (name)
        {
            case "field-offset": c.F.PairFields[0].Offset += 8; break;
            case "sibling-offset": c.F.PairFields[1].Offset = 16; break;
            case "sibling-type": c.F.PairFields[1].Type = c.F.Payload.Sig; break;
            case "sibling-attributes": c.F.PairFields[1].Attrs ^= 0x10; break;
            case "field-set": c.F.Pair.Fields = [c.F.PairFields[0]]; break;
            case "packing": c.Frame.PackingSize = 1; c.Frame.PackingSizeIsDefault = false; break;
            case "layout-size": c.Frame.Sizes = new RawTypeSizes(40, 24, 0, 0); break;
            case "generic-owner": c.F.Pair.GenericParameters[0].OwnerType = c.F.Host; break;
            case "closed-owner-arguments": ((GenericInstSig)c.FrameType).Arguments[0] = c.F.Payload.Sig; break;
            case "snapshot-address-escape": snapshot.Variable.AddressTaken = true; break;
            case "snapshot-reassignment":
                body.Blocks.Single(b => b.Statements.Contains(write)).Statements.Insert(0,
                    new HAssign(new HLocal(snapshot.Variable) { Type = snapshot.Type }, new HConst(null, snapshot.Type)));
                break;
            case "unbound-frame-root":
                HField leaf = (HField)write.Value;
                while (leaf.Object is HField inner) leaf = inner;
                leaf.Object = new HLocal(new HVar { Type = c.FrameType }) { Type = c.FrameType };
                break;
            case "frame-conflict": builder.FrameConflicts.Add(-32); break;
            case "hidden-cache-address":
                var cache = new HField { Field = c.F.PairFields[0], Type = snapshot.Type,
                    Object = new HAddressOf(snapshot) { Type = c.F.Model.Sigs.ByRef(snapshot.Type!) } };
                body.Blocks.Single(b => b.Statements.Contains(write)).Statements.Insert(0,
                    new HEval(new HCachedDelegate(cache, new HNewObject { Constructor = c.F.Stage,
                        Type = c.F.Payload.Sig }) { Type = c.F.Payload.Sig }));
                break;
            case "native-address": c.Receiver.In[0] = c.F.PayloadNode; break;
            default: throw new InvalidOperationException(name);
        }
    }

    private static void Physical(Case c)
    {
        Fixture f = c.F; Node[] old = f.Dispatch.In;
        Node[] floating = Enumerable.Range(0, 16).Select(_ => f.Insert(f.Dispatch, Op.Undef, VT.I32)).ToArray();
        f.Dispatch.In = [old[0], old[1], old[2], old[3], old[4], old[5], old[5], old[5], old[5], old[5], .. floating];
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        slots.AddRange(Enumerable.Range(0, 16).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2)));
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
        Node sp = f.Function.Params[f.Function.Regs.StackPointer];
        Node offset = f.Insert(f.Dispatch, Op.Const, VT.I64); offset.Imm = 0;
        Node address = f.Insert(f.Dispatch, Op.Add, VT.I64, sp, offset);
        Node load = f.Insert(f.Dispatch, Op.Load, VT.I64, address);
        offset.Addr = address.Addr = load.Addr = f.Dispatch.Addr;
        f.Dispatch.In = [.. f.Dispatch.In, load]; slots.Add(new(ArgSlotKind.Stack, 0));
        ((CallInfo)f.Dispatch.Aux).SpeculativeStackInputs = new() { [load] = (0, address) };
    }

    private static int Runtime(Case c, HMethod body, bool copied = false)
    {
        Fixture f = c.F;
        string name = "FrameReceiver_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(FrameOwnerRuntimeFixtures.IReceiver<>).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "FrameHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(FrameOwnerRuntimeFixtures.IReceiver<long>))));
        method.Parameters.Add(new ParameterDefinition("unused", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(RuntimeFixtures.Payload))));
        method.Parameters.Add(new ParameterDefinition("replacement", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(FrameOwnerRuntimeFixtures.IReceiver<long>))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType("FrameOwnerRuntimeFixtures.IReceiver`1");
        TypeDefinition concrete = fixtures.MainModule.GetType("FrameOwnerRuntimeFixtures.FirstReceiver");
        TypeDefinition frame = fixtures.MainModule.GetType("FrameOwnerRuntimeFixtures.Frame`1");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Pair, frame);
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload"));
        fields.Add(f.PairFields[0], frame.Fields.Single(x => x.Name == "Source"));
        fields.Add(f.PairFields[1], frame.Fields.Single(x => x.Name == "Unused"));
        if (c.Nested != null)
        {
            TypeDefinition wrapper = fixtures.MainModule.GetType("FrameOwnerRuntimeFixtures.Wrapper`1");
            types.Add(c.Frame, wrapper); fields.Add(c.Nested, wrapper.Fields.Single(x => x.Name == "Frame"));
        }
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(x => x.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(x => x.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("FrameOwnerRuntimeFixtures.Probe").Methods.Single(x =>
            x.Name == (c.Nested == null ? "Stage" : "StageWrapped")));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null && method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt) == 1 &&
            method.Body.Instructions.Count(i => i.Operand is FieldReference field && field.Name == "Source") == (copied ? 3 : 1) &&
            !method.Body.Instructions.Any(i => i.Operand is MethodReference called && called.DeclaringType.Name == "__Rewind"),
            "actual whole generic frame body emits one captured source load and one callvirt: " + error);
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.FrameHost", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        var replacement = new FrameOwnerRuntimeFixtures.SecondReceiver();
        string[] prefix = c.Mutation == null ? ["Stage"] : ["Stage", "Mutate"];
        foreach (long number in new[] { -7L, 19L })
        foreach (long route in copied ? new[] { 0L, 1L } : new[] { 0L })
        foreach (var (receiver, multiplier, marker) in new (FrameOwnerRuntimeFixtures.IReceiver<long>, int, string)[]
        {
            (new FrameOwnerRuntimeFixtures.FirstReceiver(), 3, "First"),
            (new FrameOwnerRuntimeFixtures.SecondReceiver(), 5, "Second")
        })
        {
            FrameOwnerRuntimeFixtures.Probe.Reset(number);
            long actual = (long)probe.Invoke(null, [receiver, route, payload, replacement])!;
            Program.Check(actual == number * multiplier + 7 && ReferenceEquals(FrameOwnerRuntimeFixtures.Probe.Receiver, receiver) &&
                FrameOwnerRuntimeFixtures.Probe.Events.SequenceEqual(prefix.Append(marker + ":" + number)),
                "dynamic call uses the captured original receiver after any alias mutation of its frame");
        }
        Exception Failure(object? receiver)
        {
            try { probe.Invoke(null, [receiver, 0L, payload, replacement]); }
            catch (TargetInvocationException exception) when (exception.InnerException != null) { return exception.InnerException; }
            throw new InvalidOperationException("expected original frame receiver exception");
        }
        var first = new FrameOwnerRuntimeFixtures.FirstReceiver();
        var stageFailure = new InvalidOperationException("stage");
        FrameOwnerRuntimeFixtures.Probe.Reset(-7); FrameOwnerRuntimeFixtures.Probe.StageFailure = stageFailure;
        FrameOwnerRuntimeFixtures.Probe.ThrowOnStage = 1;
        Program.Check(ReferenceEquals(Failure(first), stageFailure) &&
            FrameOwnerRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage" }), "source producer failure precedes the captured read");
        int count = copied ? 11 : 7;
        if (c.Mutation != null)
        {
            FrameOwnerRuntimeFixtures.Probe.Reset(-7); FrameOwnerRuntimeFixtures.Probe.StageFailure = stageFailure;
            FrameOwnerRuntimeFixtures.Probe.ThrowOnStage = 2;
            Program.Check(ReferenceEquals(Failure(first), stageFailure) &&
                FrameOwnerRuntimeFixtures.Probe.Events.SequenceEqual(prefix), "alias call failure remains before dispatch");
            count++;
        }
        var dispatchFailure = new InvalidOperationException("dispatch");
        FrameOwnerRuntimeFixtures.Probe.Reset(-7); FrameOwnerRuntimeFixtures.Probe.InvokeFailure = dispatchFailure;
        Program.Check(ReferenceEquals(Failure(first), dispatchFailure) &&
            FrameOwnerRuntimeFixtures.Probe.Events.SequenceEqual(prefix.Append("First:-7")), "original dispatch exception is retained");
        FrameOwnerRuntimeFixtures.Probe.Reset(-7);
        Program.Check(Failure(null) is NullReferenceException && FrameOwnerRuntimeFixtures.Probe.Events.SequenceEqual(prefix),
            "a captured null remains null even after the frame is overwritten with a nonnull receiver");
        FrameOwnerRuntimeFixtures.Probe.Reset(0);
        return count;
    }
}

namespace FrameOwnerRuntimeFixtures
{
    public interface IReceiver<T> { long Invoke(long number, RuntimeFixtures.Payload payload); }
    public struct Frame<T> { public IReceiver<T>? Source; public long Unused; }
    public struct Wrapper<T> { public Frame<T> Frame; }
    public sealed class FirstReceiver : IReceiver<long>
    {
        public long Invoke(long number, RuntimeFixtures.Payload payload) => Probe.Invoke(this, number, payload, 3, "First");
    }
    public sealed class SecondReceiver : IReceiver<long>
    {
        public long Invoke(long number, RuntimeFixtures.Payload payload) => Probe.Invoke(this, number, payload, 5, "Second");
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static long Number;
        public static int Stages, ThrowOnStage;
        public static Exception? StageFailure, InvokeFailure;
        public static object? Receiver;
        public static void Reset(long number)
        { Number = number; Stages = ThrowOnStage = 0; StageFailure = InvokeFailure = null; Receiver = null; Events.Clear(); }
        public static long Stage(ref Frame<long> frame, IReceiver<long>? receiver)
        {
            Stages++; Events.Add(Stages == 1 ? "Stage" : "Mutate");
            if (Stages == ThrowOnStage && StageFailure != null) throw StageFailure;
            frame.Source = receiver; frame.Unused = 99; return Number;
        }
        public static long StageWrapped(ref Wrapper<long> frame, IReceiver<long>? receiver) => Stage(ref frame.Frame, receiver);
        public static long Invoke(object receiver, long number, RuntimeFixtures.Payload payload, int multiplier, string marker)
        {
            Events.Add(marker + ":" + number); Receiver = receiver;
            if (InvokeFailure != null) throw InvokeFailure;
            return number * multiplier + payload.Value;
        }
    }
}
