using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

internal static class ArrayElementReceiverInterfaceCases
{
    internal const ulong AllocationAddress = 0x8100, RewriteAddress = 0x8200, ArrayKlassSlot = 0x6100;
    internal sealed record Case(Fixture F, TypeSig Interface, TypeSig ElementType, SzArraySig ArrayType,
        TypeDef? Inherited, MethodDef Rewrite, Node Array, Node Allocation, Node ArrayKlass, Node Index,
        Node Scaled, Node Address, Node Receiver, Node? Mutation, bool Narrow, bool Mutate);
    private static ConcurrentDictionary<ulong, MetadataUsage?> Usage(Fixture f) =>
        (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
    private static GenericParam Parameter(TypeDef owner) => new()
        { Index = 6000 + owner.Index, Position = 0, Name = "T", OwnerType = owner };

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (narrow, inherited, mutate) in new[]
            { (false, false, false), (true, false, false), (false, true, true), (true, false, true) })
        {
            Case c = Create(narrow, inherited, mutate); var (builder, before) = Build(c);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                "array field receiver starts with one exact closed interface invocation: " + string.Join("; ", before.Problems));
            Program.Check(Fold(c, builder) == 1 && !c.Receiver.Dead && !c.Array.Dead &&
                c.F.Start.Nodes.Contains(c.Receiver) && c.F.Start.Nodes.Contains(c.Allocation),
                "array allocation, index and original field read survive whole lookup collapse");
            DeadCode.Run(c.F.Function); HMethod after = c.F.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "whole rebuilt array receiver method has no native gap: " + string.Join("; ", after.Problems));
            Program.Check(Program.Expressions(after).OfType<HCall>().Count(call => ReferenceEquals(call.Method, c.F.Invoke)) == 1 &&
                Program.Expressions(after).OfType<HCall>().Count(call => ReferenceEquals(call.Method, c.Rewrite)) == (mutate ? 1 : 0),
                "one original dynamic call and any original alias overwrite remain");
            runtime += ArrayElementReceiverRuntime.Verify(c, after); positive++;
        }
        foreach (string name in new[] { "stride", "header-offset", "foreign-variable", "foreign-array-klass",
            "wrong-searched-interface", "unknown-allocation-helper", "index-sign", "uncaptured-index" })
        {
            Case c = Create(narrow: true); Fixture f = c.F;
            switch (name)
            {
                case "stride": c.Scaled.In[1].Imm = 3; break;
                case "header-offset": c.Address.In[1].Imm = 40; break;
                case "foreign-variable": f.Pair.GenericParameters[0].OwnerType = f.Host; break;
                case "foreign-array-klass":
                    Usage(f)[ArrayKlassSlot] = new MetadataUsage(UsageKind.TypeInfo, f.Pair.Index)
                        { Type = f.Model.Sigs.SzArray(f.Model.Sigs.GenericInst(f.Pair, [f.Payload.Sig])) };
                    break;
                case "wrong-searched-interface":
                    Usage(f)[0x6000] = new MetadataUsage(UsageKind.TypeInfo, f.Interface.Index)
                        { Type = f.Model.Sigs.GenericInst(f.Interface, [f.Payload.Sig]) };
                    break;
                case "unknown-allocation-helper":
                    f.Analysis.Helpers.Add(AllocationAddress, new HelperInfo(HelperKind.None, 2, false, true, "unknown"));
                    break;
                case "index-sign": c.Scaled.In[0].Op = Op.ZExt; break;
                case "uncaptured-index": c.Scaled.In[0] = f.Function.Params[1]; break;
            }
            string before = f.IrSnapshot(); var (builder, _) = Build(c);
            Program.Check(Fold(c, builder) == 0 && before == f.IrSnapshot(),
                name + ": unproved original array source is retained without rewriting native IR");
            negative++;
        }

        foreach (string name in new[] { "field-offset", "sibling-overlap", "sibling-type", "sibling-attributes",
            "field-set", "packing", "layout-size", "generic-owner", "closed-element-arguments", "field-owner-annotation",
            "receiver-address", "receiver-reassignment", "array-address", "array-reassignment", "array-creation-element",
            "array-creation-length", "array-creation-replaced", "element-array", "element-index", "index-type",
            "index-phi-binding", "index-semantic", "array-semantic", "allocator-helper", "allocator-class",
            "hidden-cache-address", "native-address", "native-index", "native-scope" })
        {
            Case c = Create(narrow: false); var (builder, body) = Build(c);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, name + ": bound before stale evidence");
            Stale(c, builder, body, name); string before = c.F.IrSnapshot();
            Program.Check(Fold(c, builder) == 0 && before == c.F.IrSnapshot(),
                name + ": stale array provenance cannot authorize search removal");
            negative++;
        }

        foreach (string pass in new[] { "floating", "integer", "stack" })
        {
            Case good = Create(); Physical(good); var (bound, _) = Build(good);
            Program.Check(Trim(good, bound, pass) > 0, pass + ": original source witness authorizes real snapshot trimming");
            foreach (string changed in new[] { "sibling-overlap", "array-creation-replaced", "index-semantic" })
            {
                Case c = Create(); Physical(c); var (builder, body) = Build(c);
                Stale(c, builder, body, changed); string before = c.F.IrSnapshot();
                Program.Check(Trim(c, builder, pass) == 0 && before == c.F.IrSnapshot(),
                    pass + "/" + changed + ": every trim rechecks the independent array source witness");
                negative++;
            }
        }
        Console.WriteLine($"ARRAY_ELEMENT_INTERFACE_RECEIVER_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Case Create(bool narrow = false, bool inherited = false, bool mutate = false)
    {
        var f = new Fixture(Result.Scalar);
        f.Interface.GenericParameters = [Parameter(f.Interface)];
        TypeSig iface = f.Model.Sigs.GenericInst(f.Interface, [f.Long]);
        f.Caller.Parameters[0].Type = iface;
        f.Caller.Parameters = [.. f.Caller.Parameters,
            new ParamDef { Position = 3, Name = "index", Type = f.Long },
            new ParamDef { Position = 4, Name = "replacement", Type = iface }];
        Node indexArgument = f.Function.NewNode(Op.Param, VT.I64, null); indexArgument.Imm = 3; f.Function.Params[3] = indexArgument;
        Node replacement = f.Function.NewNode(Op.Param, VT.I64, null); replacement.Imm = 4; f.Function.Params[4] = replacement;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        TypeDef? parent = null;
        if (inherited)
        {
            parent = new TypeDef { Index = f.Model.Types.Length, Namespace = "Fixture", Name = "IBase",
                Assembly = f.Host.Assembly, Flags = 1 | TypeDef.Interface | TypeDef.Abstract };
            parent.Sig = f.Model.Sigs.TypeDef(parent); parent.Methods = [f.Invoke];
            f.Invoke.DeclaringType = parent; f.Interface.Methods = []; f.Interface.Interfaces = [parent.Sig];
            f.Model.Types = [.. f.Model.Types, parent]; parent.Assembly.Types.Add(parent);
        }
        Usage(f)[0x6000] = new MetadataUsage(UsageKind.TypeInfo, parent?.Index ?? f.Interface.Index) { Type = parent?.Sig ?? iface };
        f.Pair.GenericParameters = [Parameter(f.Pair)];
        f.PairFields[0].Type = f.Model.Sigs.GenericParam(f.Pair.GenericParameters[0]);
        TypeSig element = f.Model.Sigs.GenericInst(f.Pair, [iface]);
        var arrayType = (SzArraySig)f.Model.Sigs.SzArray(element);
        Usage(f)[ArrayKlassSlot] = new MetadataUsage(UsageKind.TypeInfo, f.Pair.Index) { Type = arrayType };
        f.Analysis.Helpers.Add(AllocationAddress, new HelperInfo(HelperKind.SzArrayNew, 2, false, true, "proved array allocation")
            { ArrayLengthUInt32 = true, ArrayLengthNeedsRangeProof = true });
        var rewrite = new MethodDef { Index = f.Model.Methods.Length, Name = "Rewrite", DeclaringType = f.Host,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
            ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Address = RewriteAddress, Parameters =
            [new ParamDef { Position = 0, Name = "array", Type = arrayType },
             new ParamDef { Position = 1, Name = "index", Type = f.Long },
             new ParamDef { Position = 2, Name = "replacement", Type = iface }] };
        f.Model.Methods = [.. f.Model.Methods, rewrite]; f.Host.Methods = [f.Caller, f.Stage, rewrite];
        f.Model.MethodsByAddress[RewriteAddress] = [rewrite];

        // A real pre-search merge supplies the index. Both paths execute the same original
        // array read; the interface receiver itself never becomes a phi destination.
        var entry = new Block { Id = 6, Start = 0xF000, End = 0xF040 };
        var left = new Block { Id = 7, Start = 0xF040, End = 0xF080 };
        var right = new Block { Id = 8, Start = 0xF080, End = 0xF0C0 };
        f.Function.Blocks.InsertRange(0, [entry, left, right]); f.Function.Address = entry.Start;
        Node incoming = narrow ? f.Add(entry, Op.Trunc, VT.I32, indexArgument) : indexArgument;
        Node zero = f.Constant(entry, 0, narrow ? VT.I32 : VT.I64);
        Node condition = f.Add(entry, Op.CmpLtS, VT.I1, f.Constant(entry, 0), f.Function.Params[1]);
        f.Add(entry, Op.Branch, VT.None, condition); Link(entry, left, right);
        f.Add(left, Op.Jump, VT.None); f.Add(right, Op.Jump, VT.None); Link(left, f.Start); Link(right, f.Start);
        Node index = f.Function.NewNode(Op.Phi, narrow ? VT.I32 : VT.I64, f.Start, incoming, zero); f.Start.Phis.Add(index);

        Node stage = f.Argument.In[0];
        Node klass = f.Insert(stage, Op.SlotValue, VT.I64); klass.Imm = (long)ArrayKlassSlot;
        Node length = f.Insert(stage, Op.Const, VT.I64); length.Imm = 2;
        Node allocate = f.Insert(stage, Op.Call, VT.None, klass, length);
        allocate.Aux = new CallInfo { Target = AllocationAddress, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Node array = f.Insert(stage, Op.Proj, VT.I64, allocate); array.Imm = CallResult.IntReturn; array.Addr = allocate.Addr;
        for (int i = 0; i < 2; i++)
        {
            Node at = f.Insert(stage, Op.Const, VT.I64); at.Imm = 32 + 16 * i;
            Node cell = f.Insert(stage, Op.Add, VT.I64, array, at);
            f.Insert(stage, Op.Store, VT.None, cell, f.ReceiverNode);
        }
        Node wide = narrow ? f.Insert(f.Klass, Op.SExt, VT.I64, index) : index;
        Node shift = f.Insert(f.Klass, Op.Const, VT.I8); shift.Imm = 4;
        Node scaled = f.Insert(f.Klass, Op.Shl, VT.I64, wide, shift);
        Node addressBase = f.Insert(f.Klass, Op.Add, VT.I64, array, scaled);
        Node header = f.Insert(f.Klass, Op.Const, VT.I64); header.Imm = 32;
        Node address = f.Insert(f.Klass, Op.Add, VT.I64, addressBase, header);
        Node receiver = f.Insert(f.Klass, Op.Load, VT.I64, address);
        f.Klass.In[0] = receiver; f.Lookup.In[0] = receiver; f.Dispatch.In[1] = receiver;
        Node? mutation = null;
        if (mutate)
        {
            mutation = f.Insert(f.Klass, Op.Call, VT.None, array, wide, replacement);
            mutation.Aux = new CallInfo { Target = RewriteAddress,
                Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        }
        return new(f, iface, element, arrayType, parent, rewrite, array, allocate, klass, index,
            scaled, address, receiver, mutation, narrow, mutate);
    }

    private static void Link(Block source, params Block[] targets)
    { foreach (Block target in targets) { source.Succs.Add(target); target.Preds.Add(source); } }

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
        Fixture f = c.F;
        var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(builder)!;
        var merges = (Dictionary<Node, HVar>)typeof(HirBuilder).GetField("_phiVar", Fixture.Private)!.GetValue(builder)!;
        HLocal receiver = (HLocal)((SVal)semantics[c.Receiver]).Expr;
        HLocal array = (HLocal)((SVal)semantics[c.Array]).Expr;
        HLocal index = (HLocal)((SVal)semantics[c.Index]).Expr;
        HAssign Write(HVar variable) => body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
            .Single(a => a.Target is HLocal local && ReferenceEquals(local.Variable, variable));
        HAssign receiverWrite = Write(receiver.Variable), arrayWrite = Write(array.Variable);
        HField source = (HField)receiverWrite.Value; HElement element = (HElement)source.Object!;
        HNewArray allocation = (HNewArray)arrayWrite.Value;
        HBlock sourceBlock = body.Blocks.Single(b => b.Statements.Contains(receiverWrite));
        switch (name)
        {
            case "field-offset": f.PairFields[0].Offset += 8; break;
            case "sibling-overlap": f.PairFields[1].Offset = 16; break;
            case "sibling-type": f.PairFields[1].Type = f.Payload.Sig; break;
            case "sibling-attributes": f.PairFields[1].Attrs ^= 0x10; break;
            case "field-set": f.Pair.Fields = [f.PairFields[0]]; break;
            case "packing": f.Pair.PackingSize = 1; f.Pair.PackingSizeIsDefault = false; break;
            case "layout-size": f.Pair.Sizes = new RawTypeSizes(40, 24, 0, 0); break;
            case "generic-owner": f.Pair.GenericParameters[0].OwnerType = f.Host; break;
            case "closed-element-arguments": ((GenericInstSig)c.ElementType).Arguments[0] = f.Payload.Sig; break;
            case "field-owner-annotation": source.DeclaringType = f.Model.Sigs.GenericInst(f.Pair, [f.Payload.Sig]); break;
            case "receiver-address": receiver.Variable.AddressTaken = true; break;
            case "receiver-reassignment": sourceBlock.Statements.Insert(0,
                new HAssign(new HLocal(receiver.Variable) { Type = receiver.Type }, new HConst(null, receiver.Type))); break;
            case "array-address": array.Variable.AddressTaken = true; break;
            case "array-reassignment": sourceBlock.Statements.Insert(0,
                new HAssign(new HLocal(array.Variable) { Type = array.Type }, new HConst(null, array.Type))); break;
            case "array-creation-element": allocation.ElementType = f.Long; break;
            case "array-creation-length": allocation.Length = new HConst(3L, f.Long); break;
            case "array-creation-replaced": arrayWrite.Value = new HNewArray(c.ElementType, allocation.Length) { Type = c.ArrayType }; break;
            case "element-array": element.Array = new HLocal(new HVar { Type = c.ArrayType }) { Type = c.ArrayType }; break;
            case "element-index": element.Index = new HLocal(index.Variable) { Type = index.Type }; break;
            case "index-type": index.Variable.Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.U8); break;
            case "index-phi-binding": merges[c.Index] = new HVar { Type = index.Variable.Type }; break;
            case "index-semantic": semantics[c.Index] = new SVal(new HLocal(new HVar { Type = index.Variable.Type })); break;
            case "array-semantic": semantics[c.Array] = new SVal(new HLocal(new HVar { Type = c.ArrayType }) { Type = c.ArrayType }); break;
            case "allocator-helper": f.Analysis.Helpers.Add(AllocationAddress, new HelperInfo(HelperKind.ObjectNew, 2, false, true, "wrong")); break;
            case "allocator-class": semantics[c.ArrayKlass] = new SKlass(f.Model.Sigs.SzArray(f.Long)); break;
            case "hidden-cache-address":
                sourceBlock.Statements.Insert(0, new HEval(new HCachedDelegate(
                    new HField { Field = f.PairFields[0], Type = receiver.Type,
                        Object = new HAddressOf(receiver) { Type = f.Model.Sigs.ByRef(receiver.Type!) } },
                    new HNewObject { Constructor = f.Stage, Type = f.Payload.Sig }) { Type = f.Payload.Sig }));
                break;
            case "native-address": c.Address.In[0] = f.PayloadNode; break;
            case "native-index": c.Scaled.In[0] = f.Function.Params[1]; break;
            case "native-scope": f.Start.Scope = 0; break;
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
        Node sp = f.Function.NewNode(Op.Param, VT.I64, null); sp.Imm = f.Function.Regs.StackPointer;
        f.Function.Params[f.Function.Regs.StackPointer] = sp;
        Node offset = f.Insert(f.Dispatch, Op.Const, VT.I64); offset.Imm = 0;
        Node address = f.Insert(f.Dispatch, Op.Add, VT.I64, sp, offset);
        Node load = f.Insert(f.Dispatch, Op.Load, VT.I64, address);
        offset.Addr = address.Addr = load.Addr = f.Dispatch.Addr;
        f.Dispatch.In = [.. f.Dispatch.In, load]; slots.Add(new(ArgSlotKind.Stack, 0));
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots, SpeculativeStackInputs = new() { [load] = (0, address) } };
    }
}
