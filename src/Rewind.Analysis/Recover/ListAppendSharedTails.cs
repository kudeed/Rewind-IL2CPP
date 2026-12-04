using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A group of complete reference List.Add diamonds whose slow paths share
/// AddWithResize and whose fast paths share the original mark-only barrier.
/// The whole group is checked before changing any HIR. The native function is
/// used only to prove that the removed opaque call marks precisely the element
/// stores present in these fast paths; its name is never that proof.
/// </summary>
internal static class ListAppendSharedTails
{
    private sealed record Arm(HBlock Head, int Start, HBlock Fast, HBlock Slow,
        HLocal Receiver, HLocal Array, HLocal Count, HExpr Item,
        HAssign SizeStore, HAssign ElementStore, HAssign AddressCopy,
        HBranch Branch, FieldDef Items, FieldDef Version, FieldDef Size);

    internal static int Run(HMethod method, ProgramAnalysis program, Function native)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_LIST_APPEND_FOLDING") != null ||
            !method.Blocks.Any(b => b.Statements is [HEval { Expression: HOpaque { Text: "WriteBarrier" } }, HJump]) ||
            program.Model.Image is not { Arch: CpuArch.Arm64, Os: TargetOs.Android, PointerSize: 8 } ||
            !ReferenceEquals(native.Regs, RegisterModel.Arm64) ||
            method.TryRegions.Count != 0 || native.TryRegions.Count != 0 ||
            !HirGraph(method) || !NativeGraph(native)) return 0;
        int folded = 0;
        foreach (HBlock tail in method.Blocks.ToArray())
            if (method.Blocks.Contains(tail)) folded += TryFold(method, program, native, tail);
        return folded;
    }

    private static int TryFold(HMethod method, ProgramAnalysis program, Function native, HBlock tail)
    {
        if (tail == method.Blocks[0] || tail.Statements is not
            [HEval { Expression: HOpaque { Text: "WriteBarrier", Remark: false, Operands: [HLocal pointer] } marker } mark,
                HJump finish] || pointer.Variable.AddressTaken ||
            Effective(pointer) is not ByRefSig { ElementType: var element } || !Reference(element) ||
            marker.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I8 } ||
            mark.Address == 0 || finish.Target == tail) return 0;
        HBlock[] fast = Incoming(method, tail);
        if (fast.Length is < 2 or > 8) return 0;
        var arms = new List<Arm>();
        HBlock? resizeTail = null;
        HVar? itemPhi = null;
        GenericInstSig? listType = null;
        foreach (HBlock block in fast)
        {
            HBlock[] heads = Incoming(method, block);
            if (heads.Length != 1 || heads[0].Statements.Count < 4 ||
                heads[0].Statements[^1] is not HBranch branch || branch.WhenFalse != block ||
                branch.WhenTrue == block || branch.WhenTrue == heads[0]) return 0;
            HBlock head = heads[0], slow = branch.WhenTrue;
            int start = head.Statements.Count - 4;
            if (head.Statements[start] is not HAssign { Target: HLocal array,
                    Value: HField { Object: HLocal receiver, Field.Name: "_items" } items } ||
                Effective(receiver) is not GenericInstSig g || !List(g, element) ||
                receiver.Variable.AddressTaken || array.Variable.AddressTaken ||
                Effective(array) is not SzArraySig arrayType || !Same(arrayType.ElementType, element) ||
                head.Statements[start + 1] is not HAssign { Target: HField version,
                    Value: HBinary { Op: HBinaryOp.Add, Left: HField previous, Right: HConst one } increase } ||
                head.Statements[start + 2] is not HAssign { Target: HLocal count, Value: var countRead } ||
                count.Variable.AddressTaken || !Int(Effective(count)) || !Int(increase.Type) || !One(one) ||
                branch.Condition is not HCompare { Op: HCompareOp.LeUn,
                    Left: HArrayLength { Array: HLocal lengthArray }, Right: HLocal comparedCount } ||
                lengthArray.Variable != array.Variable || comparedCount.Variable != count.Variable ||
                !Field(items, "_items", receiver, g, program.Model.Sigs, arrayType) ||
                !Field(version, "_version", receiver, g, program.Model.Sigs, count.Variable.Type) ||
                !Field(previous, "_version", receiver, g, program.Model.Sigs, count.Variable.Type) ||
                !ReferenceEquals(version.Field, previous.Field) ||
                !CountRead(countRead, receiver, g, program.Model.Sigs)) return 0;
            if (block.Statements is not
                [HAssign { Target: HField size, Value: HBinary { Op: HBinaryOp.Add,
                    Left: HLocal oldCount, Right: HConst next } nextValue } sizeStore,
                 HAssign { Target: HElement { Array: HLocal destination, Index: HLocal index } address,
                    Value: var item } elementStore,
                 HAssign { Target: HLocal merged,
                    Value: HAddressOf { Target: HElement { Array: HLocal addressArray,
                        Index: HLocal addressIndex } addressed } byref } addressCopy,
                 HJump fastEnd] || fastEnd.Target != tail ||
                !Field(size, "_size", receiver, g, program.Model.Sigs, count.Variable.Type) ||
                !One(next) || !Int(nextValue.Type) || oldCount.Variable != count.Variable ||
                destination.Variable != array.Variable || index.Variable != count.Variable ||
                merged.Variable != pointer.Variable || addressArray.Variable != array.Variable ||
                addressIndex.Variable != count.Variable || !Same(address.Type, element) ||
                !Same(addressed.Type, element) || !Same(byref.Type, pointer.Variable.Type) ||
                !PlainItem(item, element, method.Method)) return 0;
            if (slow == method.Blocks[0] || Incoming(method, slow) is not [var only] || only != head ||
                slow.Statements is not [HAssign { Target: HLocal value, Value: var slowItem }, HJump slowEnd] ||
                value.Variable.AddressTaken || !Same(Effective(value), element) ||
                !SameItem(item, slowItem) || !PlainItem(slowItem, element, method.Method)) return 0;
            if (arms.Count != 0 && (resizeTail != slowEnd.Target || itemPhi != value.Variable ||
                !Same(listType, g) || arms[0].Receiver.Variable != receiver.Variable ||
                !ReferenceEquals(arms[0].Items, items.Field) || !ReferenceEquals(arms[0].Version, version.Field) ||
                !ReferenceEquals(arms[0].Size, size.Field))) return 0;
            resizeTail = slowEnd.Target; itemPhi = value.Variable; listType = g;
            arms.Add(new Arm(head, start, block, slow, receiver, array, count, item,
                sizeStore, elementStore, addressCopy, branch, items.Field, version.Field, size.Field));
        }
        if (resizeTail == null || itemPhi == null || listType == null || resizeTail == method.Blocks[0] ||
            ReferenceEquals(method.Method.DeclaringType, listType.Definition) ||
            resizeTail.Statements is not [HEval { Expression: HCall resize }, HJump slowFinish] ||
            slowFinish.Target != finish.Target || !Resize(resize, arms[0].Receiver, listType, itemPhi, program.Model.Sigs) ||
            !Incoming(method, resizeTail).ToHashSet().SetEquals(arms.Select(a => a.Slow))) return 0;
        HBlock[] region = arms.SelectMany(a => new[] { a.Head, a.Fast, a.Slow }).Append(tail).Append(resizeTail).ToArray();
        if (region.Distinct().Count() != region.Length || region.Contains(finish.Target)) return 0;
        HVar[] scratch = arms.SelectMany(a => new[] { a.Array.Variable, a.Count.Variable }).Append(pointer.Variable).Append(itemPhi).ToArray();
        if (scratch.Distinct().Count() != scratch.Length || scratch.Any(v => !method.Locals.Contains(v)) ||
            scratch.Contains(arms[0].Receiver.Variable) ||
            arms.Any(a => scratch.Any(v => ConstructorFolding.Mentions(a.Item, v)))) return 0;
        var removed = arms.SelectMany(a => a.Head.Statements.Skip(a.Start).Concat(a.Fast.Statements).Concat(a.Slow.Statements))
            .Concat(tail.Statements).Concat(resizeTail.Statements).ToHashSet();
        foreach (HBlock block in method.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (!removed.Contains(statement) && scratch.Any(v => ConstructorFolding.Mentions(statement, v))) return 0;
            // Even an unrelated address use of the receiver or source local
            // would make the otherwise pure local captures mutable aliases.
            bool escape = false;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf address &&
                    (ConstructorFolding.Mentions(address.Target, arms[0].Receiver.Variable) ||
                     arms.Any(a => a.Item is HLocal local && ConstructorFolding.Mentions(address.Target, local.Variable))))
                    escape = true;
            });
            if (escape) return 0;
        }
        MethodDef[] adds = listType.Definition.Methods.Where(m => Method(m, "Add", listType, element, program.Model.Sigs,
            access: 6, argument: true, returnsVoid: true)).ToArray();
        if (adds.Length != 1 || !NativeBarrier(native, program, mark, tail, arms)) return 0;

        // Validation is complete. Keep all source reads, calls and branches
        // before each capacity diamond at their exact original positions.
        foreach (Arm arm in arms)
        {
            arm.Head.Statements.RemoveRange(arm.Start, arm.Head.Statements.Count - arm.Start);
            arm.Head.Statements.Add(new HEval(new HCall { Method = adds[0], DeclaringType = listType,
                This = arm.Receiver, Arguments = [arm.Item], Type = adds[0].ReturnType }) { Address = arm.Branch.Address });
            arm.Head.Statements.Add(new HJump(finish.Target) { Address = arm.Branch.Address });
            method.Blocks.Remove(arm.Fast); method.Blocks.Remove(arm.Slow);
        }
        method.Blocks.Remove(tail); method.Blocks.Remove(resizeTail);
        foreach (HVar variable in scratch) method.Locals.Remove(variable);
        bool remainingBarrier = false;
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements))
            FinallyFolding.Visit(statement, e => remainingBarrier |= e is HOpaque { Text: "WriteBarrier" });
        if (!remainingBarrier)
            method.Problems.RemoveAll(p => p is "runtime helper WriteBarrier not translated" or
                "native operation left in the code (WriteBarrier)");
        method.Notes.Add($"public List.Add restored from {arms.Count} complete diamonds with shared resize and proven mark-only tails at 0x{mark.Address:X}");
        return arms.Count;
    }

    private static bool NativeBarrier(Function function, ProgramAnalysis program, HEval mark, HBlock hir,
        IReadOnlyList<Arm> arms)
    {
        Node[] all = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        Node[] at = all.Where(n => n.Addr == mark.Address && n.Op is Op.Call or Op.TailCall).ToArray();
        if (at is not [Node { Op: Op.Call, Type: VT.None, In: [var pointer], Block: { } join,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } call] ||
            join.Scope != hir.Scope || join == function.Entry || info.Target == 0 ||
            info.Slots is not [ArgSlot { Kind: ArgSlotKind.IntReg, Index: 0 }] ||
            program.Helpers.At(info.Target) is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true,
                IntArgs: 1, NoReturn: false, ReturnsValue: false } ||
            pointer is not { Op: Op.Phi, Type: VT.I64, Aux: null, Block: { } pointerBlock } ||
            pointerBlock != join || !join.Phis.Contains(pointer) || pointer.In.Length != arms.Count ||
            join.Preds.Count != arms.Count || join.Succs.Count != 1 ||
            join.Phis.Any(n => !n.Dead && n != pointer) ||
            join.Nodes.Where(n => !n.Dead && n.IsEffect).ToArray() is not [var first, { Op: Op.Jump }] ||
            first != call || all.Any(n => n != call && n.In.Contains(pointer))) return false;
        foreach (Node consumer in all.Where(n => n.In.Contains(call)))
            if (consumer.Op != Op.Proj || consumer.In.Length != 1 || all.Any(n => n.In.Contains(consumer))) return false;
        var predecessors = new HashSet<Block>();
        foreach (Arm arm in arms)
        {
            Node[] matches = all.Where(n => n.Op == Op.Store && n.Addr == arm.ElementStore.Address).ToArray();
            if (matches is not [Node { Type: VT.None, Aux: null, In: [var address, { Type: VT.I64 }], Block: { } block } store] ||
                block.Scope != hir.Scope || !predecessors.Add(block) || block.Succs is not [var successor] || successor != join ||
                block.Phis.Any(n => !n.Dead) || !join.Preds.Contains(block) ||
                block.Nodes.Where(n => !n.Dead && n.IsEffect).TakeLast(2).ToArray() is not
                    [var lastStore, { Op: Op.Jump } jump] || lastStore != store ||
                store.Addr == 0 || store.Addr >= jump.Addr ||
                arm.AddressCopy.Address != jump.Addr || arm.Fast.Statements[^1].Address != jump.Addr ||
                pointer.In[join.Preds.IndexOf(block)] != address ||
                all.Any(n => n != store && n != pointer && n.In.Contains(address))) return false;
            Node[] sizes = block.Nodes.Where(n => !n.Dead && n.Op == Op.Store && n.Addr == arm.SizeStore.Address).ToArray();
            if (sizes is not [{ Type: VT.None, Aux: null, In: [_, { Type: VT.I32 }] } size] ||
                size.Addr == 0 || size.Addr >= store.Addr || block.Nodes.IndexOf(size) >= block.Nodes.IndexOf(store) ||
                !block.Nodes.Where(n => !n.Dead && n.IsEffect).SequenceEqual(new[] { size, store, jump })) return false;
        }
        return predecessors.SetEquals(join.Preds);
    }

    private static TypeSig? Effective(HExpr expression) => expression is HLocal local
        ? expression.Type == null || Same(expression.Type, local.Variable.Type) ? local.Variable.Type : null : expression.Type;
    private static bool Same(TypeSig? a, TypeSig? b) => a != null && b != null && a.Key == b.Key;
    private static bool Int(TypeSig? type) => type is PrimitiveSig { Element: Il2CppTypeEnum.I4 };
    private static bool One(HConst value) => Int(value.Type) && (value.Value is int i && i == 1 || value.Value is long l && l == 1);
    private static bool Reference(TypeSig type) => !type.ContainsGenericParameter && (type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.Object or Il2CppTypeEnum.String,
        TypeDefSig or GenericInstSig => !type.IsValueType,
        SzArraySig => true,
        _ => false
    });
    private static bool List(GenericInstSig list, TypeSig element) =>
        list.Definition.ReflectionName == "System.Collections.Generic.List`1" &&
        list.Definition.Assembly.Name is "mscorlib" or "System.Private.CoreLib" &&
        !list.Definition.IsInterface && !list.Definition.IsAbstract &&
        !list.IsValueType && !list.ContainsGenericParameter && list.Arguments.Length == 1 && Same(list.Arguments[0], element) &&
        list.Definition.GenericParameters is [{ Position: 0, Flags: 0, Constraints.Length: 0,
            IsMethodParameter: false, OwnerMethod: null } parameter] &&
        ReferenceEquals(parameter.OwnerType, list.Definition);
    private static bool OwnElement(TypeSig type, GenericInstSig list) => type is GenericParamSig parameter &&
        ReferenceEquals(parameter.Parameter, list.Definition.GenericParameters[0]);
    private static bool Field(HField field, string name, HLocal receiver, GenericInstSig list, SigFactory sigs, TypeSig type) =>
        field.Field.Name == name && !field.Field.IsStatic && (field.Field.Attrs & FieldDef.AccessMask) == 1 &&
        ReferenceEquals(field.Field.DeclaringType, list.Definition) && list.Definition.Fields.Contains(field.Field) &&
        field.Object is HLocal local && local.Variable == receiver.Variable && Same(Effective(local), list) &&
        Same(field.DeclaringType, list) && Same(field.Type, type) &&
        (name == "_items" ? field.Field.Type is SzArraySig declared && OwnElement(declared.ElementType, list) : Int(field.Field.Type)) &&
        Same(sigs.Substitute(field.Field.Type, list.Arguments, []), type);
    private static bool Method(MethodDef method, string name, GenericInstSig list, TypeSig element, SigFactory sigs,
        int access, bool argument, bool returnsVoid) =>
        method.Name == name && !method.IsStatic && !method.IsAbstract &&
        (method.Flags & MethodDef.AccessMask) == access &&
        (!method.IsVirtual || (method.Flags & MethodDef.Final) != 0) && method.GenericParameters.Length == 0 &&
        ReferenceEquals(method.DeclaringType, list.Definition) && list.Definition.Methods.Contains(method) &&
        (returnsVoid ? method.ReturnType.IsVoid : Int(method.ReturnType)) &&
        (argument ? method.Parameters is [{ Position: 0 } parameter] && OwnElement(parameter.Type, list) &&
            Same(sigs.Substitute(parameter.Type, list.Arguments, []), element) : method.Parameters.Length == 0);
    private static bool CountRead(HExpr expression, HLocal receiver, GenericInstSig list, SigFactory sigs) => expression switch
    {
        HField field => Int(field.Type) && Field(field, "_size", receiver, list, sigs, field.Type!),
        HCall call => call.This is HLocal local && local.Variable == receiver.Variable && Same(Effective(local), list) &&
            Same(call.DeclaringType, list) && call.Arguments.Length == 0 && call.MethodArguments.Length == 0 &&
            call.Alternatives.Count == 0 && call.Constrained == null && call.ReceiverIndependentTarget == null && Int(call.Type) &&
            Method(call.Method, "get_Count", list, list.Arguments[0], sigs, 6, false, false),
        _ => false
    };
    private static bool Resize(HCall call, HLocal receiver, GenericInstSig list, HVar item, SigFactory sigs) =>
        call.This is HLocal local && local.Variable == receiver.Variable && Same(Effective(local), list) &&
        Same(call.DeclaringType, list) && call.Arguments is [HLocal argument] && argument.Variable == item &&
        Same(Effective(argument), list.Arguments[0]) && call.MethodArguments.Length == 0 && !call.Virtual &&
        call.Alternatives.Count == 0 && call.Constrained == null && call.ReceiverIndependentTarget == null &&
        call.Type is { IsVoid: true } && Method(call.Method, "AddWithResize", list, list.Arguments[0], sigs, 1, true, true);
    private static bool PlainItem(HExpr expression, TypeSig element, MethodDef caller) => Same(Effective(expression), element) && (expression switch
    {
        HLocal local => !local.Variable.AddressTaken,
        HArg argument => argument.Index >= 0 && argument.Index < caller.Parameters.Length && Same(caller.Parameters[argument.Index].Type, element),
        HConst { Value: null } => true,
        HConst { Value: string } => element is PrimitiveSig { Element: Il2CppTypeEnum.String },
        _ => false
    });
    private static bool SameItem(HExpr a, HExpr b) => Same(Effective(a), Effective(b)) && ((a, b) switch
    {
        (HLocal x, HLocal y) => x.Variable == y.Variable,
        (HArg x, HArg y) => x.Index == y.Index,
        (HConst x, HConst y) => Equals(x.Value, y.Value),
        _ => false
    });

    private static IEnumerable<HBlock> Successors(HStmt statement) => statement switch
    {
        HJump jump => [jump.Target],
        HBranch branch => [branch.WhenTrue, branch.WhenFalse],
        HSwitch choice => choice.Targets.Append(choice.Default),
        _ => []
    };
    private static HBlock[] Incoming(HMethod method, HBlock target) => method.Blocks
        .Where(b => b.Statements.Count != 0 && Successors(b.Statements[^1]).Contains(target)).ToArray();
    private static bool HirGraph(HMethod method) => method.Blocks.Count > 0 &&
        method.Blocks.Distinct().Count() == method.Blocks.Count &&
        method.Blocks.SelectMany(b => b.Statements).Distinct().Count() == method.Blocks.Sum(b => b.Statements.Count) &&
        method.Locals.Distinct().Count() == method.Locals.Count && method.Blocks.All(b => b.Scope == -1 &&
            b.Statements.Count > 0 && b.Statements[^1] is HJump or HBranch or HSwitch or HReturn or HThrow &&
            !b.Statements.Take(b.Statements.Count - 1).Any(s => s is HJump or HBranch or HSwitch or HReturn or HThrow) &&
            Successors(b.Statements[^1]).All(method.Blocks.Contains));
    private static bool NativeGraph(Function function) => function.Blocks.Count > 0 &&
        function.Blocks.Distinct().Count() == function.Blocks.Count && function.Blocks.All(b => b.Scope == -1 &&
            b.Preds.Distinct().Count() == b.Preds.Count && b.Succs.Distinct().Count() == b.Succs.Count &&
            b.Preds.All(p => function.Blocks.Contains(p) && p.Succs.Contains(b)) &&
            b.Succs.All(s => function.Blocks.Contains(s) && s.Preds.Contains(b)) &&
            b.Phis.Concat(b.Nodes).All(n => n.Block == b));
}
