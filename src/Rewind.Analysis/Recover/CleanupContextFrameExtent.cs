using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Bounds only the root context input. The three pointer-valued Stores remain
/// ordinary escaped stack addresses for StackSplitting and StackPromotion.
/// Neither this witness nor its caller removes or weakens any pointee use.
/// </summary>
internal sealed class CleanupContextFrameExtent
{
    private readonly Node _call;
    private readonly int _input;
    private readonly Func<bool>[] _current;
    internal int RootOffset { get; }
    internal (int Offset, int Size)[] CapturedCells { get; }
    private CleanupContextFrameExtent(Node call, int input, int root,
        (int Offset, int Size)[] cells, Func<bool>[] current)
        => (_call, _input, RootOffset, CapturedCells, _current) = (call, input, root, cells, current);
    internal int Of(Node call, int input) => ReferenceEquals(call, _call) && input == _input &&
        _current.All(check => check()) ? Arm64CleanupContextExtent.RootSize : -1;

    internal static Dictionary<Node, CleanupContextFrameExtent> Capture(ProgramAnalysis program, LiftedMethod lifted)
    {
        var result = new Dictionary<Node, CleanupContextFrameExtent>();
        Function fn = lifted.Function;
        // Reject-only native prefix filter before any layout or graph snapshot.
        // The complete body/ABI proof below remains mandatory for every success.
        if (!fn.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead && n.Op == Op.Call &&
                n.Aux is CallInfo { Indirect: false, Intrinsic: null } c &&
                program.Model.Image.TrySpan(c.Target, 12, out var prefix) &&
                System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(prefix) == 0xA9BF4FFE &&
                System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(prefix[4..]) == 0xF9400408 &&
                System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(prefix[8..]) == 0xAA0003F3)) return result;
        // The first profile deliberately includes the caller's two real nested
        // EH regions. A dropped/unreconstructed EH plan is never a normal-flow proof.
        if (fn.Problems.Count != 0 || fn.TryRegions.Count != 2 || fn.Blocks.Count is 0 or > 512 ||
            !ReferenceEquals(fn.Regs, program.Abi.Regs) || fn.TryRegions[0].Index != 0 || fn.TryRegions[0].Outer != -1 ||
            fn.TryRegions[1].Index != 1 || fn.TryRegions[1].Outer != 0 ||
            fn.TryRegions.Any(r => r.Funclet < fn.Address || r.Funclet >= fn.End) ||
            !fn.Params.TryGetValue(fn.Regs.StackPointer, out Node? sp) || !fn.Params.TryGetValue(0, out Node? self) ||
            sp.Type != VT.I64 || self.Type != VT.I64 || sp.Op != Op.Param || self.Op != Op.Param ||
            CallerContract(program, lifted, out TypeSig? capturedType) is not { } caller ||
            CallerBytes(program, fn) is not { } nativeCaller ||
            !Read(program, fn.Address, out A64Instruction prologue) ||
            prologue is not { Op: A64Op.SubImm, Rd: A64Instruction.Sp, Rn: A64Instruction.Sp,
                Is64: true, SetFlags: false, Imm: > 0 and <= 4096 } || (prologue.Imm & 15) != 0) return result;
        var gates = fn.TryGates().ToArray();
        if (gates.Length != 2 || gates.Count(g => g.Region == 0) != 1 || gates.Count(g => g.Region == 1) != 1) return result;
        Block innerGate = gates.Single(g => g.Region == 1).Gate;
        Node[] live = fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        if (live.Length is 0 or > 24000 || live.Any(n => n.Block == null ||
                n.Op == Op.Store && n.In.Length != 2 || n.Op == Op.Load && n.In.Length != 1) ||
            fn.Blocks.Any(b => b.Preds.Distinct().Count() != b.Preds.Count || b.Succs.Distinct().Count() != b.Succs.Count ||
                b.Preds.Any(p => !fn.Blocks.Contains(p) || !p.Succs.Contains(b)) ||
                b.Succs.Any(q => !fn.Blocks.Contains(q) || !q.Preds.Contains(b)))) return result;
        Func<bool>? graph = GraphEpoch(fn);
        if (graph == null || !ClosedFrameArithmetic(live, sp)) return result;
        int frame = checked((int)prologue.Imm);
        var ordinary = Dominators(fn);
        foreach (Node call in live)
        {
            if (call is not { Op: Op.Call, Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
                call.Block?.Scope != 0 || call.In.Length != info.Slots.Count ||
                info.Slots.Count(s => s == new ArgSlot(ArgSlotKind.IntReg, 0)) != 1 ||
                !Read(program, call.Addr, out var instruction) || instruction.Op != A64Op.Bl || instruction.Target != info.Target)
                continue;
            int input = info.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, 0));
            if (Offset(call.In[input], sp) is not int root || root < -frame || root > -32 || (root & 7) != 0 ||
                !Read(program, call.Addr - 4, out var argument) || argument is not { Op: A64Op.AddImm, Rd: 0,
                    Rn: A64Instruction.Sp, Is64: true, SetFlags: false } || argument.Imm != frame + root ||
                Arm64CleanupContextExtent.Capture(program, info.Target) is not { } native ||
                !ReferenceEquals(capturedType!.Definition, native.ValueOwner)) continue;
            var contextStores = live.Where(n => n.Op == Op.Store && n.In.Length == 2 &&
                Offset(n.In[0], sp) is int at && at >= root && at < root + 32).ToArray();
            if (contextStores.Length != 5 || contextStores.Any(n => n.Aux != null || n.In[1].Type != VT.I64)) continue;
            Node[] zero = contextStores.Where(n => Offset(n.In[0], sp) == root && n.In[1].IsConstValue(0)).ToArray();
            Node[] caught = contextStores.Where(n => Offset(n.In[0], sp) == root && !n.In[1].IsConstValue(0)).ToArray();
            if (zero.Length != 1 || caught.Length != 1 || zero[0].Block is not { Scope: 2 } initialize ||
                !ReferenceEquals(innerGate.Succs[1], initialize) || !ReferenceEquals(innerGate.Succs[0], caught[0].Block) ||
                caught[0].Block is not { Scope: 3 } handler ||
                !CaughtValue(caught[0].In[1], handler) || !StackAccess(program, caught[0], frame, root, 8) ||
                handler.Nodes.Where(n => !n.Dead && n.IsEffect).Any(n => !ReferenceEquals(n, caught[0]) &&
                    !ReferenceEquals(n, caught[0].In[1]) && n.Op != Op.Jump)) continue;
            if (Enumerable.Range(1, 3).Any(i => contextStores.Count(n => Offset(n.In[0], sp) == root + i * 8) != 1)) continue;
            Node[] captures = Enumerable.Range(1, 3).Select(i =>
                contextStores.Single(n => Offset(n.In[0], sp) == root + i * 8)).ToArray();
            if (captures.Any(n => n == null || !ReferenceEquals(n.Block, initialize)) ||
                Offset(captures[0].In[1], sp) is not int state || Offset(captures[1].In[1], sp) is not int thisCell ||
                Offset(captures[2].In[1], sp) is not int valueCell) continue;
            (int Offset, int Size)[] cells = [(state, 4), (thisCell, 8), (valueCell, 8)];
            if (cells.Any(c => c.Offset < -frame || c.Offset + c.Size > 0 ||
                    c.Offset % c.Size != 0 || Overlaps(c.Offset, c.Size, root, 32)) ||
                Enumerable.Range(0, 3).Any(i => Enumerable.Range(i + 1, 2 - i).Any(j =>
                    Overlaps(cells[i].Offset, cells[i].Size, cells[j].Offset, cells[j].Size))) ||
                !Setup(program, initialize, zero[0], captures, frame, root, cells) ||
                !ClosedContextUses(live, call, input, sp, root) ||
                !Dominates(ordinary, initialize, call.Block) ||
                fn.Blocks.Where(b => fn.IsProtectedBy(b, 1)).Any(b => !ReferenceEquals(b, initialize) &&
                    !Dominates(ordinary, initialize, b)) ||
                !CellSources(program, live, sp, self, frame, state, thisCell, valueCell, initialize, ordinary)) continue;
            // Only the selected root input obtains a finite extent. The original
            // Store(value = SP + captured offset) nodes remain live and unchanged.
            result.Add(call, new CleanupContextFrameExtent(call, input, root, cells,
                [graph, caller, nativeCaller, native.Bound]));
        }
        return result;
    }

    private static bool Overlaps(int a, int an, int b, int bn) => a < b + bn && b < a + an;
    private static int? Offset(Node node, Node sp, int depth = 0)
    {
        if (depth > 6 || node is not { Op: Op.Add, Type: VT.I64, Aux: null, In.Length: 2 } ||
            node.In[1] is not { Op: Op.Const, Type: VT.I64, Aux: null } c || c.Imm is < -65536 or > 65536) return null;
        int? basis = ReferenceEquals(node.In[0], sp) ? 0 : Offset(node.In[0], sp, depth + 1);
        long sum = (basis ?? 0) + c.Imm;
        return basis != null && sum is >= -65536 and <= 65536 ? (int)sum : null;
    }
    private static bool ClosedFrameArithmetic(Node[] live, Node sp)
    {
        foreach (Node n in live)
            for (int i = 0; i < n.In.Length; i++)
                if (ReferenceEquals(n.In[i], sp) || Offset(n.In[i], sp) != null)
                {
                    if (n.Op == Op.Add && i == 0 && Offset(n, sp) != null) continue;
                    if (n.Op == Op.Load && i == 0 || n.Op == Op.Store || n.Op == Op.Call) continue;
                    return false;
                }
        return true;
    }
    private static bool CaughtValue(Node value, Block handler) => value is
        { Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 } && ReferenceEquals(value.Block, handler) &&
        value.In[0] is { Op: Op.Idiom, Type: VT.I64, Imm: (long)IdiomKind.CaughtWrapper } wrapper &&
        ReferenceEquals(wrapper.Block, handler) && handler.Nodes.Contains(value) && handler.Nodes.Contains(wrapper);

    private static bool ClosedContextUses(Node[] live, Node call, int input, Node sp, int root)
    {
        foreach (Node n in live)
        {
            if (n.Op is Op.Load or Op.Store && n.In.Length > 0 && Offset(n.In[0], sp) is int memory &&
                Overlaps(memory, n.Op == Op.Load ? n.Type.Bytes() : n.In[1].Type.Bytes(), root, 32) &&
                (n.Op != Op.Store || n.In.Length != 2 || n.Aux != null || n.In[1].Type != VT.I64 ||
                 memory < root || memory > root + 24 || (memory - root) % 8 != 0)) return false;
            for (int i = 0; i < n.In.Length; i++)
            {
                if (Offset(n.In[i], sp) is not int at || at < root || at >= root + 32) continue;
                if (ReferenceEquals(n, call) && i == input && at == root) continue;
                if (n.Op == Op.Store && n.Aux == null && i == 0 && n.In.Length == 2 &&
                    n.In[1].Type == VT.I64 && (at - root) % 8 == 0 && at <= root + 24) continue;
                return false;
            }
        }
        return true;
    }

    private static bool CellSources(ProgramAnalysis program, Node[] live, Node sp, Node self,
        int frame, int state, int thisCell, int valueCell, Block initialize, Dictionary<Block, HashSet<Block>> ordinary)
    {
        Node[] At(int offset) => live.Where(n => n.Op == Op.Store && n.In.Length == 2 && Offset(n.In[0], sp) == offset).ToArray();
        Node[] stateStores = At(state), selfStores = At(thisCell), valueStores = At(valueCell);
        if (stateStores.Length == 0 || selfStores.Length != 1 || valueStores.Length != 1 ||
            !ReferenceEquals(selfStores[0].In[1], self) ||
            !StackAccess(program, selfStores[0], frame, thisCell, 8) ||
            !StackAccess(program, valueStores[0], frame, valueCell, 8) ||
            !Dominates(ordinary, selfStores[0].Block!, initialize) || !Dominates(ordinary, valueStores[0].Block!, initialize) ||
            valueStores[0].In[1] is not { Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 } loaded ||
            loaded.In[0] is not { Op: Op.Add, Type: VT.I64, Aux: null, In.Length: 2 } field ||
            !ReferenceEquals(field.In[0], self) || !field.In[1].IsConstValue(24)) return false;
        int initialized = 0;
        foreach (Node store in stateStores)
        {
            if (store.Aux != null || store.In[1].Type != VT.I32 || !StackAccess(program, store, frame, state, 4)) return false;
            Node value = store.In[1];
            if (value.IsConst) continue;
            if (value is not { Op: Op.Load, Type: VT.I32, Aux: null, In.Length: 1 } || !ReferenceEquals(value.In[0], self) ||
                !Dominates(ordinary, store.Block!, initialize)) return false;
            initialized++;
        }
        // Any partial or overlapping store to a captured cell is refused; none of
        // its address-valued uses are suppressed by this rule.
        foreach (Node n in live.Where(n => n.Op == Op.Store && n.In.Length == 2))
            if (Offset(n.In[0], sp) is int at &&
                new[] { (state, 4), (thisCell, 8), (valueCell, 8) }.Any(c => Overlaps(at, n.In[1].Type.Bytes(), c.Item1, c.Item2)) &&
                !stateStores.Contains(n) && !selfStores.Contains(n) && !valueStores.Contains(n)) return false;
        return initialized == 1;
    }

    private static bool Setup(ProgramAnalysis program, Block block, Node zero, Node[] stores,
        int frame, int root, (int Offset, int Size)[] cells)
    {
        if (zero.Addr != block.Start + 16 || stores[0].Addr != zero.Addr ||
            stores[1].Addr != block.Start + 20 || stores[2].Addr != stores[1].Addr) return false;
        for (int i = 0; i < 3; i++)
            if (!Read(program, block.Start + (ulong)i * 4, out var add) || add is not
                { Op: A64Op.AddImm, Rn: A64Instruction.Sp, Is64: true, SetFlags: false } ||
                add.Rd != 9 + i || add.Imm != frame + cells[i].Offset) return false;
        if (!Read(program, block.Start + 12, out var compare) || compare.Op != A64Op.SubImm || !compare.SetFlags ||
            compare.Is64 || compare.Rd != A64Instruction.Zr || compare.Rn != 8 || compare.Imm != 4) return false;
        if (!Read(program, block.Start + 16, out var first) || !Read(program, block.Start + 20, out var second)) return false;
        return first is { Op: A64Op.Stp, Rn: A64Instruction.Sp, Rd: A64Instruction.Zr, Ra: 9,
                   Mode: A64Mode.Offset, Size: 8, Vector: false } && first.Imm == frame + root &&
            second is { Op: A64Op.Stp, Rn: A64Instruction.Sp, Rd: 10, Ra: 11,
                   Mode: A64Mode.Offset, Size: 8, Vector: false } && second.Imm == frame + root + 16;
    }
    private static bool StackAccess(ProgramAnalysis program, Node store, int frame, int offset, int size)
    {
        if (store.Aux != null || !Read(program, store.Addr, out var i) || i.Vector || i.Signed ||
            i.Rn != A64Instruction.Sp || i.Mode != A64Mode.Offset || i.Size != size) return false;
        return i.Op == A64Op.Str && i.Imm == frame + offset ||
            i.Op == A64Op.Stp && (i.Imm == frame + offset || i.Imm + size == frame + offset);
    }
    private static bool Read(ProgramAnalysis program, ulong at, out A64Instruction instruction)
    {
        instruction = default;
        if ((at & 3) != 0 || !program.Model.Image.TrySpan(at, 4, out var bytes)) return false;
        instruction = A64Decoder.Decode(System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes), at);
        return instruction.Op is not (A64Op.Unknown or A64Op.Invalid);
    }

    private static Func<bool>? CallerContract(ProgramAnalysis program, LiftedMethod lifted, out TypeSig? valueType)
    {
        valueType = null; MethodDef method = lifted.Method; TypeDef type = method.DeclaringType;
        Il2CppModel model = program.Model;
        if (method.Address != lifted.Function.Address || method.IsStatic || method.IsAbstract || method.IsGenericDefinition ||
            method.Parameters.Length != 0 || type.IsGenericDefinition || !type.IsValueType || type.IsEnum || type.IsByRefLike ||
            lifted.ClassArguments.Length != 0 || lifted.MethodArguments.Length != 0 ||
            !ReferenceEquals(method.ReturnType, model.Sigs.Primitive(Il2CppTypeEnum.Void)) ||
            method.Index < 0 || method.Index >= model.Methods.Length || !ReferenceEquals(model.Methods[method.Index], method) ||
            !type.Methods.Contains(method) || type.Fields.Length is 0 or > 128 ||
            type.Fields.Any(f => f.Index < 0 || f.Index >= model.Fields.Length || !ReferenceEquals(model.Fields[f.Index], f)) ||
            BooleanInvokerSignatureEpoch.Capture(model, [type.Sig, method.ReturnType, .. type.Fields.Select(f => f.Type)]) is not { } signatures)
            return null;
        LayoutCalculator freshLayouts = new(model);
        MethodAbi freshAbi = new Aapcs64Abi(model, freshLayouts).For(method, [], []);
        TypeLayout fresh = freshLayouts.Of(type.Sig), cached = program.Layouts.Of(type.Sig);
        if (!Arm64CleanupContextExtent.SameAbi(lifted.Abi, freshAbi) || !freshAbi.Known || freshAbi.Return != ReturnKind.Void ||
            freshAbi.UsesFullySharedRuntime || freshAbi.UsesFullySharedReturnBuffer || freshAbi.Params.Count != 2 ||
            freshAbi.Params[0] is not { Role: ParamRole.This, Position: 0, Pass: PassKind.Integer, Size: 8, Count: 1 } ||
            freshAbi.Params[1] is not { Role: ParamRole.MethodInfo, Position: 1, Pass: PassKind.Integer, Size: 8, Count: 1 } ||
            !ReferenceEquals(freshAbi.Params[0].Type, type.Sig) || !SameLayout(fresh, cached) || !fresh.Known) return null;
        FieldSlot[] fields = fresh.Fields;
        bool Ref(FieldSlot f) => f.Size == 8 && !f.Type.IsValueType && !f.Type.ContainsGenericParameter &&
            f.Type is TypeDefSig or GenericInstSig or SzArraySig or ArraySig;
        FieldSlot[] state = fields.Where(f => f.Offset == 0 && f.Size == 4 && ReferenceEquals(f.Type, model.Sigs.Primitive(Il2CppTypeEnum.I4))).ToArray();
        FieldSlot[] value = fields.Where(f => f.Offset == 24 && Ref(f)).ToArray();
        if (state.Length != 1 || value.Length != 1 || fields.Count(f => f.Offset == 40 && Ref(f)) != 1 ||
            fields.Any(f => f.Field.IsStatic || !type.Fields.Contains(f.Field) || !ReferenceEquals(f.Field.DeclaringType, type) ||
                f.Field.Offset != f.Offset + 16 || !ReferenceEquals(f.Field.Type, f.Type)) ||
            fields.SelectMany((a, i) => fields.Skip(i + 1).Select(b => (a, b))).Any(p =>
                Overlaps(p.a.Offset, p.a.Size, p.b.Offset, p.b.Size))) return null;
        valueType = value[0].Type;
        FieldDef[] raw = type.Fields; var rawValues = raw.Select(f => (f, f.Type, f.Attrs, f.Offset, f.DeclaringType, f.Index)).ToArray();
        var sizes = type.Sizes; uint flags = type.Flags; int packing = type.PackingSize;
        bool packingDefault = type.PackingSizeIsDefault, sizeDefault = type.ClassSizeIsDefault;
        ParamDef[] parameters = method.Parameters; GenericParam[] generic = method.GenericParameters;
        ushort methodFlags = method.Flags, implFlags = method.ImplFlags; TypeSig returnType = method.ReturnType;
        int methodIndex = method.Index; MethodDef[] declaredMethods = type.Methods;
        Function function = lifted.Function; TypeSig[] classArguments = lifted.ClassArguments, methodArguments = lifted.MethodArguments;
        return () => signatures.Unchanged() && ReferenceEquals(lifted.Method, method) && ReferenceEquals(lifted.Function, function) &&
            ReferenceEquals(lifted.ClassArguments, classArguments) && classArguments.Length == 0 &&
            ReferenceEquals(lifted.MethodArguments, methodArguments) && methodArguments.Length == 0 &&
            !type.IsEnum && !type.IsByRefLike && method.Index == methodIndex && methodIndex < model.Methods.Length &&
            ReferenceEquals(model.Methods[methodIndex], method) && ReferenceEquals(type.Methods, declaredMethods) && declaredMethods.Contains(method) &&
            ReferenceEquals(method.DeclaringType, type) &&
            method.Address == lifted.Function.Address && method.Flags == methodFlags && method.ImplFlags == implFlags &&
            ReferenceEquals(method.ReturnType, returnType) && ReferenceEquals(method.Parameters, parameters) && parameters.Length == 0 &&
            ReferenceEquals(method.GenericParameters, generic) && generic.Length == 0 &&
            ReferenceEquals(type.Fields, raw) && raw.Length == rawValues.Length &&
            rawValues.Select((v, i) => ReferenceEquals(raw[i], v.f) && ReferenceEquals(v.f.Type, v.Type) &&
                v.f.Attrs == v.Attrs && v.f.Offset == v.Offset && v.f.Index == v.Index && v.Index < model.Fields.Length &&
                ReferenceEquals(model.Fields[v.Index], v.f) && ReferenceEquals(v.f.DeclaringType, v.DeclaringType)).All(v => v) &&
            Equals(type.Sizes, sizes) && type.Flags == flags && type.PackingSize == packing &&
            type.PackingSizeIsDefault == packingDefault && type.ClassSizeIsDefault == sizeDefault &&
            SameLayout(program.Layouts.Of(type.Sig), fresh) && SameLayout(new LayoutCalculator(model).Of(type.Sig), fresh) &&
            Arm64CleanupContextExtent.SameAbi(lifted.Abi, freshAbi) &&
            Arm64CleanupContextExtent.SameAbi(new Aapcs64Abi(model, new LayoutCalculator(model)).For(method, [], []), freshAbi);
    }
    private static bool SameLayout(TypeLayout a, TypeLayout b) => a.Known == b.Known && a.Size == b.Size &&
        a.DataSize == b.DataSize && a.Align == b.Align && a.Fields.SequenceEqual(b.Fields);

    private static Func<bool>? CallerBytes(ProgramAnalysis program, Function fn)
    {
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 || fn.End <= fn.Address || fn.End - fn.Address > 65536 ||
            program.RangeOf(fn.Address) is not { } range || range.Start != fn.Address || range.End != fn.End || range.Chained ||
            !image.TrySpan(fn.Address, (int)(fn.End - fn.Address), out var code)) return null;
        ulong start = fn.Address; byte[] bytes = code.ToArray(); ImageSection[] sections = image.Sections.ToArray();
        bool Covered()
        {
            bool one = false;
            foreach (ImageSection section in image.Sections)
            {
                if (section.Size == 0) continue;
                if (section.Va > ulong.MaxValue - section.Size) return false;
                if (section.Va >= range.End || section.End <= start) continue;
                if (!section.IsExecutable || (section.Flags & SectionFlags.Read) == 0 ||
                    (section.Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0) return false;
                one |= section.Va <= start && section.End >= range.End;
            }
            return one;
        }
        if (!Covered()) return null;
        return () => ReferenceEquals(program.Model.Image, image) && program.RangeOf(start) == range &&
            image.Sections.SequenceEqual(sections) && Covered() && image.TrySpan(start, bytes.Length, out var current) && current.SequenceEqual(bytes);
    }

    private static Dictionary<Block, HashSet<Block>> Dominators(Function fn)
    {
        var reachable = new HashSet<Block>(); var queue = new Queue<Block>(); queue.Enqueue(fn.Entry);
        IEnumerable<Block> Next(Block b) => b.Terminator is { Op: Op.Branch, In.Length: 1 } t && Function.IsTryEntry(t.In[0])
            ? b.Succs.Skip(1) : b.Succs;
        while (queue.TryDequeue(out var b)) if (reachable.Add(b)) foreach (Block q in Next(b)) queue.Enqueue(q);
        var result = reachable.ToDictionary(b => b, b => ReferenceEquals(b, fn.Entry) ? new HashSet<Block> { b } : new HashSet<Block>(reachable));
        bool changed;
        do
        {
            changed = false;
            foreach (Block b in reachable.Where(b => !ReferenceEquals(b, fn.Entry)))
            {
                Block[] predecessors = b.Preds.Where(p => reachable.Contains(p) && Next(p).Contains(b)).ToArray();
                if (predecessors.Length == 0) continue;
                var next = new HashSet<Block>(result[predecessors[0]]);
                foreach (Block p in predecessors.Skip(1)) next.IntersectWith(result[p]);
                next.Add(b);
                if (!next.SetEquals(result[b])) { result[b] = next; changed = true; }
            }
        } while (changed);
        return result;
    }
    private static bool Dominates(Dictionary<Block, HashSet<Block>> dominators, Block a, Block b) =>
        dominators.TryGetValue(b, out var set) && set.Contains(a);

    private static Func<bool>? GraphEpoch(Function fn)
    {
        Block[] blocks = fn.Blocks.ToArray(); var checks = new List<Func<bool>>();
        int nextId = fn.NextId; ulong address = fn.Address, end = fn.End; string[] problems = fn.Problems.ToArray();
        RegisterModel registers = fn.Regs;
        var parameters = fn.Params.ToArray(); var stack = fn.StackParams.ToArray(); var regions = fn.TryRegions.ToArray();
        checks.Add(() => fn.NextId == nextId && fn.Address == address && fn.End == end && ReferenceEquals(fn.Regs, registers) &&
            fn.Blocks.SequenceEqual(blocks) &&
            fn.Problems.SequenceEqual(problems) && fn.Params.SequenceEqual(parameters) && fn.StackParams.SequenceEqual(stack) &&
            fn.TryRegions.SequenceEqual(regions));
        foreach (var region in regions)
        {
            int index = region.Index, outer = region.Outer; ulong funclet = region.Funclet;
            checks.Add(() => region.Index == index && region.Outer == outer && region.Funclet == funclet);
        }
        var nodes = new HashSet<Node>(); var queue = new Queue<Node>(parameters.Select(p => p.Value).Concat(stack.Select(p => p.Value)));
        foreach (Block b in blocks)
        {
            ulong start = b.Start, finish = b.End; int scope = b.Scope;
            Node[] phis = b.Phis.ToArray(), body = b.Nodes.ToArray(); Block[] preds = b.Preds.ToArray(), succs = b.Succs.ToArray();
            checks.Add(() => b.Start == start && b.End == finish && b.Scope == scope && b.Phis.SequenceEqual(phis) &&
                b.Nodes.SequenceEqual(body) && b.Preds.SequenceEqual(preds) && b.Succs.SequenceEqual(succs));
            foreach (Node n in phis.Concat(body)) queue.Enqueue(n);
        }
        while (queue.TryDequeue(out var n))
        {
            if (!nodes.Add(n)) continue;
            if (nodes.Count > 32000) return null;
            Node[] inputs = n.In, values = [.. inputs]; Op op = n.Op; VT type = n.Type; long imm = n.Imm;
            object? aux = n.Aux; Block? block = n.Block; ulong pc = n.Addr; bool dead = n.Dead;
            checks.Add(() => n.Op == op && n.Type == type && n.Imm == imm && ReferenceEquals(n.Aux, aux) &&
                ReferenceEquals(n.Block, block) && n.Addr == pc && n.Dead == dead && ReferenceEquals(n.In, inputs) && inputs.SequenceEqual(values));
            if (aux is CallInfo c)
            {
                ulong target = c.Target; bool indirect = c.Indirect, noReturn = c.NoReturn; string? intrinsic = c.Intrinsic;
                ArgSlot[] slots = c.Slots.ToArray();
                checks.Add(() => c.Target == target && c.Indirect == indirect && c.NoReturn == noReturn &&
                    c.Intrinsic == intrinsic && c.Slots.SequenceEqual(slots));
            }
            foreach (Node value in inputs) queue.Enqueue(value);
        }
        return () => checks.All(check => check());
    }
}
