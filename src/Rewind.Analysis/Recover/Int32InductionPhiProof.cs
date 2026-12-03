using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

// A zero-based native W-register induction variable is a concrete Int32 bit-vector. This
// witness does not give arbitrary phi-local type annotations the status of declared owners.
internal sealed class Int32InductionPhiProof
{
    private readonly Function _function;
    private readonly MethodDef _caller;
    private readonly NativeImage _image;
    private readonly Node _call, _physical, _phi, _zero, _step, _one;
    private readonly Block _header, _preheader, _latch, _callBlock;
    private readonly CallInfo _info;
    private readonly Block[] _blocks;
    private readonly ulong _functionStart, _functionEnd, _headerStart, _preStart, _preEnd, _latchStart, _latchEnd;
    private readonly ulong _callPc, _physicalPc, _stepPc, _callStart, _callEnd;
    private readonly int _seedArm, _argumentPosition;
    private readonly (ulong Pc, uint Word)[] _native;

    private Int32InductionPhiProof(Function function, MethodDef caller, NativeImage image, Node call,
        Node physical, Node phi, int seedArm, int argumentPosition, ulong seedPc)
    {
        _function = function; _caller = caller; _image = image; _call = call; _physical = physical; _phi = phi;
        _header = phi.Block!; _seedArm = seedArm; _zero = phi.In[seedArm]; _step = phi.In[1 - seedArm];
        _one = _step.In[1]; _preheader = _header.Preds[seedArm]; _latch = _header.Preds[1 - seedArm];
        _callBlock = call.Block!; _info = (CallInfo)call.Aux!; _argumentPosition = argumentPosition;
        _blocks = [.. function.Blocks]; _functionStart = function.Address; _functionEnd = function.End;
        _headerStart = _header.Start; _preStart = _preheader.Start; _preEnd = _preheader.End;
        _latchStart = _latch.Start; _latchEnd = _latch.End;
        _callPc = call.Addr; _physicalPc = physical.Addr; _stepPc = _step.Addr;
        _callStart = _callBlock.Start; _callEnd = _callBlock.End;
        _native = Enumerable.Range(0, checked((int)((_preEnd - seedPc) / 4)))
            .Select(i => seedPc + (ulong)i * 4)
            .Concat([_physicalPc, _stepPc, _stepPc + 4, _callPc]).Distinct()
            .Select(pc => (Pc: pc, Word: image.U32(pc))).ToArray();
    }

    internal static Int32InductionPhiProof? Create(Function function, MethodDef caller, NativeImage image,
        Node call, Node physical, Node phi)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 || !ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            caller.Address == 0 ||
            caller.Address != function.Address || function.End <= function.Address || function.TryRegions.Count != 0 ||
            function.Blocks.Count is 0 or > 256 || function.Blocks.Sum(b => b.Nodes.Count + b.Phis.Count) > 4096 ||
            function.Blocks.Sum(b => b.Preds.Count + b.Succs.Count) > 4096 ||
            call is not { Op: Op.Call, Dead: false, Block: { Scope: < 0 },
                Aux: CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } info } ||
            info.Slots.Count != call.In.Length ||
            physical is not { Op: Op.ZExt, Type: VT.I64, Dead: false, Imm: 0, Aux: null, In.Length: 1 } ||
            !ReferenceEquals(physical.In[0], phi) || !ReferenceEquals(physical.Block, call.Block) ||
            phi is not { Op: Op.Phi, Type: VT.I32, Dead: false, Imm: 0, Aux: null, In.Length: 2,
                Block: { Scope: < 0, Preds.Count: 2 } header } || !header.Phis.Contains(phi) ||
            header.Preds.Distinct().Count() != 2) return null;
        int position = -1;
        for (int i = 0; i < call.In.Length; i++)
            if (ReferenceEquals(call.In[i], physical))
            {
                if (position >= 0 || info.Slots[i] is not { Kind: ArgSlotKind.IntReg, Index: >= 1 and <= 7 }) return null;
                position = info.Slots[i].Index;
            }
        if (position < 0) return null;
        for (int seed = 0; seed < 2; seed++)
        {
            Node zero = phi.In[seed], step = phi.In[1 - seed];
            Block preheader = header.Preds[seed], latch = header.Preds[1 - seed];
            if (!Constant(zero, 0) || step is not { Op: Op.Add, Type: VT.I32, Dead: false,
                    Imm: 0, Aux: null, In.Length: 2 } || !ReferenceEquals(step.In[0], phi) ||
                !Constant(step.In[1], 1) || !ReferenceEquals(step.Block, latch) ||
                !Executable(image, step.Addr, function) || !Executable(image, step.Addr + 4, function) ||
                !Executable(image, physical.Addr, function) || !Executable(image, call.Addr, function) ||
                physical.Addr + 4 != call.Addr || physical.Addr < call.Block!.Start || call.Addr + 4 > call.Block.End ||
                step.Addr != latch.Start || step.Addr + 8 != latch.End)
                continue;
            uint increment = image.U32(step.Addr);
            int counter = (int)(increment & 31);
            if (counter is < 19 or > 28 || increment != (0x11000400u | (uint)(counter << 5) | (uint)counter) ||
                image.U32(physical.Addr) != (0x2A0003E0u | (uint)(counter << 16) | (uint)position) ||
                A64Decoder.Decode(image.U32(step.Addr + 4), step.Addr + 4) is not { Op: A64Op.B, Target: var target } ||
                target != header.Start || A64Decoder.Decode(image.U32(call.Addr), call.Addr).Op != A64Op.Blr ||
                !ZeroSeed(image, function, preheader, counter, out ulong seedPc)) continue;
            var proof = new Int32InductionPhiProof(function, caller, image, call, physical, phi, seed, position, seedPc);
            if (proof.IsCurrent()) return proof;
        }
        return null;
    }

    private static bool Constant(Node node, long value) => node is
        { Op: Op.Const, Type: VT.I32, Dead: false, Aux: null, In.Length: 0 } && node.Imm == value;

    private static bool Executable(NativeImage image, ulong pc, Function function) =>
        (pc & 3) == 0 && pc >= function.Address && pc < function.End && function.End - pc >= 4 && image.IsMapped(pc, 4) &&
        image.SectionAt(pc) is { IsExecutable: true } section && pc + 4 <= section.End;

    private static bool ZeroSeed(NativeImage image, Function function, Block preheader, int counter, out ulong pc)
    {
        pc = 0;
        if (preheader.End <= preheader.Start || preheader.End - preheader.Start > 256 ||
            preheader.End % 4 != 0 || preheader.Start % 4 != 0) return false;
        for (ulong at = preheader.End - 4; at >= preheader.Start; at -= 4)
        {
            if (!Executable(image, at, function)) return false;
            uint word = image.U32(at);
            if (word == (0x2A1F03E0u | (uint)counter) || word == (0x52800000u | (uint)counter))
            { pc = at; return true; }
            A64Instruction instruction = A64Decoder.Decode(word, at);
            // The seed is after any metadata-init branch/call. Following native loads/stores
            // remain at their original positions; none may redefine this integer register.
            if (instruction.Rd == counter || instruction.Ra == counter || instruction.SetFlags ||
                (instruction.Rn == counter && instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex) ||
                instruction.Op is not (A64Op.Nop or A64Op.Adr or A64Op.Adrp or A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp))
                return false;
            if (at == preheader.Start) break;
        }
        return false;
    }

    internal bool IsCurrent()
    {
        if (_image.Arch != CpuArch.Arm64 || _image.PointerSize != 8 || !ReferenceEquals(_function.Regs, RegisterModel.Arm64) ||
            _caller.Address != _functionStart || _function.Address != _functionStart || _function.End != _functionEnd ||
            !_function.Blocks.SequenceEqual(_blocks) || _function.TryRegions.Count != 0 ||
            _blocks.Sum(b => b.Nodes.Count + b.Phis.Count) > 4096 ||
            _blocks.Sum(b => b.Preds.Count + b.Succs.Count) > 4096 ||
            _header.Start != _headerStart || _preheader.Start != _preStart || _preheader.End != _preEnd ||
            _latch.Start != _latchStart || _latch.End != _latchEnd ||
            _call.Addr != _callPc || _physical.Addr != _physicalPc || _step.Addr != _stepPc ||
            !ReferenceEquals(_physical.Block, _callBlock) || _callBlock.Start != _callStart || _callBlock.End != _callEnd ||
            _native.Any(w => !Executable(_image, w.Pc, _function) || _image.U32(w.Pc) != w.Word) ||
            !ReferenceEquals(_call.Block, _callBlock) || _call.Dead || _call.Op != Op.Call || !ReferenceEquals(_call.Aux, _info) ||
            !_info.Indirect || _info.Intrinsic != null || _info.NoReturn || _info.Slots.Count != _call.In.Length ||
            _callBlock.Nodes.Count(n => ReferenceEquals(n, _call)) != 1 ||
            _callBlock.Nodes.IndexOf(_physical) < 0 || _callBlock.Nodes.IndexOf(_physical) >= _callBlock.Nodes.IndexOf(_call) ||
            _physical.Op != Op.ZExt || _physical.Type != VT.I64 || _physical.Dead || _physical.Aux != null ||
            _physical.Imm != 0 || _physical.In.Length != 1 || !ReferenceEquals(_physical.In[0], _phi) ||
            _phi.Op != Op.Phi || _phi.Type != VT.I32 || _phi.Dead || _phi.Aux != null || _phi.Imm != 0 ||
            _phi.In.Length != 2 || !_header.Phis.Contains(_phi) || !ReferenceEquals(_phi.Block, _header) ||
            !ReferenceEquals(_phi.In[_seedArm], _zero) || !ReferenceEquals(_phi.In[1 - _seedArm], _step) ||
            !Constant(_zero, 0) || !Constant(_one, 1) ||
            _step.Op != Op.Add || _step.Type != VT.I32 || _step.Dead || _step.Aux != null || _step.Imm != 0 ||
            _step.In.Length != 2 || !ReferenceEquals(_step.In[0], _phi) || !ReferenceEquals(_step.In[1], _one) ||
            !ReferenceEquals(_step.Block, _latch) || _latch.Nodes.Count != 2 || !ReferenceEquals(_latch.Nodes[0], _step) ||
            _header.Preds.Count != 2 || !ReferenceEquals(_header.Preds[_seedArm], _preheader) ||
            !ReferenceEquals(_header.Preds[1 - _seedArm], _latch) || ReferenceEquals(_preheader, _latch) ||
            _header.Scope != -1 || _preheader.Scope != -1 || _latch.Scope != -1 || _callBlock.Scope != -1 ||
            _preheader.Terminator is not { Op: Op.Jump, Dead: false } || _preheader.Succs.Count != 1 ||
            !ReferenceEquals(_preheader.Succs[0], _header) || _latch.Terminator is not { Op: Op.Jump, Dead: false } ||
            _latch.Succs.Count != 1 || !ReferenceEquals(_latch.Succs[0], _header)) return false;
        int uses = 0;
        for (int i = 0; i < _call.In.Length; i++)
            if (ReferenceEquals(_call.In[i], _physical))
            {
                uses++;
                if (_info.Slots[i] != new ArgSlot(ArgSlotKind.IntReg, _argumentPosition)) return false;
            }
        if (uses != 1 || _blocks.Distinct().Count() != _blocks.Length ||
            _blocks.Sum(b => b.Nodes.Count(n => ReferenceEquals(n, _step) || ReferenceEquals(n, _physical) || ReferenceEquals(n, _call)) +
                b.Phis.Count(n => ReferenceEquals(n, _phi))) != 4 ||
            _blocks.Any(b => b.Scope != -1 || b.Preds.Any(p => !_blocks.Contains(p) || !p.Succs.Contains(b)) ||
                b.Succs.Any(s => !_blocks.Contains(s) || !s.Preds.Contains(b)))) return false;
        var cfg = new Cfg(_function);
        return cfg.IsReachable(_callBlock) && cfg.Dominates(_preheader, _header) &&
            cfg.Dominates(_header, _callBlock) && cfg.Dominates(_header, _latch) && !cfg.Dominates(_header, _preheader);
    }
}

public sealed partial class HirBuilder
{
    private bool Int32InductionDispatchArgument(Node physical, Node origin, TypeSig expected)
    {
        if (!_building || _peeking != 0 || !ReferenceEquals(expected, _int) ||
            !ReferenceEquals(_h.Method, _method) || !ReferenceEquals(_l.Method, _method) || !ReferenceEquals(_l.Function, _fn) ||
            _node is not { Op: Op.Call } call ||
            !_m.MethodsByAddress.TryGetValue(_fn.Address, out var callers) || callers.Count != 1 || !ReferenceEquals(callers[0], _method) ||
            !_phiVar.TryGetValue(origin, out HVar? variable) || variable.AddressTaken ||
            !ReferenceEquals(variable.Type, _int) || !_h.Locals.Contains(variable) ||
            !_phiOfVar.TryGetValue(variable, out Node? definition) || !ReferenceEquals(definition, origin) ||
            !_sem.TryGetValue(origin, out Sem? meaning) || meaning is not SVal { Expr: HLocal local } ||
            !ReferenceEquals(local.Variable, variable) || local.Type != null && !ReferenceEquals(local.Type, _int) ||
            Int32InductionPhiProof.Create(_fn, _method, _m.Image, call, physical, origin) is not { } proof) return false;
        if (!proof.IsCurrent() || !ReferenceEquals(local.Variable, variable) || variable.AddressTaken ||
            !ReferenceEquals(variable.Type, _int)) return false;
        if (local.Type == null)
        {
            // DeclarePhis gives an untyped I32 merge an Int32 variable but initially leaves
            // its expression annotation absent. int-to-int input copies do not request a
            // refinement. Only this complete native/CFG proof may request the usual rebuild;
            // the current pass still refuses the call and never edits a live annotation.
            if (_knownPhiTypes?.ContainsKey(origin) == true ||
                PhiTypes.TryGetValue(origin, out TypeSig? pending) && !ReferenceEquals(pending, _int)) return false;
            PhiTypes[origin] = _int;
            PhiTypesRefined = true;
            return false;
        }
        // ValueFor keeps the exact existing phi local and the native low-32-bit argument conversion.
        // No expression, producer, phi edge, branch or original effect is moved or synthesized.
        return ReferenceEquals(local.Type, _int);
    }
}
