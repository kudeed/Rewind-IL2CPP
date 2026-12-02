using System.Security.Cryptography;
using System.Text;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// Complete native copies of a non-generic, parameterless value-type instance method returning a
/// two-register value. Equality is after the existing managed metadata-initialization lowering:
/// both fully checked initialization paths resolve the same usage slots in the same order, so their
/// compiler-generated latch tests select the ready edge under that established contract. Every payload
/// instruction, control edge and effect must match. This is not equality for arbitrary writes to native
/// runtime bookkeeping. No receiver-kind inference or managed body is manufactured by this proof.
/// </summary>
internal sealed class Arm64ManagedOutlineCopies(ProgramAnalysis program)
{
    internal sealed record Evidence(ulong Candidate, ulong Original, string CandidateSha256,
        string OriginalSha256, ulong CandidateFlag, ulong OriginalFlag, ulong[] InitializationSlots,
        ulong[] IgnoredMethodInfoWrites, string Comparison);
    private sealed record Description(ulong Address, string Key, string Hash, ulong Flag,
        ulong FlagLoad, ulong FlagStore, ulong[] Slots, ulong[] IgnoredWrites);
    private sealed record Guard(int Page, int Load, int Branch, int Store, ulong Flag, ulong[] Slots);
    private readonly record struct InputProof(bool Ignored, bool WrittenOnEveryReturn);
    private readonly object _gate = new();
    private readonly Dictionary<ulong, MethodDef?> _resolved = [];
    private readonly Dictionary<ulong, Evidence> _evidence = [];
    private readonly Dictionary<ulong, A64Instruction[]?> _bodies = [];
    private readonly Dictionary<(ulong, byte), InputProof> _inputs = [];
    private Dictionary<string, List<(MethodDef Method, Description Body)>>? _listed;
    private Arm64CompleteHelperBodies? _complete;

    internal IReadOnlyDictionary<ulong, Evidence> EvidenceOfCopies => _evidence;

    internal MethodDef? Resolve(ulong address)
    {
        if (program.Model.Image is not ElfImage || program.Model.Image.Arch != CpuArch.Arm64 ||
            Environment.GetEnvironmentVariable("REWIND_NO_PROVEN_OUTLINE_COPIES") != null ||
            program.Context.IsManaged(address) || program.Helpers.At(address) != null) return null;
        lock (_gate)
        {
            if (_resolved.TryGetValue(address, out MethodDef? cached)) return cached;
            _resolved[address] = null;
            if (Describe(address) is not { } copy) return null;
            EnsureListed();
            if (!_listed!.TryGetValue(copy.Key, out var matches) || matches.Count != 1) return null;
            var (method, own) = matches[0];
            if (method.Address == address) return null;
            // The recovered managed call supplies its own MethodInfo. Both physical entries must
            // ignore incoming x1 and define the observable pair-return lane on every return.
            InputProof ownInput = EntryInput(method.Address, 1, 0, []);
            InputProof copyInput = EntryInput(address, 1, 0, []);
            if (!ownInput.Ignored || !ownInput.WrittenOnEveryReturn ||
                !copyInput.Ignored || !copyInput.WrittenOnEveryReturn) return null;
            _evidence[address] = new Evidence(address, method.Address, copy.Hash, own.Hash,
                copy.Flag, own.Flag, copy.Slots, copy.IgnoredWrites,
                "complete ordered payload instructions/edges after existing managed metadata initialization lowering; exact metadata-init identities/order; independently unread hidden argument");
            return _resolved[address] = method;
        }
    }

    private void EnsureListed()
    {
        if (_listed != null) return;
        _listed = [];
        foreach (var (address, methods) in program.Model.MethodsByAddress)
        {
            if (methods.Count != 1 || program.Model.InstsByAddress.ContainsKey(address)) continue;
            MethodDef method = methods[0];
            if (method.IsStatic || method.IsAbstract || method.GenericParameters.Length != 0 ||
                method.DeclaringType.GenericParameters.Length != 0 || !method.DeclaringType.IsValueType ||
                method.DeclaringType.IsEnum || method.Parameters.Length != 0 ||
                method.ReturnType.ContainsGenericParameter ||
                (method.DeclaringType.Flags & 0x5000) != 0) continue;
            MethodAbi abi = program.Abi.For(method, [], []);
            if (!abi.Known || abi.Return != ReturnKind.StructInRegisterPair || abi.ReturnBuffer != null ||
                abi.ReturnSize is < 9 or > 16 || abi.Params.Count != 2 ||
                abi.Params[0] is not { Role: ParamRole.This, Pass: PassKind.Integer, Position: 0, Count: 1 } ||
                abi.Params[1] is not { Role: ParamRole.MethodInfo, Pass: PassKind.Integer, Position: 1, Count: 1 })
                continue;
            if (Describe(address) is not { } own) continue;
            if (!_listed.TryGetValue(own.Key, out var list)) _listed[own.Key] = list = [];
            list.Add((method, own));
        }
    }

    /// <summary>A real no-LSDA FDE, unique immutable native extent, and no hidden interior entry.</summary>
    private A64Instruction[]? Body(ulong address)
    {
        if (_bodies.TryGetValue(address, out var cached)) return cached;
        _bodies[address] = null;
        if (program.Model.Image is not ElfImage image ||
            !image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) ||
            range.End - range.Start is < 4 or > 1024 || (range.End - range.Start) % 4 != 0) return null;
        _complete ??= new Arm64CompleteHelperBodies(image, _ => false, program.Context.FunctionStarts);
        if (!_complete.Sizes.TryGetValue(address, out int size) || (ulong)size != range.End - range.Start)
            return null;
        A64Instruction[] body = _complete.Body(address);
        if (body.Length * 4 != size || body.Any(i => i.Op is A64Op.Invalid or A64Op.Unknown)) return null;
        return _bodies[address] = body;
    }

    private Description? Describe(ulong address)
    {
        if (Body(address) is not { Length: >= 16 and <= 128 } body ||
            Arm64OutlinedBody.Read(program.Context, address) is not { } cfg ||
            cfg.Limit != address + (ulong)body.Length * 4 ||
            MetadataGuard(body) is not { } guard) return null;

        var removed = new HashSet<ulong>();
        for (int n = 0; n + 1 < body.Length; n++)
        {
            A64Instruction zero = body[n], call = body[n + 1];
            if (zero.Op != A64Op.Orr || !zero.Is64 || zero.Rn != A64Instruction.Zr ||
                zero.Rm != A64Instruction.Zr || zero.Amount != 0 || zero.Rd > 7 || call.Op != A64Op.Bl)
                continue;
            if (!ExactMethodInfoArgument(call.Target, zero.Rd)) continue;
            // The incoming register must be independently unread and overwritten on every return.
            // Merely calling it a hidden argument is not a proof that native code ignores it.
            InputProof input = EntryInput(call.Target, zero.Rd, 0, []);
            if (!input.Ignored || !input.WrittenOnEveryReturn ||
                body.Any(i => i.IsBranch && i.Target == zero.Address)) continue;
            removed.Add(zero.Address);
        }

        var ordinal = new Dictionary<ulong, int>();
        foreach (A64Instruction i in body)
            if (!removed.Contains(i.Address)) ordinal.Add(i.Address, ordinal.Count);
        var key = new StringBuilder();
        for (int n = 0; n < body.Length; n++)
        {
            A64Instruction i = body[n];
            if (removed.Contains(i.Address)) continue;
            uint word = i.Word;
            string extra = "";
            if (n == guard.Page)
            {
                word &= 0x9F00001F;
                extra = "private-metadata-latch-page";
            }
            else if (n == guard.Load || n == guard.Store)
            {
                word &= 0xFFC003FF;
                extra = "private-metadata-latch-byte";
            }
            else if (n == guard.Branch)
            {
                if (!ordinal.TryGetValue(i.Target, out int target)) return null;
                key.Append("metadata-ready:").Append(i.Rd).Append(':').Append(target).Append('|');
                continue;
            }
            else switch (i.Op)
            {
                case A64Op.Adr or A64Op.Adrp:
                    word &= 0x9F00001F; extra = "absolute:" + i.Target.ToString("X"); break;
                case A64Op.LdrLit:
                    word &= 0xFF00001F; extra = "absolute:" + i.Target.ToString("X"); break;
                case A64Op.B or A64Op.Bl:
                    word &= 0xFC000000;
                    extra = ordinal.TryGetValue(i.Target, out int branch) ? "inside:" + branch : "absolute:" + i.Target.ToString("X");
                    break;
                case A64Op.BCond or A64Op.Cbz or A64Op.Cbnz:
                    word &= 0xFF00001F;
                    if (!ordinal.TryGetValue(i.Target, out int condition)) return null;
                    extra = "inside:" + condition; break;
                case A64Op.Tbz or A64Op.Tbnz:
                    word &= 0xFFF8001F;
                    if (!ordinal.TryGetValue(i.Target, out int bit)) return null;
                    extra = "inside:" + bit; break;
            }
            key.Append(word.ToString("X8")).Append(':').Append(extra).Append('|');
        }
        // Exact strings, not a probabilistic hash, decide equality. Hashes below are evidence only.
        return new Description(address, key.ToString(),
            Convert.ToHexString(SHA256.HashData(program.Model.Image.Span(address, body.Length * 4))).ToLowerInvariant(),
            guard.Flag, body[guard.Load].Address, body[guard.Store].Address, guard.Slots, removed.Order().ToArray());
    }

    private Guard? MetadataGuard(A64Instruction[] body)
    {
        NativeImage image = program.Model.Image;
        for (int loadAt = 1; loadAt < Math.Min(body.Length - 5, 12); loadAt++)
        {
            A64Instruction page = body[loadAt - 1], load = body[loadAt];
            if (page.Op != A64Op.Adrp || page.Rd is < 19 or > 28 ||
                load.Op != A64Op.Ldr || load.Vector || load.Signed || load.Size != 1 ||
                load.Is64 || load.Rn != page.Rd || load.Rd > 17 || load.Mode != A64Mode.Offset ||
                (load.Word & 0xFFC00000) != 0x39400000 || load.Imm < 0) continue;
            ulong flag = page.Target + (ulong)load.Imm;
            var sections = image.Sections.Where(s => s.Contains(flag)).ToArray();
            if (sections.Length != 1 || sections[0].Flags != (SectionFlags.Read | SectionFlags.Write | SectionFlags.ZeroFill) ||
                !image.IsMapped(flag) || image.U8(flag) != 0 || program.Model.ResolveUsageSlot(flag) != null ||
                image.Exports.Values.Contains(flag) || image.Symbols.ContainsKey(flag)) continue;
            int branchAt = loadAt + 1;
            // A saved receiver copy may sit between the byte load and its test; no other operation moves.
            if (branchAt < body.Length && body[branchAt].Op == A64Op.Orr && body[branchAt].Is64 &&
                body[branchAt].Rn == A64Instruction.Zr && body[branchAt].Amount == 0 &&
                body[branchAt].Rm != load.Rd && body[branchAt].Rm != page.Rd &&
                body[branchAt].Rd != load.Rd && body[branchAt].Rd != page.Rd) branchAt++;
            A64Instruction branch = body[branchAt];
            bool wholeByte = branch.Op == A64Op.Cbnz && !branch.Is64 && branch.Rd == load.Rd;
            bool lowBit = branch.Op == A64Op.Tbnz && branch.Imm == 0 && branch.Rd == load.Rd;
            if ((!wholeByte && !lowBit) || branch.Target <= branch.NextAddress ||
                branch.Target > body[^1].Address || (branch.Target - body[0].Address) % 4 != 0) continue;
            int readyAt = (int)((branch.Target - body[0].Address) / 4);
            int at = branchAt + 1;
            var slots = new List<ulong>();
            while (at + 2 < readyAt && body[at].Op == A64Op.Adrp)
            {
                A64Instruction p = body[at], l = body[at + 1], c = body[at + 2];
                if (p.Rd != 0 || l.Op != A64Op.Ldr || l.Vector || !l.Is64 || l.Size != 8 ||
                    l.Signed || l.Rd != 0 || l.Rn != 0 || l.Mode != A64Mode.Offset ||
                    l.Imm < 0 || c.Op != A64Op.Bl || !MetadataInitializer(c.Target) ||
                    !MetadataGotLoad.TryResolve(image, p.Target + (ulong)l.Imm,
                        slot => program.Model.ResolveUsageSlot(slot) != null, out ulong slot)) return null;
                slots.Add(slot);
                if (slots.Count > 4) return null;
                at += 3;
            }
            if (slots.Count == 0 || readyAt != at + 2) continue;
            A64Instruction one = body[at], store = body[at + 1];
            if (one.Op != A64Op.MovZ || one.Is64 || one.Rd != load.Rd || one.Imm != 1 ||
                one.Amount != 0 || store.Op != A64Op.Str || store.Vector || store.Size != 1 ||
                store.Rd != load.Rd || store.Rn != page.Rd || store.Imm != load.Imm ||
                store.Mode != A64Mode.Offset || (store.Word & 0xFFC00000) != 0x39000000) continue;

            // The latch address cannot escape or address other memory. Both the ready flag value and
            // private page register are killed before any payload observation. No branch enters the cold arm.
            if (body.Any(i => i.IsBranch && i.Address != branch.Address &&
                i.Target >= body[branchAt + 1].Address && i.Target < branch.Target)) continue;
            bool bad = false;
            for (int i = loadAt; i < readyAt; i++)
            {
                if (i == loadAt || i == at + 1 || body[i].Op == A64Op.Bl && MetadataInitializer(body[i].Target)) continue;
                if (Reads(body[i], page.Rd) != false || A64Cfg.Writes(body[i], page.Rd)) { bad = true; break; }
            }
            if (bad || !UnusedUntilWrite(body, readyAt, page.Rd) || !UnusedUntilWrite(body, readyAt, load.Rd))
                continue;
            // Same semantic boundary as Normalizer.RemoveNoOpHelpers/RemoveInitFlagStores: managed
            // metadata resolution owns these exact initialization operations. Its existing lowering
            // substitutes one for this generated byte read, so CBNZ and TBNZ bit zero select the same
            // ready edge. Both complete initializer sequences/order still participate in comparison.
            // This does not assert arbitrary native-memory equivalence or erase a payload effect.
            return new Guard(loadAt - 1, loadAt, branchAt, at + 1, flag, slots.ToArray());
        }
        return null;
    }

    private bool MetadataInitializer(ulong address) =>
        program.Helpers.At(address) is { Kind: HelperKind.MetadataInit, IntArgs: 1, FloatArgs: 0,
            ReturnsValue: false, NoReturn: false, BufferFirst: false };

    private bool ExactMethodInfoArgument(ulong address, byte register)
    {
        if (!program.Model.MethodsByAddress.TryGetValue(address, out var methods) || methods.Count != 1 ||
            program.Model.InstsByAddress.ContainsKey(address)) return false;
        MethodDef method = methods[0];
        if (method.IsAbstract || method.GenericParameters.Length != 0 ||
            method.DeclaringType.GenericParameters.Length != 0) return false;
        MethodAbi abi = program.Abi.For(method, [], []);
        return abi.Known && abi.Params.Count != 0 &&
            abi.Params[^1] is { Role: ParamRole.MethodInfo, Pass: PassKind.Integer, Count: 1 } info &&
            program.Abi.Regs.IntRegisterOf(info.Position) == register;
    }

    // A conservative read-before-write proof, independently bounded at each exact native entry.
    // Calls do not automatically kill caller-saved registers: an ignored input may physically survive.
    // Only an explicit write, or the same proof on every callee return, establishes the kill.
    private InputProof EntryInput(ulong address, byte register, int depth, HashSet<(ulong, byte)> active)
    {
        var id = (address, register);
        if (_inputs.TryGetValue(id, out InputProof known)) return known;
        if (depth >= 8 || !active.Add(id)) return default;
        if (Body(address) is not { } body) { active.Remove(id); return default; }
        var memo = new Dictionary<int, InputProof>();
        var visiting = new HashSet<int>();
        InputProof Walk(int at)
        {
            if (at < 0 || at >= body.Length) return default;
            if (memo.TryGetValue(at, out var cached)) return cached;
            if (!visiting.Add(at)) return default; // unproved loop-carried physical input
            A64Instruction i = body[at];
            InputProof result;
            if (i.Op == A64Op.Bl)
            {
                HelperInfo? helper = program.Helpers.At(i.Target);
                InputProof callee;
                if (helper is { IntArgs: 1, FloatArgs: 0, NoReturn: false, BufferFirst: false } &&
                    helper.Kind is HelperKind.MetadataInit or HelperKind.ClassInit or HelperKind.ClassInitSlow or HelperKind.ObjectNew &&
                    register >= 1)
                    callee = new InputProof(true, false); // its unused physical input may survive the call
                else callee = EntryInput(i.Target, register, depth + 1, active);
                result = !callee.Ignored ? default : callee.WrittenOnEveryReturn ? new(true, true) : Walk(at + 1);
            }
            else if (Reads(i, register) != false) result = default;
            else if (A64Cfg.Writes(i, register)) result = new(true, true);
            else if (i.Op == A64Op.Ret) result = new(true, false);
            else if (i.Op == A64Op.B)
                result = Inside(i.Target) is int next && next >= 0 ? Walk(next) : EntryInput(i.Target, register, depth + 1, active);
            else if (i.Op is A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz)
            {
                InputProof a = Walk(Inside(i.Target)), b = Walk(at + 1);
                result = new(a.Ignored && b.Ignored, a.WrittenOnEveryReturn && b.WrittenOnEveryReturn);
            }
            else result = Walk(at + 1);
            visiting.Remove(at); memo[at] = result; return result;
        }
        int Inside(ulong target) => target >= address && target <= body[^1].Address &&
            (target - address) % 4 == 0 ? (int)((target - address) / 4) : -1;
        InputProof proof = Walk(0);
        active.Remove(id);
        _inputs[id] = proof;
        return proof;
    }

    private static bool UnusedUntilWrite(A64Instruction[] body, int start, byte register)
    {
        // The ready edge may first branch on the receiver. Every successor must overwrite the
        // bookkeeping value before a physical read; a branch on another register is not a use.
        var memo = new Dictionary<int, bool>();
        var visiting = new HashSet<int>();
        int steps = 0;
        bool Walk(int at)
        {
            if (at < 0 || at >= body.Length || ++steps > 256) return false;
            if (memo.TryGetValue(at, out bool old)) return old;
            if (!visiting.Add(at)) return false;
            A64Instruction i = body[at];
            bool good;
            if (i.IsCall || Reads(i, register) != false) good = false;
            else if (A64Cfg.Writes(i, register)) good = true;
            else if (i.Op is A64Op.Ret or A64Op.Br) good = false;
            else if (i.Op == A64Op.B) good = Walk(Target(i.Target));
            else if (i.Op is A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz)
                good = Walk(Target(i.Target)) && Walk(at + 1);
            else good = Walk(at + 1);
            visiting.Remove(at); memo[at] = good; return good;
        }
        int Target(ulong address) => address >= body[0].Address && address <= body[^1].Address &&
            (address - body[0].Address) % 4 == 0 ? (int)((address - body[0].Address) / 4) : -1;
        return Walk(start);
    }

    /// <summary>Null means unsupported physical read semantics, never "does not read".</summary>
    private static bool? Reads(A64Instruction i, byte register)
    {
        return i.Op switch
        {
            A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN or A64Op.Nop or A64Op.B or A64Op.BCond => false,
            A64Op.MovK => i.Rd == register,
            A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm or
                A64Op.Sbfm or A64Op.Ubfm => i.Rn == register,
            A64Op.Bfm => i.Rn == register || i.Rd == register,
            A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt or A64Op.And or A64Op.Orr or
                A64Op.Eor or A64Op.Bic or A64Op.Orn or A64Op.Eon or A64Op.Csel or A64Op.Csinc or
                A64Op.Csinv or A64Op.Csneg => i.Rn == register || i.Rm == register,
            A64Op.Ldr or A64Op.Ldp => i.Rn == register || i.Mode == A64Mode.RegOffset && i.Rm == register,
            A64Op.Str => i.Rn == register || i.Mode == A64Mode.RegOffset && i.Rm == register || !i.Vector && i.Rd == register,
            A64Op.Stp => i.Rn == register || !i.Vector && (i.Rd == register || i.Ra == register),
            A64Op.LdrLit => false,
            A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz => i.Rd == register,
            A64Op.Ret => i.Rn == register,
            // A BL has its own exact helper/body proof; BLR and opaque operations are rejected.
            _ => null,
        };
    }
}
