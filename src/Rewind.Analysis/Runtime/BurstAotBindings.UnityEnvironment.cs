using System.Buffers.Binary;
using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private sealed class UnityEnvironmentCache
    {
        internal readonly Dictionary<(ulong Mode, ulong Callback), bool> Slots = [];
    }
    private static readonly ConditionalWeakTable<ElfImage, UnityEnvironmentCache> UnityEnvironments = new();

    // BindBurstPackage is an explicit, hashed original Android dependency set. A neighbouring file
    // or a missing long export is never evidence that a numbered AOT library cannot be selected.
    private static bool UnityAotEnvironment(ProgramAnalysis program, ElfImage image,
        A64Instruction[] dispatch, A64Instruction[] aot)
    {
        var burst = program.FrozenBurstInput();
        var package = program.FrozenBurstPackage();
        if (burst == null || package == null || dispatch.Length != 36 || aot.Length != 170 ||
            !ReferenceEquals(program.FrozenUnityInput()?.Image, image) ||
            Body(image, dispatch[0].Address, UnityDispatchRequest) == null ||
            Body(image, aot[0].Address, UnityAotRequest) == null ||
            dispatch[29].Target != aot[0].Address) return false;
        string[] aotLibraries = package.Arm64Libraries.Where(name =>
            Path.GetFileName(name).StartsWith("lib_burst", StringComparison.Ordinal)).ToArray();
        if (aotLibraries is not ["lib/arm64-v8a/lib_burst_generated.so"] ||
            !burst.Image.Exports.TryGetValue("burst.initialize", out ulong initialize) ||
            !burst.Image.IsCodeAddress(initialize)) return false;

        A64Instruction[]? callbackPath = Body(image, dispatch[18].Target, UnityCallbackRequest);
        A64Instruction[]? callback = callbackPath == null ? null
            : Body(image, callbackPath[48].Target, UnityLookupCallback);
        if (callback == null || !UnitySlot(dispatch[11], dispatch[12], 4, out ulong mode) ||
            !UnitySlot(callback[0], callback[1], 8, out ulong lookup) || mode == lookup) return false;
        var slots = UnityEnvironments.GetValue(image, _ => new()).Slots;
        lock (slots)
        {
            var key = (mode, lookup);
            if (!slots.TryGetValue(key, out bool readOnly))
            {
                readOnly = UnityPrivateZeroScalars(image, [(mode, 4), (lookup, 8)]);
                slots[key] = readOnly;
            }
            if (!readOnly) return false;
        }

        // The complete AOT path first loads the fixed logical base, then tries the numbered
        // variants. The package proves that none of those variants exists in this original input.
        // A failed load/lookup therefore produces null, preserving the original managed fallback.
        if (!UnityLiteral(image, aot[19], aot[20], "_burst_generated") ||
            !UnityLiteral(image, aot[48], aot[49], "lib_burst_%d_%d") ||
            aot[36].Target != aot[67].Target) return false;
        A64Instruction[]? loader = Body(image, aot[36].Target, UnityLoadAotLibrary);
        A64Instruction[]? search = Body(image, aot[131].Target, UnityLookupAot);
        if (loader == null || search == null ||
            Body(image, loader[24].Target, UnityLibraryNameEqual) == null) return false;
        A64Instruction[]? append = Body(image, loader[33].Target, UnityLoadAndAppendLibrary);
        A64Instruction[]? open = append == null ? null : Body(image, append[59].Target, UnityDlopenLibrary);
        if (append == null || open == null || !UnityImportedFunction(image, open[11].Target, "dlopen") ||
            !UnityImportedFunction(image, append[65].Target, "dlsym") ||
            search[14].Target != append[65].Target ||
            !UnityLiteral(image, append[62], append[63], "burst.initialize")) return false;

        // LoadAndAppend opens that resolved base path, verifies its initializer and appends the
        // resulting handle at the old vector end. LookupAot starts at element zero and returns on
        // the first nonzero dlsym result. No unbound library may substitute for this base image.
        // Android's platform path resolver is preserved; the explicit package binding identifies
        // its logical provider, rather than claiming that a pathname alone proves code identity.
        return true;
    }

    private static bool UnitySlot(A64Instruction page, A64Instruction load, int bytes, out ulong address)
    {
        address = 0;
        if (page.Op != A64Op.Adrp || load.Op != A64Op.Ldr || load.Vector || load.Signed ||
            load.Mode != A64Mode.Offset || load.Size != bytes || load.Rn != page.Rd || load.Imm < 0)
            return false;
        address = checked(page.Target + (ulong)load.Imm);
        return true;
    }

    private static bool UnityLiteral(ElfImage image, A64Instruction page, A64Instruction add, string expected)
    {
        if (page.Op != A64Op.Adrp || add.Op != A64Op.AddImm || !add.Is64 || add.SetFlags ||
            add.Rn != page.Rd || add.Imm < 0) return false;
        ulong address = checked(page.Target + (ulong)add.Imm);
        bool ReadOnly(ulong at) => image.SectionAt(at) is { IsWritable: false } || image.IsReadOnlyAfterLoad(at);
        return ReadOnly(address) && ReadOnly(checked(address + (ulong)expected.Length)) &&
            image.TryCString(address, expected.Length + 1) == expected;
    }

    private static bool UnityImportedFunction(ElfImage image, ulong address, string name)
    {
        for (int depth = 0; depth < 3; depth++)
        {
            if (image.ImportStubs.TryGetValue(address, out string? imported)) return imported == name;
            if (Body(image, address, InstanceImportThunk) is not { } thunk) return false;
            address = thunk[0].Target;
        }
        return false;
    }
    private static readonly Pattern InstanceImportThunk = new([0x14000000u], [0], [], []);


    // A discarded caller-saved register is not an argument merely because it still holds an ADRP
    // page. Ignore it only when the actual direct callee overwrites it before any possible read.
    // No signature guess, speculative register capture, new Lift or recursive recovery is used.
    private static bool UnityEntryOverwrites(ElfImage image, ulong target, byte register)
    {
        if (!image.TryGetLsdaFreeUnwindRange(target, out FunctionRange range) || range.Chained ||
            range.Start != target || range.End - target > 16384) return false;
        var pending = new Queue<ulong>(); pending.Enqueue(target);
        var seen = new HashSet<ulong>();
        while (pending.TryDequeue(out ulong pc))
        {
            if (!seen.Add(pc)) continue;
            if (seen.Count > 512 || pc < range.Start || pc >= range.End) return false;
            A64Instruction op = A64Decoder.Decode(image.U32(pc), pc);
            bool next = true;
            switch (op.Op)
            {
                case A64Op.Nop or A64Op.Barrier or A64Op.Clrex:
                    break;
                case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN or A64Op.Mrs:
                    if (UnityCoreWrites(op, register)) next = false;
                    break;
                case A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp:
                {
                    bool load = op.Op is A64Op.Ldr or A64Op.Ldp;
                    bool pair = op.Op is A64Op.Ldp or A64Op.Stp;
                    if (op.Rn == register || op.Mode == A64Mode.RegOffset && op.Rm == register ||
                        !load && !op.Vector && (op.Rd == register || pair && op.Ra == register)) return false;
                    if (load && !op.Vector && (op.Rd == register || pair && op.Ra == register)) next = false;
                    break;
                }
                case A64Op.LdrLit:
                    if (!op.Vector && op.Rd == register) next = false;
                    break;
                case A64Op.B:
                    if (op.Target < range.Start || op.Target >= range.End) return false;
                    pending.Enqueue(op.Target); next = false; break;
                case A64Op.BCond:
                    if (op.Target < range.Start || op.Target >= range.End) return false;
                    pending.Enqueue(op.Target); break;
                case A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (op.Rd == register || op.Rn == register ||
                        op.Target < range.Start || op.Target >= range.End) return false;
                    pending.Enqueue(op.Target); break;
                case A64Op.Ret:
                    // Entry x0 may be the result. Other unmodified registers are not observable
                    // as outputs for this narrow discarded x8 scratch case.
                    if (register != 8 || op.Rn == register) return false;
                    next = false; break;
                case A64Op.Bl or A64Op.Blr or A64Op.Br or A64Op.Invalid or A64Op.Unknown or
                    A64Op.Ldxr or A64Op.Stxr or A64Op.Ldaxr or A64Op.Stlxr or A64Op.Ldar or A64Op.Stlr or
                    A64Op.Ldxp or A64Op.Stxp or A64Op.Ldaxp or A64Op.Stlxp or A64Op.Cas or A64Op.Casp or
                    A64Op.Swp or A64Op.LdAdd or A64Op.LdClr or A64Op.LdEor or A64Op.LdSet or
                    A64Op.LdSmax or A64Op.LdSmin or A64Op.LdUmax or A64Op.LdUmin or
                    A64Op.Ld1Lane or A64Op.St1Lane or A64Op.Ld1R or A64Op.Sys or A64Op.Svc or A64Op.Vector:
                    return false;
                case A64Op.Msr:
                    if (op.Rd == register) return false;
                    break;
                default:
                    if ((int)op.Op >= (int)A64Op.FMov)
                    {
                        if (op.Op is A64Op.FMovFromGp or A64Op.FMovFromGpHigh or A64Op.DupGp or A64Op.InsGp or A64Op.Scvtf or A64Op.Ucvtf &&
                            op.Rn == register) return false;
                        if (op.Op is A64Op.FMovToGp or A64Op.FMovToGpHigh or A64Op.FCvtToInt or A64Op.Umov or A64Op.Smov &&
                            op.Rd == register) next = false;
                    }
                    else
                    {
                        if (op.Rn == register || op.Rm == register || op.Ra == register ||
                            (op.Op is A64Op.MovK or A64Op.Bfm) && op.Rd == register) return false;
                        if (UnityCoreWrites(op, register)) next = false;
                    }
                    break;
            }
            if (next) pending.Enqueue(pc + 4);
        }
        return true;
    }

    private static bool UnityPrivateZeroScalars(ElfImage image, (ulong Address, int Size)[] scalars) =>
        UnityPrivateScalarStorage(image, scalars, null, true, null);

    // Callers must authenticate each approved owner's complete original body and the roles of
    // every operation receiving the cell's address or value. Merely listing a function address
    // is insufficient. All other actual users, pointer initializers and exports remain rejected.
    private static bool UnityPrivateScalarDomain(ElfImage image, (ulong Address, int Size)[] scalars,
        Func<FunctionRange, bool> approveCompleteOwner) =>
        UnityPrivateScalarStorage(image, scalars, approveCompleteOwner, false, null);

    // Only actual read-only relative relocations may provide a second address spelling.
    // Include the two address-bearing RELA fields in the same use closure: code cannot obtain
    // an unreviewed alias simply by loading the relocation table instead of the GOT cell.
    private static bool UnityPrivateScalarDomain(ElfImage image, (ulong Address, int Size)[] scalars,
        IReadOnlyCollection<ulong> readOnlyPointerSlots, Func<FunctionRange, bool> approveCompleteOwner)
    {
        var aliases = new Dictionary<ulong, ulong>();
        bool Add(ulong cell, ulong target) => !aliases.TryGetValue(cell, out ulong old)
            ? aliases.TryAdd(cell, target) : old == target;
        foreach (ulong pointer in readOnlyPointerSlots)
        {
            if (!image.TryReadOnlyRelativePointer(pointer, out ulong target, out ulong record) ||
                !scalars.Any(s => s.Size > 0 && target >= s.Address && target - s.Address < (uint)s.Size) ||
                !Add(pointer, target) || !Add(record, pointer) || !Add(record + 16, target)) return false;
        }
        return UnityPrivateScalarStorage(image, scalars, approveCompleteOwner, false, aliases);
    }


    // A mutable source cell is authenticated only at ELF initialization. It stays a scalar in
    // the complete writer domain, never an immutable alias for later loads. Its two read-only
    // RELA address fields are included in the same source-use scan.
    private static bool UnityPrivateInitializedObjectDomain(ElfImage image,
        (ulong Address, int Size)[] objects, IReadOnlyCollection<ulong> readOnlyPointers,
        IReadOnlyCollection<ulong> mutableInitialPointers, Func<FunctionRange, bool> approveCompleteOwner)
    {
        var aliases = new Dictionary<ulong, ulong>();
        var initialValues = new Dictionary<ulong, ulong>();
        bool Inside(ulong target) => objects.Any(o => o.Size > 0 && target >= o.Address &&
            target - o.Address < (uint)o.Size);
        bool Add(ulong slot, ulong target) => !aliases.TryGetValue(slot, out ulong old)
            ? aliases.TryAdd(slot, target) : old == target;
        foreach (ulong slot in readOnlyPointers)
        {
            if (!image.TryReadOnlyRelativePointer(slot, out ulong target, out ulong record) || !Inside(target) ||
                !Add(slot, target) || !Add(record, slot) || !Add(record + 16, target)) return false;
        }
        foreach (ulong slot in mutableInitialPointers)
        {
            if (!objects.Any(o => o.Address == slot && o.Size == 8) || aliases.ContainsKey(slot) ||
                !image.TryInitialRelativePointer(slot, out ulong target, out ulong record) || !Inside(target) ||
                !initialValues.TryAdd(slot, target) || !Add(record, slot) || !Add(record + 16, target)) return false;
        }
        return UnityPrivateScalarStorage(image, objects, approveCompleteOwner, false, aliases, initialValues);
    }

    private static bool UnityPrivateScalarStorage(ElfImage image, (ulong Address, int Size)[] scalars,
        Func<FunctionRange, bool>? approveCompleteOwner, bool requireZero,
        IReadOnlyDictionary<ulong, ulong>? aliases,
        IReadOnlyDictionary<ulong, ulong>? initialPointers = null)
    {
        bool Interior(ulong address)
        {
            foreach (var scalar in scalars)
                if (address >= scalar.Address && address - scalar.Address < (ulong)scalar.Size) return true;
            return false;
        }
        bool Overlap(ulong address, int bytes)
        {
            if (bytes <= 0 || address > ulong.MaxValue - (uint)bytes) return true;
            foreach (var scalar in scalars)
                if (address < scalar.Address + (uint)scalar.Size && scalar.Address < address + (uint)bytes) return true;
            return false;
        }
        bool AliasInterior(ulong address) => aliases != null &&
            aliases.Keys.Any(cell => address >= cell && address - cell < 8);
        bool AliasOverlap(ulong address, int bytes) => aliases != null &&
            (bytes <= 0 || address > ulong.MaxValue - (uint)bytes ||
                aliases.Keys.Any(cell => address < cell + 8 && cell < address + (uint)bytes));
        bool Exposed(ulong address) => Interior(address) || AliasInterior(address);
        bool KnownInitializer(ulong at, ulong value) =>
            aliases != null && aliases.TryGetValue(at, out ulong expected) && value == expected ||
            initialPointers != null && initialPointers.TryGetValue(at, out ulong initial) && value == initial;
        foreach (var scalar in scalars)
            if (scalar.Size <= 0 || scalar.Address > ulong.MaxValue - (uint)scalar.Size ||
                image.SectionAt(scalar.Address) is not { IsWritable: true } section ||
                !image.TrySpan(scalar.Address, scalar.Size, out var initial) ||
                scalar.Address + (uint)scalar.Size > section.End ||
                requireZero && ((section.Flags & SectionFlags.ZeroFill) == 0 || initial.IndexOfAnyExcept((byte)0) >= 0) ||
                image.Exports.Values.Any(Exposed) || image.ImportSlots.Keys.Any(Exposed) ||
                image.SlotSymbols.Keys.Any(Exposed)) return false;
        // ELF relocations have already been applied in this immutable image. An exported address,
        // pointer initializer or relocation that exposes any byte of either scalar defeats privacy.
        foreach (ImageSection section in image.Sections)
        {
            // Packed data, literal pools and relocations into zero-fill sections are included.
            // Pointer alignment is not assumed for an address initializer.
            if (section.Size > int.MaxValue || !image.TrySpan(section.Va, (int)section.Size, out var data)) return false;
            for (int offset = 0; offset <= data.Length - 8; offset++)
            {
                ulong value = BinaryPrimitives.ReadUInt64LittleEndian(data[offset..]);
                if (Exposed(value) && !KnownInitializer(section.Va + (uint)offset, value)) return false;
            }
        }
        var roots = new List<A64Instruction>();
        foreach (ImageSection section in image.Sections)
        {
            if (!section.IsExecutable) continue;
            if (section.Size > 128 * 1024 * 1024 || section.Va % 4 != 0 || section.Size % 4 != 0) return false;
            for (ulong at = section.Va; at < section.End; at += 4)
            {
                A64Instruction instruction = A64Decoder.Decode(image.U32(at), at);
                if (instruction.Op == A64Op.LdrLit &&
                    (Overlap(instruction.Target, instruction.Size) || AliasOverlap(instruction.Target, instruction.Size)))
                {
                    bool alias = AliasOverlap(instruction.Target, instruction.Size);
                    if (instruction.Target == 0 || instruction.Size == 0 ||
                        alias && (instruction.Vector || instruction.Signed || instruction.Size != 8 ||
                            aliases == null || !aliases.ContainsKey(instruction.Target)) ||
                        approveCompleteOwner != null &&
                        !UnityApproveScalarOwnerAt(image, instruction.Address, approveCompleteOwner)) return false;
                    continue; // The complete approved owner also accounts for a loaded alias value.
                }
                // Inspect every PC-relative origin, including a different page whose later
                // constant derivative reaches either scalar.
                if (instruction.Op is A64Op.Adr or A64Op.Adrp) roots.Add(instruction);
            }
        }
        var enclosing = new HashSet<(ulong Start, ulong End)>();
        for (int round = 0; round < 8; round++)
        {
            int before = enclosing.Count;
            foreach (A64Instruction root in roots)
                if (!UnityScalarAddressUses(image, root, scalars, enclosing, approveCompleteOwner, aliases)) return false;
            // If actual accesses identified an enclosing object, its exported base/interior may
            // no longer be dismissed as an independently addressed neighbouring global.
            bool ExposesObject(ulong address)
            {
                if (Exposed(address)) return true;
                foreach (var owner in enclosing)
                    if (address >= owner.Start && address < owner.End) return true;
                return false;
            }
            if (image.Exports.Values.Any(ExposesObject) || image.ImportSlots.Keys.Any(ExposesObject) ||
                image.SlotSymbols.Keys.Any(ExposesObject)) return false;
            if (enclosing.Count != before)
            {
                foreach (ImageSection section in image.Sections)
                {
                    if (section.Size > int.MaxValue || !image.TrySpan(section.Va, (int)section.Size, out var data)) return false;
                    for (int offset = 0; offset <= data.Length - 8; offset++)
                    {
                        ulong value = BinaryPrimitives.ReadUInt64LittleEndian(data[offset..]);
                        if (ExposesObject(value) && !KnownInitializer(section.Va + (uint)offset, value)) return false;
                    }
                }
                continue;
            }
            return true;
        }
        return false;
    }

    private static bool UnityApproveScalarOwnerAt(ElfImage image, ulong pc,
        Func<FunctionRange, bool> approveCompleteOwner)
    {
        int lo = 0, hi = image.FunctionTable.Count;
        while (lo < hi)
        {
            int mid = (lo + hi) / 2;
            if (image.FunctionTable[mid].Start <= pc) lo = mid + 1; else hi = mid;
        }
        return lo != 0 && image.FunctionTable[lo - 1].End > pc &&
            approveCompleteOwner(image.FunctionTable[lo - 1]);
    }

    // This is the same valid-native-object model used for other fixed storage proofs: an
    // independently addressed neighbouring global is not a legal alias obtained by arbitrary
    // out-of-bounds arithmetic, reflection or corruption. Actual address formation into a scalar,
    // including constant derivatives of another base, remains tracked; unknown scalar/page
    // arithmetic, stores, exported pointers and indirect control flow are rejected.
    private static bool UnityScalarAddressUses(ElfImage image, A64Instruction seed,
        (ulong Address, int Size)[] scalars, HashSet<(ulong Start, ulong End)> enclosing,
        Func<FunctionRange, bool>? approveCompleteOwner, IReadOnlyDictionary<ulong, ulong>? aliases)
    {
        bool AliasInterior(ulong address) => aliases != null &&
            aliases.Keys.Any(cell => address >= cell && address - cell < 8);
        bool AliasOverlap(ulong address, int bytes) => aliases != null &&
            (bytes <= 0 || address > ulong.MaxValue - (uint)bytes ||
                aliases.Keys.Any(cell => address < cell + 8 && cell < address + (uint)bytes));
        bool Interior(ulong address)
        {
            foreach (var scalar in scalars)
                if (address >= scalar.Address && address - scalar.Address < (ulong)scalar.Size) return true;
            return false;
        }
        bool Sensitive(ulong address)
        {
            if (Interior(address) || AliasInterior(address)) return true;
            if (aliases != null && aliases.Keys.Any(cell => (cell & ~4095UL) == address)) return true;
            foreach (var scalar in scalars)
                if ((scalar.Address & ~4095UL) == address) return true;
            foreach (var owner in enclosing)
                if (address >= owner.Start && address < owner.End) return true;
            return false;
        }
        bool Overlap(ulong address, int bytes)
        {
            if (bytes <= 0 || address > ulong.MaxValue - (uint)bytes) return true;
            foreach (var scalar in scalars)
                if (address < scalar.Address + (uint)scalar.Size && scalar.Address < address + (uint)bytes) return true;
            return false;
        }
        int lo = 0, hi = image.FunctionTable.Count;
        while (lo < hi)
        {
            int mid = (lo + hi) / 2;
            if (image.FunctionTable[mid].Start <= seed.Address) lo = mid + 1; else hi = mid;
        }
        FunctionRange range = lo == 0 ? default : image.FunctionTable[lo - 1];
        if (lo == 0 || seed.Address >= range.End)
        {
            // Import slots and leaf thunks need not have unwind records. Follow their actual
            // terminating instructions inside the executable section; a missing FDE itself is
            // not a reason to reject every unrelated address origin in the image.
            if (image.SectionAt(seed.Address) is not { IsExecutable: true } code) return false;
            range = new(code.Va, code.End, 0);
        }
        var queue = new Queue<(ulong Pc, byte Register, ulong Value)>();
        var visited = new HashSet<(ulong, byte, ulong)>();
        queue.Enqueue((seed.NextAddress, seed.Rd, seed.Target));
        // The bound scales with the complete domain. A large unrelated function is not rejected
        // merely because it contains more than 4096 instructions; changing-address cycles remain
        // conservative instead of being truncated to their first iteration.
        ulong stateLimit = Math.Max(4096UL, ((range.End - range.Start) / 4 + 1) * 32);
        while (queue.TryDequeue(out var state))
        {
            if (!visited.Add(state)) continue;
            if ((ulong)visited.Count > stateLimit || state.Pc < range.Start || state.Pc >= range.End) return false;
            A64Instruction op = A64Decoder.Decode(image.U32(state.Pc), state.Pc);
            byte register = state.Register;
            ulong value = state.Value;
            bool sensitive = Sensitive(value);
            if (approveCompleteOwner != null && (Interior(value) || AliasInterior(value)))
            {
                if (!approveCompleteOwner(range)) return false;
                continue; // The complete approved body accounts for every use of this exact cell.
            }
            void Next(byte r, ulong v)
            {
                // A live value at an unterminated range end is not silently discarded.
                if (r < 31) queue.Enqueue((op.NextAddress, r, v));
            }
            void Original() => Next(register, value);
            void Derived(byte destination, ulong v)
            {
                Next(destination, v);
                if (destination != register) Original();
            }
            bool Add(long delta, out ulong result)
            {
                result = 0;
                if (delta >= 0) { if (value > ulong.MaxValue - (ulong)delta) return false; result = value + (ulong)delta; }
                else { ulong subtract = (ulong)(-(delta + 1)) + 1; if (value < subtract) return false; result = value - subtract; }
                return true;
            }

            switch (op.Op)
            {
                case A64Op.Nop or A64Op.Barrier or A64Op.Clrex:
                    Original(); continue;
                case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN or A64Op.Mrs:
                    if (op.Rd != register) Original();
                    continue;
                case A64Op.AddImm or A64Op.SubImm when op.Rn == register:
                {
                    long delta = op.Op == A64Op.AddImm ? op.Imm : -op.Imm;
                    ulong adjusted;
                    if (op.Is64) { if (!Add(delta, out adjusted)) return false; }
                    else adjusted = unchecked((uint)((uint)value + delta));
                    Derived(op.Rd, adjusted); continue;
                }
                case A64Op.Orr when op.Rn == A64Instruction.Zr && op.Rm == register &&
                    op.Shift == A64Shift.Lsl && op.Amount == 0:
                    Derived(op.Rd, op.Is64 ? value : (uint)value); continue;
                case A64Op.Csel or A64Op.Csinc or A64Op.Csinv or A64Op.Csneg:
                {
                    if (op.Rn == register) Next(op.Rd, op.Is64 ? value : (uint)value);
                    if (op.Rm == register)
                    {
                        ulong alternative = op.Op switch
                        {
                            A64Op.Csinc => unchecked(value + 1),
                            A64Op.Csinv => ~value,
                            A64Op.Csneg => unchecked(0UL - value),
                            _ => value,
                        };
                        Next(op.Rd, op.Is64 ? alternative : (uint)alternative);
                    }
                    if (op.Rd != register) Original();
                    continue;
                }
                case A64Op.CcmpReg or A64Op.CcmnReg or A64Op.CcmpImm or A64Op.CcmnImm or A64Op.Prfm:
                    Original(); continue;
                case A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm when op.Rn == register:
                {
                    ulong bits = op.Op switch
                    {
                        A64Op.AndImm => value & (ulong)op.Imm,
                        A64Op.OrrImm => value | (ulong)op.Imm,
                        _ => value ^ (ulong)op.Imm,
                    };
                    Derived(op.Rd, op.Is64 ? bits : (uint)bits); continue;
                }
                case A64Op.MovK when op.Rd == register:
                {
                    ulong bits = (value & ~(0xffffUL << op.Amount)) | ((ulong)op.Imm << op.Amount);
                    Derived(op.Rd, op.Is64 ? bits : (uint)bits); continue;
                }
                case A64Op.Ldxr or A64Op.Stxr or A64Op.Ldaxr or A64Op.Stlxr or A64Op.Ldar or A64Op.Stlr or
                    A64Op.Ldxp or A64Op.Stxp or A64Op.Ldaxp or A64Op.Stlxp or A64Op.Cas or A64Op.Casp or
                    A64Op.Swp or A64Op.LdAdd or A64Op.LdClr or A64Op.LdEor or A64Op.LdSet or
                    A64Op.LdSmax or A64Op.LdSmin or A64Op.LdUmax or A64Op.LdUmin:
                    if (approveCompleteOwner != null && op.Rn == register && Overlap(value, UnityAtomicBytes(op)))
                    {
                        if (!approveCompleteOwner(range)) return false;
                        continue;
                    }
                    if (op.Rn == register && UnityAtomicStores(op) && Overlap(value, UnityAtomicBytes(op)) ||
                        sensitive && UnityAtomicReads(op, register)) return false;
                    if (!UnityCoreWrites(op, register)) Original();
                    continue;
                case A64Op.Ld1Lane or A64Op.St1Lane or A64Op.Ld1R:
                    if (op.Rn == register)
                    {
                        if (approveCompleteOwner != null && Overlap(value, op.ElemSize))
                        {
                            if (!approveCompleteOwner(range)) return false;
                            continue;
                        }
                        if (op.Op == A64Op.St1Lane && Overlap(value, op.ElemSize)) return false;
                        if (op.Mode == A64Mode.PostIndex)
                        {
                            if (!Add(op.Imm, out ulong after)) return false;
                            Next(register, after); continue;
                        }
                        if (op.Mode != A64Mode.Offset) return false;
                    }
                    // Rd is a vector lane, never a same-numbered general-register definition.
                    Original(); continue;
                case A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp:
                {
                    bool load = op.Op is A64Op.Ldr or A64Op.Ldp;
                    bool pair = op.Op is A64Op.Ldp or A64Op.Stp;
                    if (!load && !op.Vector && (op.Rd == register || pair && op.Ra == register) && sensitive)
                        return false;
                    if (op.Rn == register)
                    {
                        if (op.Mode == A64Mode.RegOffset)
                        {
                            if (sensitive) return false;
                        }
                        else
                        {
                            long offset = op.Mode == A64Mode.PostIndex ? 0 : op.Imm;
                            if (!Add(offset, out ulong at)) return false;
                            int bytes = op.Size * (pair ? 2 : 1);
                            if (AliasOverlap(at, bytes))
                            {
                                // An immutable pointer is not a byte buffer. Atomic, signed,
                                // partial, paired or writeback accesses do not inherit its identity.
                                if (!load || pair || op.Vector || op.Signed || op.Size != 8 ||
                                    op.Mode != A64Mode.Offset || aliases == null ||
                                    !aliases.TryGetValue(at, out ulong target)) return false;
                                if (approveCompleteOwner != null)
                                {
                                    if (!approveCompleteOwner(range)) return false;
                                    continue;
                                }
                                Derived(op.Rd, target);
                                continue;
                            }
                            if (Overlap(at, bytes))
                            {
                                if (bytes <= 0 || approveCompleteOwner == null && (!load || op.Mode != A64Mode.Offset))
                                    return false;
                                if (!Interior(value) && !scalars.Any(s => (s.Address & ~4095UL) == value))
                                {
                                    ulong first = Math.Min(value, at);
                                    ulong last = Math.Max(value + 1, at + (uint)bytes);
                                    if (last - first > 65536) return false;
                                    enclosing.Add((first, last));
                                }
                                if (approveCompleteOwner != null)
                                {
                                    if (!approveCompleteOwner(range)) return false;
                                    continue;
                                }
                            }
                            if (op.Mode is A64Mode.PreIndex or A64Mode.PostIndex)
                            {
                                if (!Add(op.Imm, out ulong after)) return false;
                                if (load && !op.Vector && (op.Rd == register || pair && op.Ra == register))
                                    return false;
                                Next(register, after); continue;
                            }
                        }
                    }
                    else if (op.Mode == A64Mode.RegOffset && op.Rm == register && sensitive) return false;
                    if (!load || op.Vector || op.Rd != register && (!pair || op.Ra != register)) Original();
                    continue;
                }
                case A64Op.LdrLit:
                    if (op.Vector || op.Rd != register) Original();
                    continue;
                case A64Op.Bl or A64Op.Blr:
                    if (sensitive && (op.Op == A64Op.Blr && op.Rn == register || register <= 8 &&
                        (op.Op != A64Op.Bl || !UnityEntryOverwrites(image, op.Target, register)))) return false;
                    if (register >= 19 && register <= 29) Original();
                    continue;
                case A64Op.B:
                    if (op.Target >= range.Start && op.Target < range.End)
                        queue.Enqueue((op.Target, register, value));
                    else if (sensitive && register <= 8 && !UnityEntryOverwrites(image, op.Target, register)) return false;
                    continue;
                case A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (op.Target < range.Start || op.Target >= range.End) { if (sensitive) return false; continue; }
                    queue.Enqueue((op.Target, register, value)); Original(); continue;
                case A64Op.Ret:
                    if (sensitive && (register <= 1 || op.Rn == register)) return false;
                    continue;
                case A64Op.Br:
                    if (sensitive) return false;
                    continue;
                case A64Op.Brk or A64Op.Hlt or A64Op.Udf:
                    continue;
            }
            if (op.Op is A64Op.Vector or A64Op.Unknown or A64Op.Invalid or A64Op.Sys or A64Op.Svc)
            {
                if (sensitive) return false;
                Original(); continue;
            }
            if (op.Op == A64Op.Msr)
            {
                if (sensitive && op.Rd == register) return false;
                Original(); continue;
            }
            if ((int)op.Op >= (int)A64Op.FMov)
            {
                if (op.Op is A64Op.FMovFromGp or A64Op.FMovFromGpHigh or A64Op.DupGp or A64Op.InsGp or A64Op.Scvtf or A64Op.Ucvtf &&
                    op.Rn == register && sensitive) return false;
                if (op.Op is not (A64Op.FMovToGp or A64Op.FMovToGpHigh or A64Op.FCvtToInt or A64Op.Umov or A64Op.Smov) ||
                    op.Rd != register) Original();
                continue;
            }
            // No guessed effects of atomics, unknown instructions, dynamic address arithmetic,
            // or pointer bits split into FP/integer pieces. Other independently based globals
            // are outside this scalar object and do not transfer its private address.
            if (sensitive && (op.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Sys or A64Op.Svc ||
                op.Rn == register || op.Rm == register || op.Ra == register || (op.Op is A64Op.MovK or A64Op.Bfm) && op.Rd == register))
                return false;
            if (!UnityCoreWrites(op, register)) Original();
        }
        return true;
    }
}
