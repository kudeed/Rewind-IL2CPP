using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// A complete outlined cleanup with four caller-cell pointers: test an owner byte and a path,
/// optionally call one virtual resource method, test the path, conditionally act on it, then
/// rethrow the pending exception. This identifies the body, never the caller's storage.
/// </summary>
internal sealed record NativeStructuredCleanup(int OwnerFlagOffset, int ResourceSlot,
    MethodDef Predicate, MethodDef Action)
{
    internal const int FrameSize = 40;
    private sealed class Cache { internal readonly Dictionary<ulong, NativeStructuredCleanup?> Items = []; }
    private static readonly ConditionalWeakTable<ProgramAnalysis, Cache> Caches = new();

    internal static NativeStructuredCleanup? At(ProgramAnalysis program, ulong address)
    {
        Cache cache = Caches.GetValue(program, _ => new());
        lock (cache.Items)
        {
            if (cache.Items.TryGetValue(address, out var known)) return known;
            return cache.Items[address] = Recognize(program, address);
        }
    }

    private static NativeStructuredCleanup? Recognize(ProgramAnalysis program, ulong address)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            program.Abi.Regs.SharedPositions || program.Klass.VTableEntrySize != 16 || program.RangeOf(address) is not { } range ||
            range.Start != address || range.Chained || range.End - range.Start != 204 ||
            !image.TrySpan(address, 204, out _) || image.SectionAt(address) is not { IsExecutable: true } section ||
            range.End > section.End || program.Helpers.At(address) != null ||
            program.Model.MethodsByAddress.ContainsKey(address) || program.Model.InstsByAddress.ContainsKey(address) ||
            image.ExceptionTableOf(address) is not { } table) return null;

        var c = new A64Instruction[51];
        for (int i = 0; i < c.Length; i++) c[i] = A64Decoder.Decode(image.U32(address + (ulong)i * 4), address + (ulong)i * 4);
        bool Mem(int n, A64Op op, byte to, byte from, long offset, int size = 8, A64Mode mode = A64Mode.Offset,
            byte pair = 0) => c[n].Op == op && c[n].Rd == to && c[n].Rn == from && c[n].Imm == offset &&
            c[n].Size == size && c[n].Mode == mode && !c[n].Vector && !c[n].Signed &&
            (op is not (A64Op.Ldp or A64Op.Stp) || c[n].Ra == pair);
        bool Mov(int n, byte to, byte from) => c[n].Op == A64Op.Orr && c[n].Is64 && !c[n].SetFlags &&
            c[n].Rd == to && c[n].Rn == 31 && c[n].Rm == from && c[n].Shift == A64Shift.Lsl && c[n].Amount == 0;
        bool Jump(int n, A64Op op, int to, byte register = 0, bool wide = true) =>
            c[n].Op == op && c[n].Target == address + (ulong)to * 4 &&
            (op == A64Op.B || c[n].Rd == register && c[n].Is64 == wide);
        bool Call(int n) => c[n].Op == A64Op.Bl && c[n].Target != 0;

        // Every instruction in the FDE is accounted for. The fixed register allocation is a
        // conservative template boundary; neither the target address nor an owner name is a key.
        if (!Mem(0, A64Op.Str, 30, A64Instruction.Sp, -32, mode: A64Mode.PreIndex) ||
            !Mem(1, A64Op.Stp, 20, A64Instruction.Sp, 16, pair: 19) ||
            !Mem(2, A64Op.Ldr, 8, 0, 8) || !Mov(3, 19, 0) || !Mem(4, A64Op.Ldr, 8, 8, 0) ||
            c[5].Imm < 16 || c[5].Imm > 0x100000 || !Mem(5, A64Op.Ldr, 8, 8, c[5].Imm, 1) ||
            !Jump(6, A64Op.Cbz, 30, 8, false) ||
            !Mem(7, A64Op.Ldr, 8, 19, 16) || !Mem(8, A64Op.Ldr, 0, 8, 0) ||
            !Jump(9, A64Op.Cbz, 30) ||
            !Mem(10, A64Op.Ldr, 8, 19, 24) || !Mem(11, A64Op.Ldr, 8, 8, 0) ||
            !Jump(12, A64Op.Cbz, 20, 8) || !Mem(13, A64Op.Ldr, 9, 8, 0) ||
            !Mem(14, A64Op.Ldr, 1, 9, c[14].Imm) || !Mem(15, A64Op.Ldr, 10, 9, c[15].Imm) ||
            c[15].Imm < program.Klass.VTable || (c[15].Imm - program.Klass.VTable) % 16 != 0 ||
            c[14].Imm != c[15].Imm + 8 || !Mov(16, 0, 8) ||
            c[17].Op != A64Op.Blr || c[17].Rn != 10 ||
            !Mem(18, A64Op.Ldr, 8, 19, 16) || !Mem(19, A64Op.Ldr, 0, 8, 0) ||
            !Mov(20, 1, 31) || !Call(21) ||
            !Jump(22, A64Op.Tbz, 30, 0, false) || c[22].Imm != 0 ||
            !Mem(23, A64Op.Ldr, 8, 19, 32) || !Mem(24, A64Op.Ldr, 8, 8, 0, 1) ||
            !Jump(25, A64Op.Cbnz, 30, 8, false) ||
            !Mem(26, A64Op.Ldr, 8, 19, 16) || !Mem(27, A64Op.Ldr, 0, 8, 0) ||
            !Mov(28, 1, 31) || !Call(29) ||
            !Mem(30, A64Op.Ldr, 0, 19, 0) || !Jump(31, A64Op.Cbnz, 35) ||
            !Mem(32, A64Op.Ldp, 20, A64Instruction.Sp, 16, pair: 19) ||
            !Mem(33, A64Op.Ldr, 30, A64Instruction.Sp, 32, mode: A64Mode.PostIndex) ||
            c[34].Word != 0xD65F03C0 || !Call(35) ||
            !Jump(36, A64Op.B, 38) || !Jump(37, A64Op.B, 38) ||
            c[38].Word != 0x7100043F || c[39].Op != A64Op.BCond || c[39].Cond != 1 ||
            c[39].Target != address + 47 * 4 ||
            !Call(40) || !Mem(41, A64Op.Ldr, 20, 0, 0) || !Call(42) ||
            !Jump(43, A64Op.Cbz, 30, 20) || !Mov(44, 0, 20) || !Call(45) ||
            !Jump(46, A64Op.Cbnz, 48, 20) || !Call(47) ||
            !Mov(48, 0, 20) || !Call(49) || !Call(50)) return null;

        bool Import(ulong at, string name) => image.ImportStubs.TryGetValue(at, out string? actual) && actual == name;
        if (!Import(c[40].Target, "__cxa_begin_catch") || !Import(c[42].Target, "__cxa_end_catch") ||
            c[35].Target != c[45].Target || c[35].Target != c[49].Target ||
            program.Helpers.At(c[35].Target) is not
                { Kind: HelperKind.Rethrow, IntArgs: 1, FloatArgs: 0, NoReturn: true, ReturnsValue: false } ||
            !NativeNoReturn.Proves(program.Context, image, c[47].Target) ||
            !TerminateWrapper(image, c[50].Target, c[40].Target) ||
            !ExceptionShape(image, table, address)) return null;

        MethodDef? predicate = PathMethod(program, c[21].Target, returnsBool: true);
        MethodDef? action = PathMethod(program, c[29].Target, returnsBool: false);
        if (predicate == null || action == null) return null;
        return new((int)c[5].Imm, (int)((c[15].Imm - program.Klass.VTable) / 16), predicate, action);
    }

    private static MethodDef? PathMethod(ProgramAnalysis program, ulong address, bool returnsBool)
    {
        if (!program.Model.MethodsByAddress.TryGetValue(address, out var all) ||
            all.Distinct().ToArray() is not [var method] || method.Address != address ||
            !method.IsStatic || method.GenericParameters.Length != 0 || method.DeclaringType.GenericParameters.Length != 0 ||
            method.DeclaringType.FullName != "System.IO.File" ||
            !ReferenceEquals(method.DeclaringType.Assembly, program.Model.FindType("System.Object")?.Assembly) ||
            method.Parameters is not [var parameter] || parameter.Type is not PrimitiveSig { Element: Il2CppTypeEnum.String } ||
            (returnsBool ? method.Name != "Exists" || method.ReturnType is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean }
                         : method.Name != "Delete" || !method.ReturnType.IsVoid)) return null;
        MethodAbi abi = program.Abi.For(method, [], []);
        return abi.Known && !abi.UsesFullGenericSharing && abi.ReturnBuffer == null &&
            abi.Return == (returnsBool ? ReturnKind.Integer : ReturnKind.Void) &&
            abi.Params.ToArray() is
            [{ Role: ParamRole.Argument, ArgumentIndex: 0, Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 },
             { Role: ParamRole.MethodInfo, Position: 1, Pass: PassKind.Integer, Count: 1, Size: 8 }] ? method : null;
    }

    private static bool TerminateWrapper(ElfImage image, ulong address, ulong beginCatch)
    {
        if (!image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) || range.Start != address ||
            range.Chained || range.End - address != 12 || !image.TrySpan(address, 12, out _)) return false;
        A64Instruction save = A64Decoder.Decode(image.U32(address), address);
        A64Instruction begin = A64Decoder.Decode(image.U32(address + 4), address + 4);
        A64Instruction stop = A64Decoder.Decode(image.U32(address + 8), address + 8);
        return save.Word == 0xF81F0FFE && begin.Op == A64Op.Bl && begin.Target == beginCatch &&
            stop.Op == A64Op.Bl && image.ImportStubs.TryGetValue(stop.Target, out string? name) && name == "_ZSt9terminatev";
    }

    private static bool ExceptionShape(ElfImage image, ItaniumExceptionTable table, ulong start)
    {
        // All three managed operations catch only Il2CppExceptionWrapper. The remaining sites
        // are the compiler's end-catch cleanup and terminate-on-double-unwind path; they do not
        // become additional managed effects. Rethrowing the pending exception has no local handler.
        (int From, int To, int Pad, int Action, long Filter, bool All)[] wanted =
        [(64,72,148,3,1,false), (80,88,152,3,1,false), (112,120,144,3,1,false),
         (120,168,0,0,0,false), (168,172,184,0,0,false), (172,192,0,0,0,false), (192,200,200,5,2,true)];
        if (table.CallSites.Count != wanted.Length) return false;
        for (int i = 0; i < wanted.Length; i++)
        {
            var w = wanted[i]; Rewind.Binary.CallSite site = table.CallSites[i];
            if (site.Start != start + (ulong)w.From || site.End != start + (ulong)w.To ||
                site.LandingPad != (w.Pad == 0 ? 0 : start + (ulong)w.Pad) || site.Action != w.Action ||
                site.Filter != w.Filter || site.CatchAll != w.All) return false;
        }
        ulong p = table.Lsda;
        if (!image.IsMapped(p, 3) || image.U8(p++) != 0xFF || image.U8(p++) != 0x9C ||
            !Leb(image, ref p, out ulong delta) || delta > 128 || p > ulong.MaxValue - delta) return false;
        ulong types = p + delta;
        if (!image.IsMapped(p) || image.U8(p++) != 1 || !Leb(image, ref p, out ulong bytes) ||
            bytes > 128 || p > ulong.MaxValue - bytes || !image.TrySpan(p + bytes, 6, out var actions) ||
            !actions.SequenceEqual(new byte[] { 0, 0, 1, 0x7D, 2, 0 }) ||
            types < 16 || !image.IsMapped(types - 16, 16) || image.U64(types - 16) != 0) return false;
        ulong entry = types - 8;
        long relative = image.I64(entry);
        if (relative == 0 || entry > long.MaxValue || relative > 0 && entry > (ulong)(long.MaxValue - relative) ||
            relative < 0 && relative < -(long)entry) return false;
        ulong slot = (ulong)((long)entry + relative);
        bool Constant(ulong at, int size) => image.IsMapped(at, size) &&
            (image.IsReadOnlyAfterLoad(at) && image.IsReadOnlyAfterLoad(at + (ulong)size - 1) ||
             image.SectionAt(at) is { IsWritable: false } section && at + (ulong)size <= section.End);
        return Constant(slot, 8) && image.TryPtr(slot, out ulong type) && Constant(type, 16) &&
            image.TryPtr(type + 8, out ulong name) && Constant(name, 26) &&
            image.TryCString(name, 64) == "22Il2CppExceptionWrapper";
    }

    private static bool Leb(NativeImage image, ref ulong p, out ulong value)
    {
        value = 0;
        for (int shift = 0; shift < 35; shift += 7)
        {
            if (!image.IsMapped(p)) return false;
            byte part = image.U8(p++);
            value |= (ulong)(part & 127) << shift;
            if (part < 128) return true;
        }
        return false;
    }
}
