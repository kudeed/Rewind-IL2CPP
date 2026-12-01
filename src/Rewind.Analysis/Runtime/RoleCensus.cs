using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>What one call of a function looks like in the method that makes it.</summary>
[Flags]
public enum SiteTrait : uint
{
    None = 0,
    /// <summary>The call does not come back (the compiler put a trap behind it).</summary>
    NoReturn = 1 << 0,
    /// <summary>The first argument is what a class's metadata slot holds.</summary>
    Class0 = 1 << 1,
    /// <summary>The second argument is what a class's metadata slot holds.</summary>
    Class1 = 1 << 2,
    /// <summary>The first argument is the address of a metadata slot.</summary>
    SlotAddress0 = 1 << 3,
    /// <summary>Right before the call the second argument was stored at the address that is the first.</summary>
    Stored01 = 1 << 4,
    /// <summary>Right before the call the third argument was stored at the address that is the second.</summary>
    Stored12 = 1 << 5,
    /// <summary>What the call returns is used.</summary>
    ResultUsed = 1 << 6,
    /// <summary>What the call returns is compared with zero.</summary>
    ResultTested = 1 << 7,
    /// <summary>What the call returns is the first argument of the next call, a constructor.</summary>
    ResultConstructed = 1 << 8,
    /// <summary>The first argument is an object made just before (the allocator's result).</summary>
    Made0 = 1 << 9,
    /// <summary>The call is reached through a branch on something read from the first argument.</summary>
    BehindFlag0 = 1 << 10,
    /// <summary>What the call returns is read through or written through.</summary>
    ResultDereferenced = 1 << 11,
    /// <summary>The second argument is a small constant.</summary>
    Small1 = 1 << 12,
    /// <summary>The first argument is zero.</summary>
    Zero0 = 1 << 13,
    /// <summary>The call is reached through a branch on what another call returned.</summary>
    BehindCall = 1 << 14,
    /// <summary>The second argument is what a method's metadata slot holds, or zero.</summary>
    Method1 = 1 << 15,
    /// <summary>The second argument is an address in the method's own stack frame.</summary>
    Frame1 = 1 << 16,
    /// <summary>Right before the call something was stored at the address that is the first argument.</summary>
    StoredAt0 = 1 << 17,
    /// <summary>The first argument is what a method's metadata slot holds.</summary>
    Method0 = 1 << 18,
    /// <summary>The first argument is a small constant.</summary>
    Small0 = 1 << 19,
    /// <summary>What the call returns is handed, first, to a call that does not come back.</summary>
    ResultThrown = 1 << 20,
    /// <summary>The first argument is the address of text that reads "Type::Method...".</summary>
    Text0 = 1 << 21,
    /// <summary>The call is the last instruction of its method: nothing stands where it would come back to.</summary>
    EndsMethod = 1 << 22,
    /// <summary>The call is reached through a test for zero of a pointer read from the first argument.</summary>
    BehindNull0 = 1 << 23,
    /// <summary>The third argument is a small constant.</summary>
    Small2 = 1 << 24,
    /// <summary>The first argument is an address the method itself wrote out: a constant, or a place in its own frame.</summary>
    Address0 = 1 << 25,
    /// <summary>The call is reached through a test of the first argument itself for zero.</summary>
    BehindTest0 = 1 << 26,
}

/// <summary>What the calls of one function look like, counted over the methods looked at.</summary>
public sealed class FunctionRole
{
    public ulong Address;
    public int Sites;
    public readonly int[] Traits = new int[32];
    /// <summary>For calls behind a branch on something read from the first argument: how often each offset was read.</summary>
    public readonly Dictionary<long, int> FlagOffsets = [];

    /// <summary>The offset most often read before the test that leads to a call (-1: no call stands behind such a test).</summary>
    public long TopFlagOffset => FlagOffsets.Count == 0 ? -1 : FlagOffsets.OrderByDescending(kv => kv.Value).ThenBy(kv => kv.Key).First().Key;

    public int Count(SiteTrait trait) => Traits[System.Numerics.BitOperations.TrailingZeroCount((uint)trait)];
    public double Share(SiteTrait trait) => Sites == 0 ? 0 : (double)Count(trait) / Sites;
}

/// <summary>
/// The part every function without a name plays in the game's compiled methods, read from the methods themselves.
///
/// IL2CPP writes each kind of operation the same way every time: an object is allocated from its class and handed
/// to a constructor; a reference stored in a field is followed by the write barrier with the field's address and
/// the value; a cast that fails calls what raises InvalidCastException with the object and the class. So a sample
/// of the methods is lifted to the decompiler's own intermediate form (the same for x64 and ARM64), and for every
/// direct call of a function nothing has named yet the traits of the call are counted: what it is handed, what is
/// done with what it returns, what test leads to it. A runtime function shows in those counts whatever its own
/// code looks like, which is what changes from one Unity version and compiler to the next.
/// </summary>
public static class RoleCensus
{
    private const int MaximumSample = 30000;

    public static Dictionary<ulong, FunctionRole> Take(Il2CppModel model, ModelCodeContext context, CodeIndex code, RuntimeHelpers helpers)
    {
        var roles = new Dictionary<ulong, FunctionRole>();
        var texts = new Dictionary<ulong, bool>();
        if (model.Image.Arch is not (CpuArch.X64 or CpuArch.Arm64)) return roles;
        var managed = new List<ulong>();
        foreach (ulong start in context.FunctionStarts)
            if (context.IsManaged(start))
                managed.Add(start);
        int step = Math.Max(1, managed.Count / MaximumSample);
        IMachineLifter lifter = model.Image.Arch == CpuArch.Arm64 ? new A64Lifter(context) : new X64Lifter(context);
        for (int i = 0; i < managed.Count; i += step)
        {
            Function fn;
            try
            {
                fn = lifter.Lift(managed[i]);
            }
            catch (Exception e) when (e is not OutOfMemoryException)
            {
                continue;
            }
            if (fn.Blocks.Count is 0 or > 4000) continue;
            Read(fn, model, context, code, helpers, roles, texts);
        }
        return roles;
    }

    /// <summary>Whether the address holds text of the form "Type::Method" (how internal calls are named).</summary>
    private static bool IsMemberText(Il2CppModel model, Dictionary<ulong, bool> known, ulong address)
    {
        if (known.TryGetValue(address, out bool answer)) return answer;
        answer = model.Image.SectionAt(address) is { IsExecutable: false } && model.Image.TryCString(address, 300) is { Length: > 4 } text &&
                 text.IndexOf("::", StringComparison.Ordinal) > 0;
        known[address] = answer;
        return answer;
    }

    private static void Read(Function fn, Il2CppModel model, ModelCodeContext context, CodeIndex code, RuntimeHelpers helpers, Dictionary<ulong, FunctionRole> roles,
        Dictionary<ulong, bool> texts)
    {
        // Who reads each node (for what is done with a call's result).
        var users = new Dictionary<Node, List<Node>>();
        foreach (Block b in fn.Blocks)
        {
            foreach (Node n in b.Phis) Uses(n);
            foreach (Node n in b.Nodes) Uses(n);
        }
        void Uses(Node n)
        {
            if (n.Dead) return;
            foreach (Node input in n.In)
            {
                if (!users.TryGetValue(input, out List<Node>? list)) users[input] = list = [];
                list.Add(n);
            }
        }

        HelperKind KindOf(ulong target) => (helpers.At(target) ?? helpers.At(code.ThunkTarget(target)))?.Kind ?? HelperKind.None;
        bool IsClass(Node? value, int depth = 0)
        {
            if (value == null || depth > 4) return false;
            switch (value.Op)
            {
                case Op.Load when value.In[0].IsConst:
                    return model.ResolveUsageSlot(value.In[0].UImm) is { Kind: UsageKind.TypeInfo };
                case Op.SlotValue:
                    return model.ResolveUsageSlot((ulong)value.Imm) is { Kind: UsageKind.TypeInfo };
                // (What the metadata initializer returns for a class's slot.)
                case Op.Proj when value.Imm == 0 && value.In[0] is { Op: Op.Call, Aux: CallInfo { Indirect: false } made } init &&
                                  KindOf(made.Target) is HelperKind.MetadataInitInline:
                    return Normalizer.IntArg(init, 0) is { IsConst: true } slot && model.ResolveUsageSlot(slot.UImm) is { Kind: UsageKind.TypeInfo };
                // (What the slow class initializer returns: the class it was handed.)
                case Op.Proj when value.Imm == 0 && value.In[0] is { Op: Op.Call, Aux: CallInfo { Indirect: false } made } ready &&
                                  KindOf(made.Target) is HelperKind.ClassInitSlow:
                    return IsClass(Normalizer.IntArg(ready, 0), depth + 1);
                case Op.Phi:
                    return value.In.Length != 0 && value.In.All(input => IsClass(input, depth + 1));
                default:
                    return false;
            }
        }
        bool IsMethodOrZero(Node? value) =>
            value != null && (value.IsConstValue(0) ||
                              (value.Op == Op.Load && value.In[0].IsConst && model.ResolveUsageSlot(value.In[0].UImm) is { Kind: UsageKind.MethodDef or UsageKind.MethodRef }));
        static (Node Base, long Offset) Split(Node address)
        {
            long offset = 0;
            for (int depth = 0; depth < 4 && address.Op == Op.Add && address.In[1].IsConst; depth++)
            {
                offset += address.In[1].Imm;
                address = address.In[0];
            }
            return (address, offset);
        }
        // An address as the sum it is: its constant part, and its other terms ("items + index * 8 + 0x20" is the
        // same place however the compiler ordered the additions).
        static void Terms(Node n, List<(Node Term, long Scale)> terms, ref long constant, int depth)
        {
            if (n.IsConst) constant += n.Imm;
            else if (n.Op == Op.Add && depth < 6)
            {
                Terms(n.In[0], terms, ref constant, depth + 1);
                Terms(n.In[1], terms, ref constant, depth + 1);
            }
            else if (n.Op == Op.Mul && n.In[1].IsConst) terms.Add((n.In[0], n.In[1].Imm));
            else if (n.Op == Op.Shl && n.In[1].IsConst && n.In[1].Imm is >= 0 and < 32) terms.Add((n.In[0], 1L << (int)n.In[1].Imm));
            else terms.Add((n, 1));
        }
        static bool SameAddress(Node a, Node b)
        {
            if (ReferenceEquals(a, b)) return true;
            var termsA = new List<(Node Term, long Scale)>();
            var termsB = new List<(Node Term, long Scale)>();
            long constantA = 0, constantB = 0;
            Terms(a, termsA, ref constantA, 0);
            Terms(b, termsB, ref constantB, 0);
            if (constantA != constantB || termsA.Count != termsB.Count) return false;
            foreach (var term in termsA)
            {
                int at = termsB.FindIndex(t => ReferenceEquals(t.Term, term.Term) && t.Scale == term.Scale);
                if (at < 0) return false;
                termsB.RemoveAt(at);
            }
            return true;
        }
        Node? sp0 = fn.Params.GetValueOrDefault(fn.Regs.StackPointer);
        IReadOnlyDictionary<ulong, string>? imported = (model.Image as ElfImage)?.ImportStubs;
        // (Where the method ends, and how long a call instruction is: 4 bytes on ARM64, 5 on x64.)
        ulong end = context.NextFunctionStart(fn.Address);
        ulong callLength = model.Image.Arch == CpuArch.Arm64 ? 4UL : 5UL;

        foreach (Block b in fn.Blocks)
        {
            for (int k = 0; k < b.Nodes.Count; k++)
            {
                Node call = b.Nodes[k];
                if (call.Dead || call.Op != Op.Call || call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info) continue;
                ulong target = info.Target;
                if (context.IsManaged(target) || KindOf(target) != HelperKind.None) continue;
                ulong onward = code.ThunkTarget(target);
                ulong function = onward != 0 ? onward : target;
                if (context.IsManaged(function)) continue;
                // (A function the binary imports by name is the C or C++ runtime's, whatever its calls look like.)
                if (imported != null && (imported.ContainsKey(target) || imported.ContainsKey(function))) continue;

                SiteTrait traits = SiteTrait.None;
                Node? a0 = Normalizer.IntArg(call, 0), a1 = Normalizer.IntArg(call, 1), a2 = Normalizer.IntArg(call, 2);
                if (info.NoReturn || b.Nodes[^1].Op == Op.Unreachable && k == b.Nodes.Count - 2) traits |= SiteTrait.NoReturn;
                if (call.Addr != 0 && end != 0 && call.Addr + callLength >= end) traits |= SiteTrait.EndsMethod;
                if (IsClass(a0)) traits |= SiteTrait.Class0;
                if (IsClass(a1)) traits |= SiteTrait.Class1;
                if (a0 is { IsConst: true } && model.ResolveUsageSlot(a0.UImm) != null) traits |= SiteTrait.SlotAddress0;
                if (a0 != null && a0.IsConstValue(0)) traits |= SiteTrait.Zero0;
                if (a1 is { IsConst: true } && a1.Imm is >= 0 and < 0x10000) traits |= SiteTrait.Small1;
                if (IsMethodOrZero(a1)) traits |= SiteTrait.Method1;
                if (a0 != null && !a0.IsConstValue(0) && IsMethodOrZero(a0)) traits |= SiteTrait.Method0;
                if (a0 is { IsConst: true } && a0.Imm is >= 0 and < 0x10000) traits |= SiteTrait.Small0;
                if (a0 is { IsConst: true } && a0.UImm >= 0x10000 && IsMemberText(model, texts, a0.UImm)) traits |= SiteTrait.Text0;
                if (a1 != null && sp0 != null && ReferenceEquals(Split(a1).Base, sp0)) traits |= SiteTrait.Frame1;
                if (a2 is { IsConst: true } && a2.Imm is >= 0 and < 0x10000) traits |= SiteTrait.Small2;
                if (a0 != null && ((a0.IsConst && a0.UImm >= 0x10000) || (sp0 != null && ReferenceEquals(Split(a0).Base, sp0)))) traits |= SiteTrait.Address0;

                // The stores right before (up to the last call): one the call's arguments repeat.
                for (int back = k - 1, looked = 0; back >= 0 && looked < 4; back--)
                {
                    Node before = b.Nodes[back];
                    if (before.Dead || !before.IsEffect) continue;
                    if (before.Op != Op.Store && before.Op != Op.Load) break;
                    if (before.Op == Op.Load) continue;
                    looked++;
                    if (a0 != null && SameAddress(before.In[0], a0)) traits |= SiteTrait.StoredAt0;
                    if (a0 != null && a1 != null && SameAddress(before.In[0], a0) && ReferenceEquals(before.In[1], a1)) traits |= SiteTrait.Stored01;
                    if (a1 != null && a2 != null && SameAddress(before.In[0], a1) && ReferenceEquals(before.In[1], a2)) traits |= SiteTrait.Stored12;
                }

                // The object made just before: what the allocator returned (handed to a constructor in between).
                if (a0 is { Op: Op.Proj, Imm: 0 } && a0.In[0] is { Op: Op.Call, Aux: CallInfo { Indirect: false } maker } && KindOf(maker.Target) == HelperKind.ObjectNew)
                    traits |= SiteTrait.Made0;

                // What is done with the result.
                Node? result = null;
                if (users.TryGetValue(call, out List<Node>? projections))
                    foreach (Node p in projections)
                        if (p.Op == Op.Proj && p.Imm == 0)
                            result = p;
                if (result != null && users.TryGetValue(result, out List<Node>? readers))
                {
                    // (Handed on to the method's own return, or merged on the way there, is no use: whatever is in
                    // the result register when a method returns goes there, meant or not.)
                    // (Merged with another value first: used if what is merged is.)
                    bool Used(Node reader, int depth) =>
                        reader.Op == Op.Phi
                            ? depth < 3 && users.TryGetValue(reader, out List<Node>? onward) && onward.Any(next => Used(next, depth + 1))
                            : reader.Op is not (Op.Return or Op.TailCall);
                    if (readers.Any(reader => Used(reader, 0))) traits |= SiteTrait.ResultUsed;
                    foreach (Node reader in readers)
                    {
                        if (reader.Op is Op.CmpEq or Op.CmpNe && (reader.In[0].IsConstValue(0) || reader.In[1].IsConstValue(0))) traits |= SiteTrait.ResultTested;
                        if (reader.Op is Op.Load && ReferenceEquals(Split(reader.In[0]).Base, result)) traits |= SiteTrait.ResultDereferenced;
                        if (reader.Op is Op.Store && ReferenceEquals(Split(reader.In[0]).Base, result)) traits |= SiteTrait.ResultDereferenced;
                        if (reader.Op is Op.Add && reader.In[1].IsConst && users.TryGetValue(reader, out List<Node>? through) &&
                            through.Any(t => t.Op is Op.Load or Op.Store && ReferenceEquals(t.In[0], reader)))
                            traits |= SiteTrait.ResultDereferenced;
                        if (reader.Op == Op.Call && reader.Aux is CallInfo { Indirect: false } next && ReferenceEquals(Normalizer.IntArg(reader, 0), result) &&
                            IsConstructor(model, next.Target))
                            traits |= SiteTrait.ResultConstructed;
                        if (reader.Op == Op.Call && reader.Aux is CallInfo { NoReturn: true } && ReferenceEquals(Normalizer.IntArg(reader, 0), result))
                            traits |= SiteTrait.ResultThrown;
                    }
                }

                // The test that leads here.
                long flagOffset = long.MinValue;
                if (b.Preds.Count == 1 && b.Preds[0].Terminator is { Op: Op.Branch } branch)
                {
                    var seen = new HashSet<Node>();
                    void Walk(Node n, int depth)
                    {
                        if (depth > 6 || !seen.Add(n)) return;
                        if (n.Op == Op.Load && a0 != null)
                        {
                            var (root, offset) = Split(n.In[0]);
                            if (ReferenceEquals(root, a0) || (a0.Op == Op.Load && root.Op == Op.Load && SameAddress(root.In[0], a0.In[0])))
                            {
                                traits |= SiteTrait.BehindFlag0;
                                flagOffset = offset;
                                // (A whole pointer tested for zero, nothing else in the test.)
                                if (n.Type == VT.I64 && branch.In[0] is { Op: Op.CmpEq or Op.CmpNe } test &&
                                    ((ReferenceEquals(test.In[0], n) && test.In[1].IsConstValue(0)) || (ReferenceEquals(test.In[1], n) && test.In[0].IsConstValue(0))))
                                    traits |= SiteTrait.BehindNull0;
                            }
                            return;
                        }
                        if (n.Op == Op.Proj && n.In[0].Op == Op.Call) traits |= SiteTrait.BehindCall;
                        if (n.Op is Op.Load or Op.Call or Op.Phi or Op.Param) return;
                        foreach (Node input in n.In) Walk(input, depth + 1);
                    }
                    Walk(branch.In[0], 0);
                    if (a0 != null && branch.In[0] is { Op: Op.CmpEq or Op.CmpNe } zero &&
                        ((ReferenceEquals(zero.In[0], a0) && zero.In[1].IsConstValue(0)) || (ReferenceEquals(zero.In[1], a0) && zero.In[0].IsConstValue(0))))
                        traits |= SiteTrait.BehindTest0;
                }

                if (!roles.TryGetValue(function, out FunctionRole? role)) roles[function] = role = new FunctionRole { Address = function };
                role.Sites++;
                for (int bit = 0; bit < 32; bit++)
                    if (((uint)traits & (1u << bit)) != 0)
                        role.Traits[bit]++;
                if (flagOffset != long.MinValue) role.FlagOffsets[flagOffset] = role.FlagOffsets.GetValueOrDefault(flagOffset) + 1;
            }
        }
    }

    private static bool IsConstructor(Il2CppModel model, ulong target)
    {
        if (model.MethodsByAddress.TryGetValue(target, out List<MethodDef>? methods) && methods.Any(m => m.Name == ".ctor")) return true;
        return model.InstsByAddress.TryGetValue(target, out List<MethodInst>? insts) && insts.Any(m => m.Method.Name == ".ctor");
    }
}
