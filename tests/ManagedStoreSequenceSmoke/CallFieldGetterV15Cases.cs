using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;
using Rewind.Analysis.Recover;

internal static class CallFieldGetterV15Cases
{
    internal static void Run()
    {
        int checks = 0;
        void Check(bool result, string why) { if (!result) throw new InvalidOperationException(why); checks++; }
        uint[] level = [0xF81F0FFE, 0x94003A60, 0xB4000080, 0xB9405C00, 0xF84107FE, 0xD65F03C0, 0x97F9D25B];
        uint[] tries = [0xF81F0FFE, 0x94003547, 0xB4000080, 0xB9406400, 0xF84107FE, 0xD65F03C0, 0x97F9CD42];
        bool Null(ulong address) => address == 0x1F2D9EC;
        Check(Arm64CallFieldGetter.Matches(level, 0x20B9068, 0x20C79EC, 0xB8, 4, Null), "original public level getter keeps private producer and null edge");
        Check(Arm64CallFieldGetter.Matches(tries, 0x20BA4CC, 0x20C79EC, 0xC8, 4, Null), "original public try-count getter keeps private producer and null edge");
        foreach (var (words, start, offset) in new[] { (level, 0x20B9068UL, 0xB8), (tries, 0x20BA4CCUL, 0xC8) })
        {
            for (int i = 0; i < words.Length; i++)
            {
                uint[] changed = (uint[])words.Clone(); changed[i] ^= 1;
                Check(!Arm64CallFieldGetter.Matches(changed, start, 0x20C79EC, offset, 4, Null), "changed complete native word " + i);
            }
            Check(!Arm64CallFieldGetter.Matches(words, start, 0x20C79F0, offset, 4, Null), "wrong original producer must not match");
            Check(!Arm64CallFieldGetter.Matches(words, start, 0x20C79EC, offset, 4, _ => false), "unproved null helper is retained");
            Check(!Arm64CallFieldGetter.Matches(words, start, 0x20C79EC, offset + 4, 4, Null), "different original field is not substituted");
            Check(!Arm64CallFieldGetter.Matches(words, start, 0x20C79EC, offset, 8, Null), "wrong physical return width");
            Check(!Arm64CallFieldGetter.Matches(words[..^1], start, 0x20C79EC, offset, 4, Null), "truncated null exception edge");
            Check(!Arm64CallFieldGetter.Matches([.. words, 0xD503201F], start, 0x20C79EC, offset, 4, Null), "extra native effects not ignored");
        }
        var sigs = new SigFactory();
        var owner = new TypeDef { Name = "Owner", Assembly = new AssemblyModel { Name = "CallFieldGetterProof" } };
        owner.Sig = sigs.TypeDef(owner);
        foreach (int width in new[] { 4, 8 })
        {
            TypeSig ret = width == 4 ? sigs.Primitive(Il2CppTypeEnum.I4) : owner.Sig;
            MethodAbi Make()
            {
                var abi = new MethodAbi { Known = true, Return = ReturnKind.Integer, ReturnSize = width, ReturnType = ret };
                abi.Params.Add(new(ParamRole.This, -1, owner.Sig, PassKind.Integer, 0, false, 8));
                abi.Params.Add(new(ParamRole.MethodInfo, -1, null, PassKind.Integer, 1, false, 8));
                return abi;
            }
            bool Valid(MethodAbi abi) => Arm64CallFieldGetter.AbiContract(abi, owner.Sig, ret, width, RegisterModel.Arm64);
            Check(Valid(Make()), "exact reference producer/scalar getter physical ABI " + width);
            void Reject(string why, Action<MethodAbi> mutate)
            { var abi = Make(); mutate(abi); Check(!Valid(abi), why); }
            Reject("unknown physical ABI", abi => abi.Known = false);
            Reject("fully shared runtime ABI", abi => abi.UsesFullySharedRuntime = true);
            Reject("wrong return register bank", abi => abi.Return = ReturnKind.FloatAggregate);
            Reject("wrong return extent", abi => abi.ReturnSize += 4);
            Reject("wrong original receiver register", abi => abi.Params[0] = abi.Params[0] with { Position = 2 });
            Reject("wrong original MethodInfo register", abi => abi.Params[1] = abi.Params[1] with { Position = 3 });
            Reject("undeclared physical argument", abi => abi.Params.Add(abi.Params[1]));
        }
        Console.WriteLine("v15 original public call-field getter checks=" + checks + "; no original semantic credit");
    }
}
