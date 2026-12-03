using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class Program
{
    private sealed class StaticEntryFixture
    {
        internal readonly ElfImage Image;
        internal readonly Il2CppModel Model;
        internal readonly MethodDef Root, Static;
        internal readonly ProgramAnalysis Analysis;
        internal readonly HirBuilder Builder;
        internal StaticEntryFixture(Action<byte[]>? alterNative = null, Action<StaticEntryFixture>? alterModel = null,
            bool lsda = false)
        {
            Image = UnwindImage(bytes =>
            {
                Ue32(bytes, UeFirst, 0xA9BF7BFD);
                Ue32(bytes, UeFirst + 4, 0x94000000U | ((UeSecond - UeFirst - 4) / 4));
                Ue32(bytes, UeFirst + 8, 0xA8C17BFD);
                Ue32(bytes, UeFirst + UeLength - 4, 0xD65F03C0);
                Ue32(bytes, UeSecond, 0x528000E0);
                Ue32(bytes, UeSecond + UeLength - 4, 0xD65F03C0);
                alterNative?.Invoke(bytes);
            }, lsda);
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "StaticEntryFixture", ImageName = "StaticEntryFixture.dll" };
            var type = new TypeDef { Index = 0, Token = 0x02000001, Assembly = assembly, Name = "Owner", Flags = 1 };
            type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type);
            TypeSig integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            Root = new MethodDef { Index = 0, Token = 0x06000001, Name = "Forward", DeclaringType = type,
                Address = UeFirst, ReturnType = integer, Flags = 6, Slot = MethodDef.InvalidSlot };
            Static = new MethodDef { Index = 1, Token = 0x06000002, Name = "ReadStatic", DeclaringType = type,
                Address = UeSecond, ReturnType = integer, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot };
            type.Methods = [Root, Static]; Model.Types = [type]; Model.Methods = [Root, Static]; Model.Assemblies = [assembly];
            Model.MethodsByAddress.Add(UeFirst, [Root]); Model.MethodsByAddress.Add(UeSecond, [Static]);
            alterModel?.Invoke(this);
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Builder = new HirBuilder(Analysis, new LiftedMethod { Method = Root, Function = Analysis.NewLifter().Lift(Root.Address),
                Abi = Analysis.Abi.For(Root, [], []), Normalization = new NormalizeResult() });
        }
        internal bool Prove() => (bool)typeof(HirBuilder).GetMethod("NativeReceiverUnused", All)!
            .Invoke(Builder, [Root, Analysis.Abi.For(Root, [], [])])!;
    }

    private static void StaticEntryForwarding()
    {
        var positive = new StaticEntryFixture();
        Check(positive.Image.TryGetLsdaFreeUnwindRange(UeFirst, out _) &&
            positive.Image.TryGetLsdaFreeUnwindRange(UeSecond, out _), "Both caller and static callee have parsed exact no-LSDA FDEs");
        Check(positive.Prove(), "Forwarding stale x0 to a zero-argument static body is allowed only after its complete raw entry proof");
        void Reject(string name, Action<byte[]>? native = null, Action<StaticEntryFixture>? model = null, bool lsda = false)
        {
            var fixture = new StaticEntryFixture(native, model, lsda);
            Check(!fixture.Prove(), name + " must not erase the receiver observation");
        }
        Reject("static target really dereferences incoming x0", b => Ue32(b, UeSecond, 0xF9400000));
        Reject("static target returns incoming x0", b => Ue32(b, UeSecond, 0xD503201F));
        Reject("static target has an explicit managed parameter", model: f =>
            f.Static.Parameters = [new ParamDef { Name = "value", Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4) }]);
        Reject("static target has unknown native code", b => Ue32(b, UeSecond + 4, 0xFFFFFFFF));
        Reject("missing static target FDE", b => Ue32(b, UeHeader + 8, 1));
        Reject("LSDA-bearing targets require their separate complete EH proof", lsda: true);
        Reject("ambiguous static target", model: f => f.Model.MethodsByAddress[UeSecond].Add(f.Root));
        Reject("static target identity differs from called address", model: f => f.Static.Address += 4);
        Reject("recursive static forwarding is not evidence", b =>
            Ue32(b, UeSecond, 0x94000000U | (unchecked((uint)((UeFirst - UeSecond) / 4)) & 0x03FFFFFFU)));
        Check(positive.Prove(), "Rejected graphs cannot pollute another builder's completed entry proof");
    }
}
