using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class ReadonlyFixture
{
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal ReadonlyFixture()
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        var image = new EmptyImage();
        var metadataConstructor = typeof(MetadataFile).GetConstructor(flags, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binaryConstructor = typeof(Il2CppBinary).GetConstructor(flags, null,
            [typeof(NativeImage), typeof(int)], null)!;
        var metadata = (MetadataFile)metadataConstructor.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)binaryConstructor.Invoke([image, MetaVersion.V31_1]);
        Model = new Il2CppModel(image, metadata, binary);
        Analysis = new ProgramAnalysis(Model, new RuntimeHelpers());
    }
    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
