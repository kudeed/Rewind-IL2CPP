using System.Reflection;
using System.Runtime.CompilerServices;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

void Check(bool condition, string message)
{
    if (!condition) throw new InvalidDataException(message);
}
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
foreach (int version in new[] { MetaVersion.V24_0, MetaVersion.V27_0, MetaVersion.V29_0 })
{
    var image = new EmptyImage();
    var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(hidden, null,
        [typeof(NativeImage), typeof(int)], null)!.Invoke([image, version]);
    var model = (Il2CppModel)RuntimeHelpers.GetUninitializedObject(typeof(Il2CppModel));
    void Set(string field, object value) => typeof(Il2CppModel).GetField(field, hidden)!.SetValue(model, value);
    Set("<Binary>k__BackingField", binary);
    Set("_rgctxLock", new object());
    var sigs = new SigFactory(); Set("<Sigs>k__BackingField", sigs);
    TypeSig integer = sigs.Primitive(Il2CppTypeEnum.I4);
    Set("_sigByTypeIndex", new TypeSig?[] { integer });
    binary.Types.Add(new RawType { Type = Il2CppTypeEnum.I4 });
    var owner = new TypeDef { Name = "Owner", Assembly = new AssemblyModel { Name = "Synthetic" } };
    owner.Sig = sigs.TypeDef(owner);
    var definition = new MethodDef { Name = "Invoke", DeclaringType = owner, ReturnType = integer };
    model.Methods = [definition];
    var instantiated = new MethodInst { Method = definition, SpecIndex = 17,
        ClassArguments = [integer], MethodArguments = [integer], Address = 0x1234 };
    model.MethodInsts = [instantiated];
    uint Encode(UsageKind kind, int index) => ((uint)kind << 29) |
        (version >= MetaVersion.V27_0 ? ((uint)index << 1) | 1u : (uint)index);
    binary.Modules = [new RawCodeGenModule { Name = "Synthetic.dll",
        RgctxRanges = [new RawRgctxRange(0x06000001, 0, 7)], Rgctxs = [
            new(RgctxKind.Constrained, 0, Encode(UsageKind.MethodDef, 0)),
            new(RgctxKind.Constrained, 0, Encode(UsageKind.MethodRef, 0)),
            new(RgctxKind.Constrained, 0, Encode(UsageKind.MethodDef, 7)),
            new(RgctxKind.Constrained, 0, Encode(UsageKind.TypeInfo, 0)),
            new(RgctxKind.Constrained, 0, 0),
            new(RgctxKind.Class, 0, Encode(UsageKind.MethodRef, 0)),
            new(RgctxKind.Method, 0, 0)] }];
    var items = model.RgctxOf("Synthetic.dll", 0x06000001);
    Check(items.Count == 7 && items.Take(6).All(i => ReferenceEquals(i.Type, integer)),
        "The constrained type must survive independently of the target token");
    Check(items[0].Method is { SpecIndex: -1, ClassArguments.Length: 0, MethodArguments.Length: 0 } target &&
        ReferenceEquals(target.Method, definition), "A method-definition token must retain its original method identity");
    Check(ReferenceEquals(items[1].Method, instantiated),
        "A method-reference token must retain the registered instance and its arguments");
    Check(items.Skip(2).Take(4).All(i => i.Method == null),
        "Invalid, missing and non-method tokens must not invent a target or change a class entry");
    Check(ReferenceEquals(items[6].Method, instantiated), "Ordinary method RGCTX resolution must remain intact");
    Check(ReferenceEquals(items, model.RgctxOf("Synthetic.dll", 0x06000001)), "Cached lookup must preserve identities");
    Check(model.RgctxOf("Other.dll", 0x06000001).Count == 0, "Another image must not inherit the same token");
}
Console.WriteLine("CONSTRAINED_RGCTX_PASS definitions instances invalid-token versions cache");

sealed class EmptyImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public EmptyImage() { Arch = CpuArch.Arm64; PointerSize = 8; Memory = []; }
}
