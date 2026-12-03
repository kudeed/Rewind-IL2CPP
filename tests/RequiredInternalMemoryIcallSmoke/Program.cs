using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Original native and metadata required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "original-internal-memory-icall"), File.ReadAllBytes(args[1]), unity);
var discovery = HelperDiscovery.Discover(model, Directory.GetFiles("/var/tmp/cars-work/final-shared-sdk1/signatures", "*.sig"), Console.Error.WriteLine);
var program = new ProgramAnalysis(model, discovery.Helpers, discovery.Context);
var original = model.Methods.Single(method => method.Index == 52000);
Check(original.Address == 0x4bc2040 && original.Token == 0x06000131 &&
    original.FullName == "Unity.Collections.LowLevel.Unsafe.UnsafeUtility::MemCpy", "Original icall identity changed");
Check(original.ReturnType.IsVoid && original.Parameters.Length == 3 &&
    original.Parameters[0].Type is PointerSig { ElementType.IsVoid: true } &&
    original.Parameters[1].Type is PointerSig { ElementType.IsVoid: true } &&
    original.Parameters[2].Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 }, "Actual resolved original TypeSig must be void(void*,void*,long)");
var type = typeof(NativeMethodInfoReadProof).Assembly.GetType("Rewind.Analysis.Recover.KnownInternalMemoryIcallProof", true)!;
var match = type.GetMethod("TryMatch", BindingFlags.Static | BindingFlags.NonPublic)!;
bool Match(NativeImage image, ulong start, ulong end, byte register, MethodDef[] methods, Func<ulong, HelperInfo?> resolver)
    => (bool)match.Invoke(null, [image, start, end, register, methods, resolver])!;
for (byte register = 0; register <= 8; register++)
    Check(Match(model.Image, original.Address, original.Address + 84, register, [original], program.Helpers.At) == (register is >= 3 and <= 7),
        "Only the original wrapper's higher GP inputs are excluded");
if (model.Image is not ElfImage originalElf) throw new InvalidDataException("Original ELF required for exception-path negatives");
var exceptionCache = (Dictionary<ulong, ItaniumExceptionTable?>)(typeof(ElfImage)
    .GetField("_tables", BindingFlags.Instance | BindingFlags.NonPublic)?.GetValue(originalElf)
    ?? throw new InvalidDataException("Exact original exception table cache required"));
Check(exceptionCache.TryGetValue(original.Address, out var originalExceptionTable) && originalExceptionTable == null,
    "Original canonical wrapper must have no exception table");
try
{
    foreach (var site in new[] {
        new CallSite(original.Address + 44, original.Address + 48, original.Address + 84, 0),
        new CallSite(original.Address + 44, original.Address + 48, original.Address + 84, 1, 1, true),
        new CallSite(original.Address + 44, original.Address + 48, original.Address + 84, 1, -1),
        new CallSite(original.Address + 44, original.Address + 48, original.Address + 84, 1, 1),
    })
    {
        exceptionCache[original.Address] = new ItaniumExceptionTable { CallSites = [site] };
        Check(!Match(model.Image, original.Address, original.Address + 84, 4, [original], program.Helpers.At),
            "Any unscanned landing pad must reject, including cleanup/catch-all/negative-filter");
    }
    exceptionCache[original.Address] = new ItaniumExceptionTable { CallSites = [new CallSite(original.Address + 44, original.Address + 48, 0, 0)] };
    Check(Match(model.Image, original.Address, original.Address + 84, 4, [original], program.Helpers.At),
        "A no-landing-pad call-site record introduces no handler path");
}
finally { exceptionCache[original.Address] = originalExceptionTable; }
var proofMethod = typeof(NativeMethodInfoReadProof).GetMethod("Prove", BindingFlags.Instance | BindingFlags.NonPublic)!;
for (byte register = 3; register < 8; register++)
    Check((bool)proofMethod.Invoke(new NativeMethodInfoReadProof(program), [original.Address, register])!, "Production transitive proof must use the exact original icall certificate");
var wrapperAbi = program.Abi.For(original, [], []);
Check(wrapperAbi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == 3 &&
    new NativeMethodInfoReadProof(program).TryProve(original, wrapperAbi) != null, "Actual three-argument wrapper ABI must exclude its hidden x3");

// The complete original byte pattern is relocated into separate code, literal,
// and private-cache sections. Mutations below must reject rather than infer ABI.
uint[] words = Enumerable.Range(0, 21).Select(i => model.Image.U32(original.Address + (ulong)i * 4)).ToArray();
words[3] = 0xd0000016; // ADRP x22, 0x3000 at 0x100c.
words[6] = 0xf94002c3; // LDR x3, [x22].
words[9] = 0xb0000000; // ADRP x0, 0x2000 at 0x1024.
words[10] = 0x91000000; // ADD x0, x0, #0.
words[11] = 0x94000035; // BL 0x1100 at 0x102c.
words[13] = 0xf90002c0; // STR x0, [x22].
var synthetic = new IcallImage(words);
MethodDef Clone()
{
    var owner = new TypeDef { Assembly = new AssemblyModel { Name = original.DeclaringType.Assembly.Name },
        Name = original.DeclaringType.Name, Namespace = original.DeclaringType.Namespace };
    return new MethodDef { Index = original.Index, Token = original.Token, Address = 0x1000,
        Name = original.Name, DeclaringType = owner, Flags = original.Flags, ImplFlags = original.ImplFlags,
        ReturnType = original.ReturnType, Parameters = original.Parameters.Select(p => new ParamDef { Position = p.Position, Type = p.Type, Name = p.Name }).ToArray() };
}
HelperInfo exact = new(HelperKind.ResolveICall, 1, false, true, "original resolver contract");
HelperInfo? Resolve(ulong address) => address == 0x1100 ? exact : null;
bool Fixture(IcallImage? image = null, MethodDef[]? methods = null, Func<ulong, HelperInfo?>? resolver = null, byte register = 4,
    ulong start = 0x1000, ulong end = 0x1054) => Match(image ?? synthetic, start, end, register, methods ?? [Clone()], resolver ?? Resolve);
Check(Fixture(), "Canonical relocated fixture must match");
for (int i = 0; i < words.Length; i++)
{
    var mutated = new IcallImage(words); mutated.Word(i, 0xffffffff);
    Check(!Fixture(mutated), "Every original instruction is necessary, index=" + i);
}
Check(!Fixture(register: 2) && !Fixture(register: 8), "Explicit arguments and unsupported registers remain rejected");
Check(!Fixture(start: 0x1004) && !Fixture(end: 0x1050) && !Fixture(end: 0x1058), "Interior and truncated/extended ranges remain rejected");
Check(!Fixture(methods: []) && !Fixture(methods: [Clone(), Clone()]), "Missing or ambiguous original metadata remains rejected");
Check(!Fixture(resolver: _ => null), "Unknown resolver cannot certify the hidden register");
foreach (var helper in new[] { exact with { Kind = HelperKind.None }, exact with { IntArgs = 2 },
    exact with { NoReturn = true }, exact with { ReturnsValue = false } })
    Check(!Fixture(resolver: _ => helper), "Every exact resolver ABI component is required");
void RejectMetadata(Action<MethodDef> change, string reason)
{
    var method = Clone(); change(method); Check(!Fixture(methods: [method]), reason);
}
RejectMetadata(m => m.Address += 4, "Exact original method start required");
RejectMetadata(m => m.Name = "MemMove", "A different memory service is not accepted by resemblance");
RejectMetadata(m => m.DeclaringType.Assembly.Name = "Assembly-CSharp", "Original assembly identity required");
RejectMetadata(m => m.DeclaringType.Namespace = "Other", "Original type identity required");
RejectMetadata(m => m.Flags &= unchecked((ushort)~MethodDef.Static), "An instance receiver changes the ABI");
RejectMetadata(m => m.Flags |= MethodDef.Virtual, "Virtual dispatch requires a different proof");
RejectMetadata(m => m.Flags |= MethodDef.Abstract, "An abstract method cannot bind this wrapper");
RejectMetadata(m => m.ImplFlags = 0, "InternalCall metadata required");
RejectMetadata(m => m.GenericParameters = [new GenericParam()], "Generic method context cannot be discarded");
RejectMetadata(m => m.DeclaringType.GenericParameters = [new GenericParam()], "Generic owner context cannot be discarded");
RejectMetadata(m => m.ReturnType = m.Parameters[2].Type, "A nonvoid return cannot use the void service contract");
RejectMetadata(m => m.Parameters[0].Type = m.Parameters[2].Type, "Destination must be void pointer");
RejectMetadata(m => m.Parameters[1].Type = m.Parameters[2].Type, "Source must be void pointer");
RejectMetadata(m => m.Parameters[2].Type = m.Parameters[0].Type, "Size must be signed int64");
RejectMetadata(m => m.Parameters[1].Position = 0, "Original parameter order must be valid");
RejectMetadata(m => m.Parameters = m.Parameters[..2], "All three original explicit parameters required");
var nonzero = new IcallImage(words); nonzero.Cache(0x1100);
Check(!Fixture(nonzero), "A preinitialized arbitrary indirect pointer is not a private lazy icall cache");
var mismatch = new IcallImage(words); mismatch.Word(13, 0xf90006c0);
Check(!Fixture(mismatch), "Resolver result must be stored into the exact loaded cache slot");
var wrongName = new IcallImage(words); wrongName.Text("Unity.Collections.LowLevel.Unsafe.UnsafeUtility::MemCpy(System.Void*,System.Void*,System.UInt64)");
Check(!Fixture(wrongName), "The complete original overload literal must match");
foreach (int section in new[] { 0, 1, 2 })
{
    var altered = new IcallImage(words);
    var existing = altered.Sections[section];
    altered.Sections[section] = existing with { Flags = section == 0 ? SectionFlags.Read : SectionFlags.Read | SectionFlags.Execute };
    Check(!Fixture(altered), "Code, readonly text and writable noncode cache permissions required");
}

// Only newly affected real closures are checked; existing accepted direct-input
// suites are reused by hash. Preserve managed inputs, target and call operation.
// Contact is a caller of Reduce; its own hidden argument is a separate ABI
// obligation. This rule proves the original callee's input only, then the
// remaining native batch checks whether the actual caller becomes recoverable.
foreach (int index in new[] { 29654 })
{
    var callee = model.Methods.Single(m => m.Index == index);
    var abi = program.Abi.For(callee, [], []);
    Check(new NativeMethodInfoReadProof(program).TryProve(callee, abi) != null, "New original memory-icall closure must prove: " + callee.FullName);
    var slotsMethod = typeof(ProgramAnalysis).GetMethod("SlotsFrom", BindingFlags.Static | BindingFlags.NonPublic)!;
    object shape = slotsMethod.Invoke(null, [abi, RegisterModel.Arm64]) ?? throw new InvalidDataException("Original call shape required");
    var slots = (List<ArgSlot>)(shape.GetType().GetField("Slots", BindingFlags.Instance | BindingFlags.Public)?.GetValue(shape)
        ?? throw new InvalidDataException("Original call slots required"));
    var block = new Block { Id = 0 };
    var inputs = slots.Select((_, i) => new Node { Op = Op.Param, Type = VT.I64, Imm = i, Block = block }).ToArray();
    var info = new CallInfo { Target = callee.Address, Slots = slots.ToList() };
    var call = new Node { Op = Op.Call, Block = block, In = inputs.ToArray(), Aux = info };
    block.Nodes.Add(call);
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    int hidden = slots.IndexOf(new(ArgSlotKind.IntReg, abi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position));
    Check(hidden >= 0 && DirectMethodInfoInputs.Trim(program, fn) == 1, "Only the original hidden input must be removed");
    Check(call.In.SequenceEqual(inputs.Where((_, i) => i != hidden)) && call.Op == Op.Call && info.Target == callee.Address,
        "Actual managed inputs and the original call remain unchanged");
}
var contact = model.Methods.Single(method => method.Index == 29660);
Check(new NativeMethodInfoReadProof(program).TryProve(contact, program.Abi.For(contact, [], [])) == null,
    "Unproved whole-caller hidden-input independence must remain rejected independently of its proved Reduce callee");
Console.WriteLine("INTERNAL_MEMORY_ICALL_PASS original-model-types wrapper-GP3..7 exact-instructions complete-overload private-zero-cache resolver-contract metadata-negatives real-closures original-input-identity");

sealed class IcallImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public IcallImage(uint[] words)
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x3000];
        for (int i = 0; i < words.Length; i++) Word(i, words[i]);
        Sections.Add(new ImageSection(".text", 0x1000, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        Sections.Add(new ImageSection(".rodata", 0x2000, 0x1000, SectionFlags.Read));
        Sections.Add(new ImageSection(".bss", 0x3000, 0x1000, SectionFlags.Read | SectionFlags.Write));
        Text("Unity.Collections.LowLevel.Unsafe.UnsafeUtility::MemCpy(System.Void*,System.Void*,System.Int64)");
    }
    public void Word(int index, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(index * 4), value);
    public void Cache(ulong value) => BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan(0x2000), value);
    public void Text(string value) { Memory.AsSpan(0x1000, 0x1000).Clear(); Encoding.UTF8.GetBytes(value + "\0").CopyTo(Memory, 0x1000); }
}
