using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

void Check(bool value, string message) { if (!value) throw new InvalidDataException(message); }
var scan = typeof(NativeMethodInfoReadProof).GetMethod("Scan", BindingFlags.Static | BindingFlags.NonPublic)!;
var excludes = typeof(NativeMethodInfoReadProof).GetMethod("ReturnExcludesRegister", BindingFlags.Static | BindingFlags.NonPublic)!;
bool Scan(uint[] words, byte register, Func<ulong, bool>? callee = null, bool returnSafe = true)
    => (bool)scan.Invoke(null, [new CodeImage(words), 0x1000UL, 0x1000UL + (ulong)words.Length * 4, register, null, null, callee, returnSafe])!;
const uint ret = 0xd65f03c0;
for (byte register = 0; register < 8; register++)
{
    uint read = 0xaa0003e0u | (uint)register << 16, kill = 0xd2800000u | register;
    Check(Scan([ret], register), "Exact ABI can exclude each hidden GP register from return values");
    Check(!Scan([ret], register, returnSafe: false), "An unknown return ABI must retain each hidden GP register");
    Check(Scan([kill, ret], register, returnSafe: false), "A proven original overwrite permits returning the new value instead of the hidden input");
    Check(!Scan([read, ret], register), "An actual GP read must reject independence");
    Check(Scan([kill, read, ret], register), "An exact full overwrite ends the original input lifetime");
    Check(!Scan([0xf9000120u | register, ret], register), "Storing the original register must reject independence");
    Check(Scan([0x1e222820u, ret], register), "Scalar FP register indices must not alias original GP registers");
    Check(!Scan([0xffffffffu, ret], register), "Unknown instructions remain explicit");
    Check(!Scan([0x94000004u, ret], register), "An unknown direct call cannot discard a hidden input");
    Check(Scan([0x94000004u, ret], register, _ => true), "An independently proved callee can preserve the input without observing it");
    Check(!Scan([0x94000004u, read, ret], register, _ => true), "A callee is never an invented physical register clobber");
    Check(!Scan([0xb4000049u, kill, read, ret], register), "Every conditional path must exclude an input read");
    Check(Scan([0xb4000069u, kill, ret, kill, ret], register), "Both original CFG paths can independently overwrite the input");
}
Check(!Scan([ret], 8), "A stack or return-buffer slot cannot be treated as a hidden GP argument");
Check(Scan([0xd53bd057u, ret], 1) && Scan([0xd53bd057u, ret], 2), "The exact original TPIDR_EL0 read has no hidden GP source");
Check(!Scan([0xd51bd042u, ret], 2), "A system write must not be mistaken for the original TLS read");
Check(Scan([0x6e0c0465u, ret], 5), "Original SIMD element insertion writes v5, not hidden GP x5");
Check(!Scan([0x4e040c40u, ret], 2), "A GP-to-SIMD insertion really consumes the original hidden input");
Check(Scan([0x0eaad400u, 0x2e20dc00u, 0x7e30d800u, ret], 2), "Original vector subtraction, multiplication and reduction use only SIMD operands");
Check(!Scan([0x9b261ca8u, ret], 5) && !Scan([0x9b261ca8u, ret], 6) && !Scan([0x9b261ca8u, ret], 7) && Scan([0x9b261ca8u, ret], 1), "Signed multiply-add must inspect all three actual GP sources");
Check(!Scan([0x1ac42068u, ret], 3) && !Scan([0x1ac42068u, ret], 4) && Scan([0x1ac42068u, ret], 5), "Variable shifts must inspect both actual GP source registers");
Check(Scan(Enumerable.Repeat(0xd503201fu, 300).Append(ret).ToArray(), 1), "An original bounded CFG larger than256 instructions can be proved without dropping any instruction");
foreach (bool load in new[] { true, false })
{
    uint word = 0x0c000000u | 1u << 30 | (load ? 1u << 22 : 0) | 2u << 10 | 1u << 5;
    foreach (bool post in new[] { false, true })
    {
        uint actual = word | (post ? 0x009f0000u : 0);
        var decoded = A64Decoder.Decode(actual, 0x1000);
        Check(decoded.Op == A64Op.VecOp && (VecKind)decoded.Imm == (load ? VecKind.LoadStructure : VecKind.StoreStructure) && decoded.Rn == 1 && decoded.Mode == (post ? A64Mode.PostIndex : A64Mode.Offset), "Original structure-memory word must bind its real GP base/writeback mode");
        Check(!Scan([actual, ret], 1), "A structure load/store really consumes its hidden-register GP base");
        Check(!Scan([actual, ret], 5), "Unreviewed structure memory semantics cannot enter the SIMD-only arithmetic whitelist");
    }
    uint registerPost = word | 0x00820000u;
    Check(!Scan([registerPost, ret], 1) && !Scan([registerPost, ret], 2), "Unproved structure register post-index must retain both base and offset registers");
}
// Exact Support transitive native words: DUP scalar reads SIMD lanes only;
// EXTR reads both GP sources before any destination overwrite.
uint dupScalar = 0x5e0c0401u;
Check(A64Decoder.Decode(dupScalar, 0x1000).Op == A64Op.DupScalar, "Actual FirstVertex word must retain canonical SIMD DUP identity");
Check(Scan([dupScalar, ret], 5) && Scan([dupScalar | (5u << 5), ret], 5), "SIMD element source register v5 is independent from hidden GP x5");
Check(!Scan([dupScalar, 0xaa0503e0u, ret], 5), "A SIMD write never invents a GP input overwrite");
uint extr = 0x13897e69u;
var originalExtr = A64Decoder.Decode(extr, 0x1000);
Check(originalExtr.Op == A64Op.Extr && originalExtr.Rn == 19 && originalExtr.Rm == 9, "Actual CubeOffset word must bind both canonical GP sources");
Check(Scan([extr, ret], 5), "EXTR with unrelated source and destination registers is independent");
Check(!Scan([(extr & ~(31u << 5)) | (5u << 5), ret], 5), "EXTR really reads its first GP source");
Check(!Scan([(extr & ~(31u << 16)) | (5u << 16), ret], 5), "EXTR really reads its second GP source");
Check(Scan([(extr & ~31u) | 5u, ret], 5, returnSafe: false), "An unrelated-source EXTR destination is a physical overwrite");
Check(!Scan([(extr & ~31u & ~(31u << 5)) | 5u | (5u << 5), ret], 5), "EXTR source reads precede its same-register destination overwrite");
bool Excludes(ReturnKind kind, int size, byte register, bool known = true)
    => (bool)excludes.Invoke(null, [new MethodAbi { Return = kind, ReturnSize = size, Known = known }, register])!;
Check(Excludes(ReturnKind.Void, 0, 0) && Excludes(ReturnKind.FloatAggregate, 16, 1), "Void and FP aggregate return ABIs exclude GP argument values");
Check(!Excludes(ReturnKind.Integer, 8, 0) && Excludes(ReturnKind.Integer, 8, 1), "An integer return observes only x0");
Check(!Excludes(ReturnKind.StructInRegisterPair, 16, 1) && Excludes(ReturnKind.StructInRegisterPair, 16, 2), "A GP-pair return can observe both x0 and x1");
Check(!Excludes(ReturnKind.Integer, 0, 1) && !Excludes(ReturnKind.StructInRegisterPair, 8, 2) && !Excludes(ReturnKind.Void, 0, 1, false), "Invalid widths and unknown ABI must reject independence");
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Original native and metadata required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "original-direct-hidden-input"), File.ReadAllBytes(args[1]), unity);
var discovered = HelperDiscovery.Discover(model, Directory.GetFiles("/var/tmp/cars-work/final-shared-sdk1/signatures", "*.sig"), Console.Error.WriteLine);
var program = new ProgramAnalysis(model, discovered.Helpers, discovered.Context);
// Original registered slow services are explicit one-GP-argument, pointer-return
// contracts. This checks the production predicate; no call is treated as a GP kill.
var runtimeInputProof = typeof(NativeMethodInfoReadProof).GetMethod("RuntimeDoesNotReadRegister", BindingFlags.Instance | BindingFlags.NonPublic)!;
bool ServiceExcludes(NativeMethodInfoReadProof inputProof, ulong address, byte register)
    => (bool)runtimeInputProof.Invoke(inputProof, [address, register])!;
var originalServiceProof = new NativeMethodInfoReadProof(program);
foreach (var service in new[] { (Address: 0x237a7b4UL, Kind: HelperKind.ClassInitSlow), (Address: 0x237a810UL, Kind: HelperKind.RgctxInitSlow) })
{
    Check(program.Helpers.At(service.Address) is { IntArgs: 1, NoReturn: false, ReturnsValue: true } helper && helper.Kind == service.Kind, "Actual original slow service contract changed");
    Check(!ServiceExcludes(originalServiceProof, service.Address, 0), "Original slow service really consumes x0");
    for (byte register = 1; register < 8; register++) Check(ServiceExcludes(originalServiceProof, service.Address, register), "Original one-GP-argument slow service excludes higher hidden GP inputs");
}
var fixtureServices = new RuntimeHelpers();
var serviceFixtureProof = new NativeMethodInfoReadProof(new ProgramAnalysis(model, fixtureServices));
const ulong serviceAddress = 0x100000000000UL;
foreach (HelperKind kind in new[] { HelperKind.ClassInitSlow, HelperKind.RgctxInitSlow })
{
    fixtureServices.Add(serviceAddress, new HelperInfo(kind, 1, false, true, "exact fixture slow service"));
    Check(ServiceExcludes(serviceFixtureProof, serviceAddress, 5), "Exact registered slow service contract is permitted");
    foreach (var changed in new[] { new HelperInfo(kind, 2, false, true, "wrong arity"), new HelperInfo(kind, 1, true, true, "nonreturning"), new HelperInfo(kind, 1, false, false, "no pointer result"), new HelperInfo(HelperKind.None, 1, false, true, "unknown kind") })
    {
        fixtureServices.Add(serviceAddress, changed);
        Check(!ServiceExcludes(serviceFixtureProof, serviceAddress, 5), "A changed slow service contract cannot certify an input");
    }
}
Check(!ServiceExcludes(serviceFixtureProof, serviceAddress + 4, 5), "An unknown original service is never inferred from its call shape");
var method = model.Methods.Single(m => m.Index == 25586);
Check(method.FullName == "GameManager::LocalizeUI", "Original direct callee identity changed");
var resolved = program.Resolve(method.Address);
Check(!resolved.Forwarded && resolved.Methods.Count == 1 && ReferenceEquals(resolved.Methods[0], method) && resolved.Insts.Count == 0,
    "Original direct LocalizeUI target must bind uniquely without argument scoring");
Check(new NativeMethodInfoReadProof(program).TryProve(method, program.Abi.For(method, [], [])) != null,
    "Original transitive twelve-callee hidden input proof failed");
var generalized = new NativeMethodInfoReadProof(program);
var privateProof = typeof(NativeMethodInfoReadProof).GetMethod("Prove", BindingFlags.Instance | BindingFlags.NonPublic)!;
var slotsFrom = typeof(ProgramAnalysis).GetMethod("SlotsFrom", BindingFlags.Static | BindingFlags.NonPublic)!;
var actualProofFailures = new List<string>();
foreach (var copy in new[] { (Actual: 0x3e55900UL, Original: 0x3e34158UL), (Actual: 0x2688db8UL, Original: 0x3e33d94UL), (Actual: 0x2688e7cUL, Original: 0x3e33e58UL) })
{
    Check(program.ExactCopies.Copies.TryGetValue(copy.Actual, out var originals) && originals.SequenceEqual(new[] { copy.Original }) && !program.NearCopies.ContainsKey(copy.Actual), "Actual Support transitive identity must be a unique strict CopyMatcher result, never a near copy");
    var resolvedCopy = program.Resolve(copy.Actual);
    Check(!resolvedCopy.Forwarded && resolvedCopy.Methods.All(m => m.Address == copy.Original) && resolvedCopy.Insts.All(i => i.Address == copy.Original) && resolvedCopy.Insts.Count > 0, "Actual exact-copy closed original ABI identity changed");
    if (!(bool)privateProof.Invoke(generalized, [copy.Actual, (byte)5])!) actualProofFailures.Add("strict exact copy @0x" + copy.Actual.ToString("x"));
    Check(!(bool)privateProof.Invoke(new NativeMethodInfoReadProof(program), [copy.Actual, (byte)0])!, "An exact-copy identity never permits its genuinely consumed x0");
    program.NearCopies.Add(copy.Actual, [copy.Original]);
    try { Check(!(bool)privateProof.Invoke(new NativeMethodInfoReadProof(program), [copy.Actual, (byte)5])!, "Near-copy fingerprints are not a strict ABI certificate"); }
    finally { program.NearCopies.Remove(copy.Actual); }
    var saved = program.ExactCopies.Copies[copy.Actual];
    program.ExactCopies.Copies[copy.Actual] = [copy.Original, 0x2625c80UL];
    try { Check(!(bool)privateProof.Invoke(new NativeMethodInfoReadProof(program), [copy.Actual, (byte)5])!, "Multiple original copy identities remain ambiguous"); }
    finally { program.ExactCopies.Copies[copy.Actual] = saved; }
    Check(!(bool)privateProof.Invoke(new NativeMethodInfoReadProof(program), [copy.Actual + 4, (byte)5])!, "An interior instruction is not an exact original function ABI identity");
}
foreach (var expected in new[] { (Index: 29409, Register: 1), (Index: 29645, Register: 5), (Index: 30041, Register: 1), (Index: 29521, Register: 2) })
{
    var nativeMethod = model.Methods.Single(m => m.Index == expected.Index);
    var nativeAbi = program.Abi.For(nativeMethod, [], []);
    Check(nativeAbi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == expected.Register, "Actual closed callee hidden register changed");
    var nativeCertificate = generalized.TryProve(nativeMethod, nativeAbi);
    if (nativeCertificate == null) { actualProofFailures.Add(nativeMethod.FullName + " @0x" + nativeMethod.Address.ToString("x") + " hiddenGP" + expected.Register); continue; }
    object originalShape = slotsFrom.Invoke(null, [nativeAbi, RegisterModel.Arm64]) ?? throw new InvalidDataException("Original ABI shape missing");
    var originalSlots = (List<ArgSlot>)(originalShape.GetType().GetField("Slots", BindingFlags.Instance | BindingFlags.Public)?.GetValue(originalShape) ?? throw new InvalidDataException("Original ABI slots missing"));
    var originalInputs = originalSlots.Select((_, i) => new Node { Op = Op.Param, Type = VT.I64, Imm = i }).ToArray();
    var nativeBlock = new Block { Id = 0 }; var nativeFunction = new Function { Regs = RegisterModel.Arm64, Blocks = [nativeBlock] };
    var nativeCall = new Node { Op = Op.Call, Block = nativeBlock, In = originalInputs.ToArray(), Aux = new CallInfo { Target = nativeMethod.Address, Slots = originalSlots.ToList() } };
    nativeBlock.Nodes.Add(nativeCall);
    Check(DirectMethodInfoInputs.Trim(program, nativeFunction) == 1, "The exact original x1/x2/x5 direct hidden input must be trimmed");
    int hiddenIndex = originalSlots.IndexOf(new(ArgSlotKind.IntReg, expected.Register));
    Check(hiddenIndex >= 0 && nativeCall.In.SequenceEqual(originalInputs.Where((_, i) => i != hiddenIndex)), "All original managed input identities/order must remain after generalized trimming");
    if (expected.Index == 30041)
        Check(!(bool)privateProof.Invoke(generalized, [nativeMethod.Address, (byte)0])!, "A cached x1 certificate must never certify this callee's genuinely read x0");
}
if (actualProofFailures.Count != 0)
{
    var cache = (Dictionary<(ulong Address, byte Register), bool>)(typeof(NativeMethodInfoReadProof).GetField("_proved", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(generalized) ?? throw new InvalidDataException("Actual failed proof cache missing"));
    var failures = cache.Where(v => !v.Value).Select(v =>
    {
        var range = program.RangeOf(v.Key.Address);
        var instructions = new List<object>();
        if (range is { } r)
        for (ulong pc = r.Start; pc < r.End; pc += 4)
        {
            uint word = model.Image.U32(pc); var op = A64Decoder.Decode(word, pc);
            var helper = program.Helpers.At(op.Target);
            instructions.Add(new { pc = $"0x{pc:x}", word = $"0x{word:x8}", operation = op.Op.ToString(), op.Rd, op.Rn, op.Rm, op.Ra, op.Vector,
                target = $"0x{op.Target:x}", helper = helper == null ? null : new { kind = helper.Kind.ToString(), helper.IntArgs, helper.NoReturn, helper.ReturnsValue } });
        }
        return new { address = $"0x{v.Key.Address:x}", register = v.Key.Register, instructions };
    }).ToArray();
    Console.Error.WriteLine("SAME_FAILED_PROOF_CACHE=" + System.Text.Json.JsonSerializer.Serialize(failures));
}
Check(actualProofFailures.Count == 0, "Actual original callees consume or have an unproved hidden register: " + string.Join("; ", actualProofFailures));
(Function Fn, Node Call, CallInfo Info, Node Effect) Make(Op op)
{
    var block = new Block { Id = 0 };
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node Value(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value, Block = block };
    var key = Value(1); var format = Value(2); var extra = Value(4);
    var effect = new Node { Op = Op.Call, Type = VT.I64, Block = block, Aux = new CallInfo { Target = 0 } };
    var info = new CallInfo { Target = method.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 7)] };
    var call = new Node { Op = op, Block = block, In = [key, format, effect, extra], Aux = info };
    block.Nodes.AddRange([key, format, effect, extra, call]);
    return (fn, call, info, effect);
}
foreach (Op op in new[] { Op.Call, Op.TailCall })
{
    var t = Make(op); var inputs = t.Call.In.ToArray();
    Check(DirectMethodInfoInputs.Trim(program, t.Fn) == 1, "Direct call and tailcall must reach exact hidden-input removal");
    Check(t.Call.In.SequenceEqual(new[] { inputs[0], inputs[1], inputs[3] }), "Actual managed inputs and unrelated captured input identity/order must remain");
    Check(t.Info.Target == method.Address && !t.Info.Indirect && t.Call.Op == op, "Original target and call kind must remain");
    Check(DirectMethodInfoInputs.Trim(program, t.Fn) == 0, "Direct hidden input pruning must reach fixedpoint");
    DeadCode.Run(t.Fn);
    Check(!t.Effect.Dead && t.Fn.Blocks[0].Nodes.Contains(t.Effect), "Discarded input's original producing call effect must remain");
}
void Refuses(Action<Node, CallInfo> change, string reason)
{
    var t = Make(Op.TailCall); change(t.Call, t.Info); var inputs = t.Call.In.ToArray(); var slots = t.Info.Slots.ToArray();
    Check(DirectMethodInfoInputs.Trim(program, t.Fn) == 0 && t.Call.In.SequenceEqual(inputs) && t.Info.Slots.SequenceEqual(slots), reason);
}
Refuses((n, i) => { n.In = [n.In[0], n.In[2], n.In[3]]; i.Slots.RemoveAt(1); }, "Missing actual managed argument must retain hidden input");
Refuses((_, i) => i.Target = 0, "Unknown address is not an original callee certificate");
Refuses((_, i) => i.Target = method.Address + 4, "Interior address is not the exact original entry");
Refuses((_, i) => i.Indirect = true, "Indirect call must use its independent existing proof path");
Refuses((_, i) => i.Intrinsic = "unproved", "Intrinsic is not a managed direct target");
Refuses((_, i) => i.Slots[3] = new(ArgSlotKind.IntReg, 2), "Ambiguous duplicated captured slot must remain");
Refuses((_, i) => i.Slots[3] = new(ArgSlotKind.Target, 0), "Direct call cannot carry an indirect target slot");
Refuses((n, _) => n.Op = Op.Add, "Non-call must not be transformed");
Refuses((n, _) => n.Dead = true, "Dead call is outside the rewrite");
Console.WriteLine("DIRECT_METHODINFO_PASS original-address original-ABI transitive-proof call tailcall only-hidden identity-order extra-slots producer-effects incomplete indirect interior duplicate intrinsic fixedpoint");

sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public CodeImage(uint[] words)
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[words.Length * 4];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i * 4), words[i]);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
