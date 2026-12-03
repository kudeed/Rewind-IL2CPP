using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
var scan = typeof(NativeMethodInfoReadProof).GetMethod("Scan", BindingFlags.Static | BindingFlags.NonPublic)!;
bool Scan(uint[] words, Func<ulong, bool>? callee = null, bool returnSafe = true)
    => (bool)scan.Invoke(null, [new CodeImage(words), 0x1000UL, 0x1000UL + (ulong)words.Length * 4, (byte)2, null, null, callee, returnSafe])!;
const uint ret = 0xd65f03c0, readX2 = 0xaa0203e0, killX2 = 0xd2800002;
Check(Scan([ret]), "ABI-excluded x2 can remain untouched on return");
Check(!Scan([ret], returnSafe: false), "Unknown return ABI must not discard incoming register");
Check(!Scan([readX2, ret]), "Real input use is not metadata-only");
Check(Scan([killX2, readX2, ret]), "A complete original physical overwrite ends input lifetime");
Check(!Scan([0x4e040c40, ret]), "GP to SIMD input consumption is not pure FP");
Check(!Scan([0xffffffff, ret]), "Unknown instruction remains unproved");
Check(!Scan([0x94000004, ret]), "Unknown direct callee remains unproved");
Check(Scan([0x94000004, ret], _ => true), "Independently proven nonconsuming callee permits continuation");
Check(!Scan([0x94000004, readX2, ret], _ => true), "Nonconsuming callee is not a fabricated physical clobber");
Check(!Scan([0x14000004]), "Unknown tail callee remains unproved");
Check(Scan([0x14000004], _ => true), "Exact nonconsuming tail callee is a terminal original path");

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Original native and metadata required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "original-hidden-input-fixture"), File.ReadAllBytes(args[1]), unity);
var discovered = HelperDiscovery.Discover(model, Directory.GetFiles("/var/tmp/cars-work/final-shared-sdk1/signatures", "*.sig"), Console.Error.WriteLine);
var program = new ProgramAnalysis(model, discovered.Helpers, discovered.Context);
var method = model.Methods.Single(m => m.Index == 25586);
Check(method.FullName == "GameManager::LocalizeUI", "Original metadata identity changed");
var abi = program.Abi.For(method, [], []);
var proof = new NativeMethodInfoReadProof(program).TryProve(method, abi);
Check(proof != null, "Actual LocalizeUI original transitive x2 proof failed");
var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
var target = C(1); var key = C(2); var formatArgs = C(3); var hidden = C(4);
var call = new Node { Op = Op.Call, Block = block, In = [target, key, formatArgs, hidden],
    Aux = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] } };
block.Nodes.Add(call);
var abis = new Dictionary<Node, MethodAbi> { [call] = abi };
Check(OriginalMethodCodeInputs.Trim(fn, abis) == 0, "Without native proof hidden input is retained");
var proofs = new Dictionary<Node, UnusedMethodInfoInput> { [call] = proof! };
Check(OriginalMethodCodeInputs.Trim(fn, abis, proofs) == 1, "Only exact proved hidden input should be removed");
Check(call.In.SequenceEqual(new[] { target, key, formatArgs }), "All real original inputs and target must keep exact identity/order");
Check(OriginalMethodCodeInputs.Trim(fn, abis, proofs) == 0, "Exact input trimming must reach a fixed point");
var wrongAbi = new MethodAbi { Params = abi.Params.ToList(), Return = abi.Return, ReturnSize = abi.ReturnSize };
abis[call] = wrongAbi;
bool failed = false;
try { OriginalMethodCodeInputs.Trim(fn, abis, proofs); } catch (InvalidDataException) { failed = true; }
Check(failed, "A certificate cannot be applied to a different ABI instance");
Console.WriteLine("HIDDEN_METHODINFO_PASS original-transitive-proof unknown-callee input-read SIMD unknown-op return-ABI tail-call no-call-clobber exact-slot identity fixedpoint mismatched-certificate");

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
