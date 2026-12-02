using System.Reflection;
using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

void Check(bool condition, string name) { if (!condition) throw new InvalidDataException(name); }
const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
var lifter = (A64Lifter)RuntimeHelpers.GetUninitializedObject(typeof(A64Lifter));
typeof(A64Lifter).GetField("_image", Hidden)!.SetValue(lifter, new EmptyImage());
Block entry = new() { Id = 0, Start = 0x1000 }, normal = new() { Id = 1, Start = 0x1100 },
    alternate = new() { Id = 2, Start = 0x1200 }, mainPad = new() { Id = 3, Start = 0x2000 },
    otherPad = new() { Id = 4, Start = 0x2100 }, common = new() { Id = 5, Start = 0x2200 };
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
Edge(entry, normal); Edge(entry, alternate); Edge(mainPad, common); Edge(otherPad, common);
var fn = new Function { Address = entry.Start };
fn.Blocks.AddRange([entry, normal, alternate, mainPad, otherPad, common]);
typeof(A64Lifter).GetField("_fn", Hidden)!.SetValue(lifter, fn);
A64Instruction Ins(A64Op op, ulong address, byte rd = 0, byte rn = 0, byte rm = 0, long imm = 0) =>
    new() { Op = op, Address = address, Rd = rd, Rn = rn, Rm = rm, Imm = imm, Is64 = true };
var raw = fn.Blocks.ToDictionary(b => b, b => new A64Block { Start = b.Start });
raw[entry].Instructions.Add(Ins(A64Op.MovZ, 0x1000, rd: 26, imm: 12));
raw[normal].Instructions.Add(Ins(A64Op.Bl, 0x1100));
raw[alternate].Instructions.Add(Ins(A64Op.MovZ, 0x1200, rd: 26, imm: 99));
raw[alternate].Instructions.Add(Ins(A64Op.Bl, 0x1204));
raw[mainPad].Instructions.Add(Ins(A64Op.Orr, 0x2000, rd: 21, rn: A64Instruction.Zr, rm: 0));
raw[otherPad].Instructions.Add(Ins(A64Op.Orr, 0x2100, rd: 19, rn: A64Instruction.Zr, rm: 26));
raw[otherPad].Instructions.Add(Ins(A64Op.MovZ, 0x2104, rd: 26, imm: 12));
var table = new ItaniumExceptionTable { CallSites = [new(0x1100, 0x1104, 0x2000, 1, 1), new(0x1204, 0x1208, 0x2100, 1, 1)] };
var at = fn.Blocks.ToDictionary(b => b.Start);
Dictionary<Block, long?[]> Solve() => (Dictionary<Block, long?[]>)typeof(A64Lifter).GetMethod("LandingConstants", Hidden)!.Invoke(lifter, [table, raw, at])!;
var values = Solve();
Check(values[otherPad][26] == 99, "Exception edge must preserve saved register at actual throw call");
Check(values[common][26] == 12 && values[common][19] == null, "Alternate setup must normalize only proven values");
raw[otherPad].Instructions.RemoveAt(1);
Check(Solve()[common][26] == null, "Unequal incoming strides must not become a constant");
raw[otherPad].Instructions.Add(Ins(A64Op.MovZ, 0x2104, rd: 26, imm: 12));
raw[normal].Instructions.Insert(0, Ins(A64Op.Unknown, 0x10fc));
Check(Solve()[common][26] == null, "Unknown native instructions must invalidate register facts");
raw[normal].Instructions.RemoveAt(0);
Edge(common, alternate);
Check(Solve()[common][26] == 12, "Exception continuation loop must converge with original setup");
var narrow = new long?[31];
var move = Ins(A64Op.MovN, 0x3000, rd: 26); move.Is64 = false;
typeof(A64Lifter).GetMethod("StepLandingConstants", BindingFlags.Static | BindingFlags.NonPublic)!.Invoke(null, [narrow, move]);
Check(narrow[26] == uint.MaxValue, "A W register write must zero extend into X");
table.CallSites.Add(new CallSite(0x1100, 0x1104, 0x2100, 1, 1));
Check(Solve().Count == 0, "Overlapping catching sites must reject the constant proof");
table.CallSites.RemoveAt(table.CallSites.Count - 1);
var preserved = new long?[31]; preserved[0] = 7; preserved[19] = 12; preserved[30] = 99;
typeof(A64Lifter).GetMethod("StepLandingConstants", BindingFlags.Static | BindingFlags.NonPublic)!
    .Invoke(null, [preserved, Ins(A64Op.Bl, 0x4000)]);
Check(preserved[0] == null && preserved[30] == null && preserved[19] == 12,
    "A normal call clobbers volatile registers while preserving saved-register evidence");
Console.WriteLine("LANDING_CONSTANTS_PASS throw-state alternate-setup conflict unknown loop");

sealed class EmptyImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public EmptyImage() { Arch = CpuArch.Arm64; PointerSize = 8; Memory = []; }
}
