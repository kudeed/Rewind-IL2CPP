using System.Reflection;
using RuntimeHelpers = System.Runtime.CompilerServices.RuntimeHelpers;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using CallSite = Rewind.Binary.CallSite;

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

// A landing prefix's complete address/load chain, not an intermediate word.
Rewind.Analysis.Arm64.A64Instruction Page52(ulong target=0x9000)=>new(){Op=Rewind.Analysis.Arm64.A64Op.Adrp,Rd=24,Target=target,Is64=true};
Rewind.Analysis.Arm64.A64Instruction Load52()=>new(){Op=Rewind.Analysis.Arm64.A64Op.Ldr,Rd=24,Rn=24,Imm=40,Size=8,Is64=true,Mode=Rewind.Analysis.Arm64.A64Mode.Offset};
Rewind.Analysis.Arm64.A64Instruction Copy52(byte to,byte from)=>new(){Op=Rewind.Analysis.Arm64.A64Op.Orr,Rd=to,Rn=31,Rm=from,Is64=true};
var padMain52=new[]{Page52(),Load52()};
var padOther52=new[]{Page52(),Copy52(19,1),Copy52(26,0),Load52()};
var equivalent = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Arm64.A64LandingPadSetup", true)!
    .GetMethod("EquivalentRegister", BindingFlags.Static | BindingFlags.NonPublic)!;
bool Equal52(A64Instruction[] a, A64Instruction[] b, int reg = 24) => (bool)equivalent.Invoke(null, [a, b, reg])!;
Check(Equal52(padMain52,padOther52),"equivalent complete GOT load prefixes rejected");
var extra52=padOther52.Append(new Rewind.Analysis.Arm64.A64Instruction{Op=Rewind.Analysis.Arm64.A64Op.Ldr,Rd=28,Rn=32,Imm=8,Size=8,Is64=true,Mode=Rewind.Analysis.Arm64.A64Mode.Offset}).ToArray();
Check(Equal52(padMain52,extra52),"independent frame reload changed GOT value");
Check(Equal52([Copy52(24,0)],[Copy52(24,0)])&&Equal52([Copy52(24,1)],[Copy52(24,1)]),"exception/selector copies rejected");
var mutations52=new Action<Rewind.Analysis.Arm64.A64Instruction[]>[]{
 a=>a[0].Target+=0x1000,a=>a[1].Imm++,a=>a[1].Size=4,a=>a[1].Signed=true,a=>a[1].Is64=false,
 a=>a[1].Vector=true,a=>a[1].SetFlags=true,a=>a[1].Mode=Rewind.Analysis.Arm64.A64Mode.PreIndex,
 a=>a[1].Op=Rewind.Analysis.Arm64.A64Op.Str,a=>a[1].Op=Rewind.Analysis.Arm64.A64Op.Bl,
 a=>a[1].Op=Rewind.Analysis.Arm64.A64Op.Unknown,a=>a[1].Rn=2,a=>a[1].Rd=32
};
foreach(var mutate52 in mutations52){var bad=padMain52.ToArray();mutate52(bad);Check(!Equal52(padMain52,bad),"unsafe landing prefix accepted");}
Check(!Equal52([Copy52(24,2)],[Copy52(24,2)])&&!Equal52(padMain52,[Page52()])&&!Equal52(padMain52,[]),"unknown/missing setup accepted");
Console.WriteLine("LANDING_PAD_SETUP_SMOKE_PASS positive=4 negative=16");

sealed class EmptyImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public EmptyImage() { Arch = CpuArch.Arm64; PointerSize = 8; Memory = []; }
}
