using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

internal static class Program
{
    private static int positive, negative;
    private static void Main()
    {
        Accept("ordinary metadata guard", new GuardFixture());
        Accept("guard outside unrelated EH", new GuardFixture(withEh: true));
        Accept("TBZ low-bit metadata flag", new GuardFixture(bitTest: true));
        Accept("TBNZ low-bit metadata flag", new GuardFixture(bitTest: true, nonzero: true));
        Accept("multiple exact metadata initializers", new GuardFixture(additionalInitCalls: 2));
        Accept("metadata call and flag store in two cold blocks", new GuardFixture(coldChainBlocks: 2));
        Accept("three-block metadata cold chain inside EH", new GuardFixture(coldChainBlocks: 3, protectedRegion: true));
        Accept("metadata-only guard within one actual protected region",
            new GuardFixture(protectedRegion: true));
        Accept("protected region with several metadata slots",
            new GuardFixture(protectedRegion: true, additionalInitCalls: 2));
        Reject("same protected scope without a try gate",
            new GuardFixture(withEh: true, guardScope: 0, coldScope: 0, warmScope: 0));
        Reject("protected guard exports a non-phi helper result",
            new GuardFixture(protectedRegion: true, escapingResult: true));
        Reject("game effect in protected cold arm",
            new GuardFixture(protectedRegion: true, extraStore: true));
        Reject("protected guard crosses into handler",
            new GuardFixture(protectedRegion: true, protectedWarmScope: 1));
        PhiCases();
        Reject("guard inside protected scope", new GuardFixture(withEh: true, guardScope: 0));
        Reject("cold arm inside protected scope", new GuardFixture(withEh: true, coldScope: 0));
        Reject("warm continuation inside handler scope", new GuardFixture(withEh: true, warmScope: 1));
        Reject("extra cold-arm store", new GuardFixture(extraStore: true));
        Reject("extra cold-arm call", new GuardFixture(extraCall: true));
        Reject("unresolved metadata slot", new GuardFixture(resolveSlot: false));
        Reject("non-writable flag", new GuardFixture(writable: false));
        Reject("non-byte load", new GuardFixture(wrongLoad: true));
        Reject("wrong native store opcode", new GuardFixture(wrongStore: true));
        Reject("second cold predecessor", new GuardFixture(extraPred: true));
        Reject("payload bit is not an initialization flag", new GuardFixture(bitTest: true, bitMask: 2));
        Reject("mixed helper in multi-call cold path", new GuardFixture(additionalInitCalls: 1, wrongExtraHelper: true));
        Reject("unresolved metadata slot in multi-call cold path", new GuardFixture(additionalInitCalls: 1, invalidExtraSlot: true));
        Reject("unbounded metadata cold chain", new GuardFixture(coldChainBlocks: 9));
        Reject("metadata cold chain changes EH scope", new GuardFixture(coldChainBlocks: 2, chainWrongScope: true));
        Reject("metadata cold chain has a side entry", new GuardFixture(coldChainBlocks: 3, chainExtraPred: true));
        Reject("metadata cold chain cycles", new GuardFixture(coldChainBlocks: 2, chainLoop: true));
        Reject("metadata cold chain branches", new GuardFixture(coldChainBlocks: 2, chainBranch: true));
        Reject("metadata cold value escapes into warm effect", new GuardFixture(coldChainBlocks: 2, chainEscape: true));
        Reject("helper after final flag store", new GuardFixture(coldChainBlocks: 2, extraCall: true));
        Console.WriteLine($"LATE_METADATA_GUARD_EH_SMOKE_PASS positive={positive} negative={negative}");
    }

    private static void Accept(string label, GuardFixture f)
    {
        var result = new Normalizer(f.Analysis).Run(f.Function);
        if (!result.ReceiverNotes.Any(x => x.Contains("proven late metadata initialization guards", StringComparison.Ordinal)))
            throw new InvalidOperationException(label + ": guard was not proved");
        if (f.Guard.Terminator is { Op: Op.Branch })
            throw new InvalidOperationException(label + ": proven branch was not folded");
        positive++;
    }

    private static void Reject(string label, GuardFixture f)
    {
        var result = new Normalizer(f.Analysis).Run(f.Function);
        if (result.ReceiverNotes.Any(x => x.Contains("proven late metadata initialization guards", StringComparison.Ordinal)))
            throw new InvalidOperationException(label + ": unsafe guard accepted");
        if (f.Guard.Terminator is not { Op: Op.Branch })
            throw new InvalidOperationException(label + ": rejected branch was rewritten");
        negative++;
    }

    private static void PhiCases()
    {
        Node Const(ulong x,VT type=VT.I64)=>new(){Op=Op.Const,Type=type,Imm=(long)x};
        Node Phi(params Node[] inputs)
        {
            Block block=new();
            for(int i=0;i<inputs.Length;i++)block.Preds.Add(new Block());
            Node p=new(){Op=Op.Phi,Type=VT.I64,In=inputs,Block=block};
            block.Phis.Add(p);return p;
        }
        void Expect(string label,Node node,bool expected,ulong wanted=0)
        {
            object?[] args=[node,0UL,0];
            bool ok=(bool)typeof(Normalizer).GetMethod("FlagConstant",BindingFlags.NonPublic|BindingFlags.Static)!.Invoke(null,args)!;
            ulong value=(ulong)args[1]!;
            if(ok!=expected||ok&&value!=wanted)throw new InvalidOperationException(label);
            if(expected)positive++;else negative++;
        }
        Expect("equal incoming metadata pages",Phi(Const(0x2000),Const(0x2000)),true,0x2000);
        Node loop=Phi(Const(0x2000),Const(0x2000));loop.In[1]=loop;
        Expect("self phi with one exact incoming constant",loop,true,0x2000);
        Expect("add exact offset to equal phi",new Node{Op=Op.Add,Type=VT.I64,
            In=[Phi(Const(0x2000),Const(0x2000)),Const(0x38)]},true,0x2038);
        Expect("different incoming metadata pages",Phi(Const(0x2000),Const(0x3000)),false);
        Expect("unknown incoming page",Phi(Const(0x2000),new Node{Op=Op.Param,Type=VT.I64}),false);
        Expect("mixed-width phi",Phi(Const(0x2000),Const(0x2000,VT.I32)),false);
        Node noAnchor=Phi(Const(0));noAnchor.In[0]=noAnchor;
        Expect("self phi without anchor",noAnchor,false);
        Node cycleA=Phi(Const(1)),cycleB=Phi(cycleA);cycleA.In[0]=cycleB;
        Expect("unanchored mutual phi cycle",cycleA,false);
        Node left=Phi(Const(0x4f8c000),Const(0)),right=Phi(left);
        left.In[1]=right;
        Expect("mutual phi copies with one exact anchor",left,true,0x4f8c000);
        Expect("other entry of anchored mutual cycle",right,true,0x4f8c000);
        Node loopA=Phi(Const(0x2000),Const(0)),loopB=Phi(loopA,Const(0x2000));
        loopA.In[1]=loopB;
        Expect("multiple identical cycle anchors",loopA,true,0x2000);
        Node separate=Phi(Const(0x2000),cycleA);
        Expect("anchored root with separate unanchored cycle",separate,false);
        Node conflict=Phi(Const(0x2000),Const(0)),different=Phi(conflict,Const(0x3000));
        conflict.In[1]=different;
        Expect("conflicting cycle anchors",conflict,false);
        Node arithmetic=Phi(Const(0x2000),Const(0));
        arithmetic.In[1]=new Node{Op=Op.Add,Type=VT.I64,In=[arithmetic,Const(1)]};
        Expect("arithmetic recurrence is not a copy cycle",arithmetic,false);
        Node diamond=Phi(left,loopA);
        Expect("different anchored subgraphs",diamond,false);
        Node malformed=Phi(Const(1));malformed.Block!.Preds.Clear();
        Expect("wrong phi predecessor count",malformed,false);
        Node expensive=Const(1);
        for(int i=0;i<150;i++)expensive=Phi(expensive,Const(1));
        Expect("bounded evaluation budget",expensive,false);
    }

    private sealed class GuardFixture
    {
        private const ulong Flag = 0x2000, Slot = 0x3000, Helper = 0x9000;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        internal readonly Block Guard = new() { Id = 0, Start = 0x1000, End = 0x1010 };
        internal readonly Block Cold = new() { Id = 1, Start = 0x1010, End = 0x1020 };
        internal readonly Block Warm = new() { Id = 2, Start = 0x1020, End = 0x1030 };
        private readonly List<Block> _coldChain = [];

        internal GuardFixture(bool withEh = false, int guardScope = -1, int coldScope = -1,
            int warmScope = -1, bool extraStore = false, bool extraCall = false,
            bool resolveSlot = true, bool writable = true, bool wrongLoad = false,
            bool wrongStore = false, bool extraPred = false, bool bitTest = false,
            bool nonzero = false, int bitMask = 1, int additionalInitCalls = 0,
            bool wrongExtraHelper = false, bool invalidExtraSlot = false,
            bool protectedRegion = false, bool escapingResult = false, int protectedWarmScope = 0,
            int coldChainBlocks = 1, bool chainWrongScope = false, bool chainExtraPred = false,
            bool chainLoop = false, bool chainBranch = false, bool chainEscape = false)
        {
            var source = new Fixture(false, Use.FirstOnly);
            Analysis = source.Analysis;
            NativeImage image = source.Model.Image;
            byte[] memory = new byte[0x3000];
            typeof(NativeImage).GetField("Memory", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(image, memory);
            typeof(NativeImage).GetField("MemoryBase", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(image, 0x1000UL);
            image.Sections.Add(new ImageSection(".text", 0x1000, 0x100, SectionFlags.Read | SectionFlags.Execute));
            image.Sections.Add(new ImageSection(".data", 0x2000, 0x100,
                SectionFlags.Read | (writable ? SectionFlags.Write : SectionFlags.None)));
            image.Sections.Add(new ImageSection(".metadata", 0x3000, 0x100, SectionFlags.Read));
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(0), wrongLoad ? 0xb9400000u : 0x39400000u);
            BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(8 + 4 * additionalInitCalls),
                wrongStore ? 0xb9000000u : 0x39000000u);
            if (resolveSlot)
                for (int i = 0; i <= additionalInitCalls; i++)
                    if (!(invalidExtraSlot && i == additionalInitCalls && i != 0))
                        Analysis.Defaults.Slots[Slot + (ulong)(8 * i)] = source.Host;
            Analysis.Helpers.Add(Helper, new HelperInfo(HelperKind.MetadataInit, 1, false, false, "fixture metadata init"));

            if (coldChainBlocks is < 1 or > 16) throw new ArgumentOutOfRangeException(nameof(coldChainBlocks));
            _coldChain.Add(Cold);
            for (int i = 1; i < coldChainBlocks; i++)
                _coldChain.Add(new Block { Id = i + 1, Start = (ulong)(0x1040 + 0x10 * i),
                    End = (ulong)(0x1050 + 0x10 * i), Scope = coldScope });
            Block storeBlock = _coldChain[^1];
            Guard.Scope = guardScope;
            foreach (Block block in _coldChain) block.Scope = coldScope;
            Warm.Scope = warmScope;
            Warm.Id = coldChainBlocks + 1;
            Function.Blocks = [Guard, .. _coldChain, Warm];
            if (withEh) Function.TryRegions.Add(new TryRegionInfo { Index = 0, Funclet = 0x1080 });

            Node Add(Block b, Op op, VT type, params Node[] inputs)
            {
                var n = new Node { Op = op, Type = type, In = inputs, Block = b,
                    Addr = b == Guard ? 0x1000UL : b == Cold ? 0x1004UL : 0x1020UL };
                b.Nodes.Add(n);
                return n;
            }
            Node Const(Block b, long value, VT type = VT.I64) => Add(b, Op.Const, type);
            Node C(Block b, long value, VT type = VT.I64)
            {
                Node n = Const(b, value, type); n.Imm = value; return n;
            }
            Node Address(Block b) => Add(b, Op.Add, VT.I64,
                C(b, (long)(Flag & ~0xffUL)), C(b, (long)(Flag & 0xff)));

            Node flag = Add(Guard, Op.Load, wrongLoad ? VT.I32 : VT.I8, Address(Guard));
            Node tested = flag;
            if (bitTest)
            {
                Node extended = Add(Guard, Op.ZExt, VT.I32, flag);
                tested = Add(Guard, Op.And, VT.I32, extended, C(Guard, bitMask, VT.I32));
            }
            Node condition = Add(Guard, nonzero ? Op.CmpNe : Op.CmpEq, VT.I1,
                tested, C(Guard, 0, tested.Type));
            Add(Guard, Op.Branch, VT.None, condition);

            Node slot = C(Cold, (long)Slot);
            Node call = Add(Cold, Op.Call, VT.None, slot);
            call.Addr = 0x1004;
            call.Aux = new CallInfo { Target = Helper, Slots = [new(ArgSlotKind.IntReg, 0)] };
            for (int i = 1; i <= additionalInitCalls; i++)
            {
                Node extraSlot = C(Cold, (long)(Slot + (ulong)(8 * i)));
                Node extra = Add(Cold, Op.Call, VT.None, extraSlot);
                extra.Addr = (ulong)(0x1004 + 4 * i);
                extra.Aux = new CallInfo { Target = wrongExtraHelper && i == additionalInitCalls
                    ? Helper + 1 : Helper, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }
            Node one = Add(storeBlock, Op.Trunc, VT.I8, C(storeBlock, 1, VT.I32));
            Node store = Add(storeBlock, Op.Store, VT.None, Address(storeBlock), one);
            store.Addr = (ulong)(0x1008 + 4 * additionalInitCalls);
            if (extraStore) Add(storeBlock, Op.Store, VT.None, Address(storeBlock), C(storeBlock, 0, VT.I8));
            if (extraCall)
            {
                Node secondSlot = C(storeBlock, (long)Slot);
                Node second = Add(storeBlock, Op.Call, VT.None, secondSlot);
                second.Aux = new CallInfo { Target = Helper, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }
            if (chainEscape)
            {
                Node escaped = C(Cold, 42);
                Add(Warm, Op.Call, VT.None, escaped).Aux = new CallInfo { Target = 0x9901 };
            }
            if (chainBranch)
                Add(storeBlock, Op.Branch, VT.None, C(storeBlock, 1, VT.I1));
            else
                Add(storeBlock, Op.Jump, VT.None);
            for (int i = 0; i < _coldChain.Count - 1; i++)
                Add(_coldChain[i], Op.Jump, VT.None);
            if (escapingResult)
            {
                Node result = new() { Op = Op.Proj, Type = VT.I64, Block = Cold,
                    In = [call], Imm = CallResult.IntReturn };
                Cold.Nodes.Insert(Cold.Nodes.IndexOf(call)+1,result);
                Add(Warm, Op.Call, VT.None, result).Aux = new CallInfo { Target = 0x9900 };
            }
            Add(Warm, Op.Return, VT.None);
            Guard.Succs.AddRange(nonzero ? [Warm, Cold] : [Cold, Warm]);
            Cold.Preds.Add(Guard);
            for (int i = 0; i < _coldChain.Count - 1; i++)
            {
                _coldChain[i].Succs.Add(_coldChain[i + 1]);
                _coldChain[i + 1].Preds.Add(_coldChain[i]);
            }
            Block lastCold = _coldChain[^1];
            if (chainLoop && _coldChain.Count > 1)
                lastCold.Succs.Add(_coldChain[^2]);
            else
                lastCold.Succs.Add(Warm);
            Warm.Preds.Add(Guard);
            if (!chainLoop || _coldChain.Count == 1) Warm.Preds.Add(lastCold);
            if (chainWrongScope) storeBlock.Scope = coldScope + 1;
            if (chainBranch) lastCold.Succs.Add(Warm);
            if (protectedRegion)
            {
                Guard.Scope=0;foreach(Block block in _coldChain)block.Scope=0;Warm.Scope=protectedWarmScope;
                Function.TryRegions.Add(new TryRegionInfo{Index=0,Outer=-1,Funclet=0x1080});
                Block gate=new(){Start=0x0ff0,End=0x1000,Scope=-1};
                Block handler=new(){Start=0x1080,End=0x1090,Scope=1};
                Block exit=new(){Start=0x1090,End=0x10a0,Scope=-1};
                Node entry=new(){Op=Op.Idiom,Type=VT.I1,Imm=(long)IdiomKind.TryEntry,Aux=0,Block=gate};
                gate.Nodes.Add(entry);Add(gate,Op.Branch,VT.None,entry);
                gate.Succs.AddRange([handler,Guard]);handler.Preds.Add(gate);Guard.Preds.Add(gate);
                // Keep a real effect in both the protected continuation and
                // handler, so cleanup cannot erase the entire try statement.
                Warm.Nodes.RemoveAt(Warm.Nodes.Count-1);
                Add(Warm,Op.Call,VT.None).Aux=new CallInfo{Target=0x9904};
                Add(Warm,Op.Jump,VT.None);Warm.Succs.Add(exit);exit.Preds.Add(Warm);
                Add(handler,Op.Call,VT.None).Aux=new CallInfo{Target=0x9908};
                Add(handler,Op.Jump,VT.None);handler.Succs.Add(exit);exit.Preds.Add(handler);
                Add(exit,Op.Return,VT.None);
                Function.Blocks.Insert(0,gate);Function.Blocks.AddRange([handler,exit]);
                for(int i=0;i<Function.Blocks.Count;i++)Function.Blocks[i].Id=i;
                if(chainWrongScope)storeBlock.Scope=1;
            }
            if (extraPred || chainExtraPred)
            {
                Block other = new() { Id = Function.Blocks.Count, Start = 0x10b0, End = 0x10c0 };
                Function.Blocks.Add(other);
                Block target = chainExtraPred && _coldChain.Count > 1 ? _coldChain[1] : Cold;
                other.Succs.Add(target);
                target.Preds.Add(other);
            }
        }
    }
}

internal static class HirRunner { internal const long FirstValue = 1; internal const long SecondValue = 2; }
