using System.Collections;
using System.Text.Json;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class DirectClassConstructorGuardCases
{
    // The saved 060010F9 caller has ADRP X19; LDR W8,[X0,#224];
    // LDR X19,[X19,#2808]; CBNZ W8; BL ClassInit, followed by LDR X0,[X19].
    // The interleaved read prepares a GOT-derived slot address, not its value.
    // Cover that load both before and after the lifter's readonly folding, and
    // the separate canonical slot-value form. All use the real normalizer/Build
    // path and encoded MethodDef/MethodRef slot bytes.
    // They do not execute an original method or claim an A64Lifter receipt.
    internal static void RunInterleavedMetadata()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(
            Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        JsonElement frozen = json.RootElement;
        int before = _checks, positive = 0, negative = 0, freshness = 0;
        void Accept(bool methodRef, bool pageAfterFlag, bool zeroBranch, bool got = false, bool lifterFolded = false)
        {
            var graph = new GuardGraph(frozen, "plain", zeroBranch);
            graph.NativeInterleavedMetadata(methodRef, pageAfterFlag, zeroBranch, got, lifterFolded);
            string label = $"methodRef={methodRef}, pageAfterFlag={pageAfterFlag}, cbz={zeroBranch}, got={got}, folded={lifterFolded}";
            MetadataUsage? usage = graph.Fixture.Model.ResolveUsageSlot(GuardGraph.InterleavedSlot);
            Check(usage != null && usage.Kind == (methodRef ? UsageKind.MethodRef : UsageKind.MethodDef) &&
                    ReferenceEquals(usage.Method, graph.Fixture.After), label + ": metadata resolves from actual slot bytes");
            Node[] effects = NativeEffects(graph.Fixture.Function);
            ulong pc = graph.Call.Addr; int scope = graph.Call.Block!.Scope;
            string native = graph.NativeCallerBytes();
            HMethod body = NormalizeAndBuild(graph.Fixture);
            AssertExplicit(graph.Fixture, body, label);
            Check(graph.RawClassRead.Dead &&
                    (lifterFolded ? graph.InterleavedRead is { Op: Op.Const } &&
                        graph.InterleavedRead.UImm == GuardGraph.InterleavedSlot : graph.InterleavedRead.Dead) &&
                    (!got || graph.DescriptorRead is { Dead: true }) &&
                    graph.AfterCall.In[0] is { Op: Op.SlotValue, Type: VT.I64 } descriptor &&
                    descriptor.UImm == GuardGraph.InterleavedSlot,
                label + ": production canonicalization retains the exact descriptor at its original consumer");
            Check(NativeEffects(graph.Fixture.Function).SequenceEqual(effects) &&
                    graph.Call.Addr == pc && graph.Call.Block!.Scope == scope && native == graph.NativeCallerBytes(),
                label + ": original effects, call PC, scope and native bytes are preserved");
            Check(Program.Expressions(body).OfType<HCall>().Select(c => c.Method).SequenceEqual(
                    new[] { graph.Fixture.Before, graph.Fixture.Run, graph.Fixture.After }) &&
                    !body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().Any(),
                label + ": before/initializer/after remain in order with no unresolved flag branch");
            positive++;
        }
        foreach (bool methodRef in new[] { false, true })
        foreach (bool pageAfterFlag in new[] { false, true })
        foreach (bool zeroBranch in new[] { false, true }) Accept(methodRef, pageAfterFlag, zeroBranch);
        foreach (bool pageAfterFlag in new[] { false, true })
        foreach (bool lifterFolded in new[] { false, true })
            Accept(methodRef: true, pageAfterFlag, zeroBranch: false, got: true, lifterFolded);

        void Reject(string label, Action<GuardGraph> mutate, bool methodRef = false,
            bool pageAfterFlag = false, string mode = "plain", bool got = false, bool lifterFolded = false)
        {
            var graph = new GuardGraph(frozen, mode, false);
            graph.NativeInterleavedMetadata(methodRef, pageAfterFlag, false, got, lifterFolded);
            mutate(graph);
            ulong pc = graph.Call.Addr; int scope = graph.Call.Block!.Scope;
            Node[] effects = NativeEffects(graph.Fixture.Function);
            string native = graph.NativeCallerBytes();
            HMethod body = NormalizeAndBuild(graph.Fixture);
            Check(!graph.Flag.Dead && graph.Flag.Op == Op.Load && graph.Branch.Op == Op.Branch &&
                    body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().Any() &&
                    Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "undefined"),
                label + ": actual Build keeps the unproved state and control dependency");
            bool managed = Effects(graph.Fixture, body).Length == 1;
            bool nativeCall = body.RetainedEffectfulNativeCalls.Concat(body.UnidentifiedNativeCalls)
                .Any(o => o.InstructionAddress == pc && o.TargetAddress == Program.Tail);
            Check((managed || nativeCall) && !graph.Call.Dead && graph.Call.Op == Op.Call &&
                    graph.Call.Addr == pc && graph.Call.Block!.Scope == scope &&
                    NativeEffects(graph.Fixture.Function).SequenceEqual(effects) && native == graph.NativeCallerBytes(),
                label + ": the original initializer and every intervening effect remain explicit");
            negative++;
        }

        Reject("ordinary slot", g => g.WriteInterleavedToken(0));
        Reject("wrong original native slot offset", g =>
            g.Image.Word(g.InterleavedRead.Addr, g.Image.U32(g.InterleavedRead.Addr) + (1U << 10)));
        Reject("wrong original native address register", g => g.Image.Word(g.InterleavedRead.Addr,
            (g.Image.U32(g.InterleavedRead.Addr) & ~(31U << 5)) | (20U << 5)));
        Reject("metadata load overwrites the tested register", g => g.Image.Word(g.InterleavedRead.Addr,
            (g.Image.U32(g.InterleavedRead.Addr) & ~31U) | 8U));
        Reject("metadata load overwrites the class argument", g => g.Image.Word(g.InterleavedRead.Addr,
            g.Image.U32(g.InterleavedRead.Addr) & ~31U));
        Reject("address preparation overwrites the tested register", g =>
            g.Image.Word(g.InterleavedPage.Addr, GuardGraph.Page(g.InterleavedPage.Addr, GuardGraph.InterleavedSlot, 8)),
            pageAfterFlag: true);
        Reject("unconsumed address preparation", g =>
            g.Image.Word(g.InterleavedPage.Addr, GuardGraph.Page(g.InterleavedPage.Addr, GuardGraph.InterleavedSlot, 20)),
            pageAfterFlag: true);
        Reject("wrong page behind a correct MIR slot", g => g.Image.Word(g.InterleavedPage.Addr,
            GuardGraph.Page(g.InterleavedPage.Addr, GuardGraph.InterleavedSlot + 0x1000, 19)));
        Reject("slot annotation has no original canonicalized read", g =>
        { g.InterleavedRead.Op = Op.SlotValue; g.InterleavedRead.In = []; g.InterleavedRead.Imm = (long)GuardGraph.InterleavedSlot; });
        Reject("annotated original read", g => g.InterleavedRead.Aux = "unproved");
        Reject("wrong original read width", g => g.InterleavedRead.Type = VT.I32);
        Reject("duplicate native-PC origins", g => g.DuplicateInterleavedRead());
        Reject("intervening actual store", g => g.InterleavedEffect(call: false));
        Reject("intervening actual call", g => g.InterleavedEffect(call: true));
        Reject("mutable instruction", g => g.Image.Sections.Add(new ImageSection(
            "mutable-interleaved-read", g.InterleavedRead.Addr + 1, 1, SectionFlags.Read | SectionFlags.Write)));
        Reject("cached metadata disagrees with raw token", g =>
        {
            _ = g.Fixture.Model.ResolveUsageSlot(GuardGraph.InterleavedSlot);
            g.WriteInterleavedToken(GuardGraph.Token(UsageKind.MethodDef, g.Fixture.Before.Index));
        });
        Reject("open MethodRef", g => g.InterleavedInstance!.MethodArguments[0] =
            g.Fixture.Model.Sigs.GenericParam(g.Fixture.After.GenericParameters[0]), methodRef: true);
        Reject("MethodRef identity replaced in the model", g =>
        {
            _ = g.Fixture.Model.ResolveUsageSlot(GuardGraph.InterleavedSlot);
            g.Fixture.Model.MethodInsts = [new MethodInst { SpecIndex = 0, Method = g.Fixture.After,
                MethodArguments = g.InterleavedInstance!.MethodArguments.ToArray() }];
        }, methodRef: true);
        Reject("different class input remains rejected", g => g.UseDifferentClass());
        Reject("different join value remains rejected", g => g.AddDifferentJoinValue());
        Reject("live physical return remains rejected", _ => { }, mode: "live-x0");
        Reject("NoReturn initializer remains rejected", g => ((CallInfo)g.Call.Aux!).NoReturn = true);
        foreach (bool lifterFolded in new[] { false, true })
        {
            Reject("GOT has no RELRO proof", g => g.Image.ReadOnlyAfterLoadRanges.Clear(),
                methodRef: true, got: true, lifterFolded: lifterFolded);
            Reject("GOT pointer no longer names a metadata slot", g => g.WriteGotPointer(0),
                methodRef: true, got: true, lifterFolded: lifterFolded);
            Reject("native GOT operand disagrees with its source address", g =>
                g.Image.Word(g.InterleavedRead.Addr, g.Image.U32(g.InterleavedRead.Addr) + (1U << 10)),
                methodRef: true, got: true, lifterFolded: lifterFolded);
            Reject("GOT final token changed behind the metadata cache", g =>
            {
                _ = g.Fixture.Model.ResolveUsageSlot(GuardGraph.InterleavedSlot);
                g.WriteInterleavedToken(GuardGraph.Token(UsageKind.MethodDef, g.Fixture.Before.Index));
            }, methodRef: true, got: true, lifterFolded: lifterFolded);
        }

        foreach (bool methodRef in new[] { false, true })
        {
            var graph = new GuardGraph(frozen, "plain", false);
            graph.NativeInterleavedMetadata(methodRef, false, false);
            var normalizer = new Normalizer(graph.Fixture.Analysis);
            NormalizeResult normalized = normalizer.Run(graph.Fixture.Function);
            HMethod body = new HirBuilder(graph.Fixture.Analysis, new LiftedMethod
            {
                Method = graph.Fixture.Caller, Abi = graph.Fixture.Analysis.Abi.For(graph.Fixture.Caller, [], []),
                Function = graph.Fixture.Function, Normalization = normalized,
            }).Build();
            AssertExplicit(graph.Fixture, body, "freshness production baseline");
            var map = (IDictionary)typeof(Normalizer).GetField("_runtimeClassSlotReads", Program.Private)!
                .GetValue(normalizer)!;
            object certificate = map[graph.InterleavedRead.Addr] ?? throw new InvalidOperationException("missing metadata certificate");
            var current = certificate.GetType().GetProperty("Current")?.GetValue(certificate) as Func<bool>
                ?? throw new InvalidOperationException("missing production Current callback");
            void Stale(string label, Action mutate, Action restore)
            {
                Check(current(), label + ": starts with the actual production certificate");
                mutate();
                try { Check(!current(), label + ": retained certificate rejects changed evidence"); }
                finally { restore(); }
                Check(current(), label + ": exact restoration restores the certificate");
                freshness++;
            }
            uint token = graph.Image.U32(GuardGraph.InterleavedSlot);
            Stale("raw token after ResolveUsageSlot cached it", () => graph.WriteInterleavedToken(token ^ 2U),
                () => graph.WriteInterleavedToken(token));
            TypeSig returned = graph.Fixture.After.ReturnType;
            Stale("method signature epoch", () => graph.Fixture.After.ReturnType = graph.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4),
                () => graph.Fixture.After.ReturnType = returned);
            MethodDef original = graph.Fixture.Model.Methods[graph.Fixture.After.Index];
            Stale("method table identity", () => graph.Fixture.Model.Methods[graph.Fixture.After.Index] = graph.Fixture.Before,
                () => graph.Fixture.Model.Methods[graph.Fixture.After.Index] = original);
            if (graph.InterleavedInstance is { } instance)
            {
                TypeSig argument = instance.MethodArguments[0];
                Stale("closed instantiation epoch", () => instance.MethodArguments[0] =
                        graph.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I8),
                    () => instance.MethodArguments[0] = argument);
            }
        }
        Console.WriteLine($"CLASS_CONSTRUCTOR_INTERLEAVED_METADATA_PASS positive={positive} refused={negative} " +
            $"current={freshness} checks={_checks - before} runtime=0 original_method_credit=0");
    }

    private static Node[] NativeEffects(Function function) => function.Blocks.SelectMany(b => b.Nodes)
        .Where(n => !n.Dead && n.Op is Op.Call or Op.Store or Op.Return or Op.TailCall or Op.Unreachable).ToArray();

    private sealed partial class GuardGraph
    {
        internal const ulong InterleavedSlot = 0x1F79AF8, InterleavedGot = 0x1F78AF8;
        internal Node InterleavedRead { get; private set; } = null!;
        internal Node InterleavedPage { get; private set; } = null!;
        internal Node InterleavedAddress { get; private set; } = null!;
        internal Node? DescriptorRead { get; private set; }
        internal MethodInst? InterleavedInstance { get; private set; }
        internal Node AfterCall => Join.Nodes.Single(n => n.Aux is CallInfo info && info.Target == Fixture.After.Address);

        internal static uint Token(UsageKind kind, int index) => ((uint)kind << 29) | ((uint)index << 1) | 1U;
        internal static uint Page(ulong pc, ulong target, int register) => Adrp(pc, target, register);
        internal void WriteInterleavedToken(uint token)
        { Image.Word(InterleavedSlot, token); Image.Word(InterleavedSlot + 4, 0); }
        internal void WriteGotPointer(ulong value)
        { Image.Word(InterleavedGot, (uint)value); Image.Word(InterleavedGot + 4, (uint)(value >> 32)); }

        internal void NativeInterleavedMetadata(bool methodRef, bool pageAfterFlag, bool zeroBranch,
            bool got = false, bool lifterFolded = false)
        {
            Function function = Fixture.Function;
            if (methodRef)
            {
                Fixture.After.GenericParameters = [new GenericParam { Position = 0, Name = "T", OwnerMethod = Fixture.After }];
                InterleavedInstance = new MethodInst { SpecIndex = 0, Method = Fixture.After,
                    MethodArguments = [Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4)] };
                Fixture.Model.MethodInsts = [InterleavedInstance];
            }
            UsageKind kind = methodRef ? UsageKind.MethodRef : UsageKind.MethodDef;
            int index = methodRef ? 0 : Fixture.After.Index;
            uint token = Token(kind, index);
            Check(Il2CppModel.DecodeUsageToken(token, Fixture.Model.Version) == (kind, index),
                "encoded descriptor agrees with the real metadata decoder");
            Image.Sections.Add(new ImageSection("metadata-slot", InterleavedSlot & ~0xFFFUL, 0x1000,
                SectionFlags.Read | SectionFlags.Write));
            WriteInterleavedToken(token);
            if (got)
            {
                ulong page = InterleavedGot & ~0xFFFUL;
                Image.Sections.Add(new ImageSection("interleaved-got", page, 0x1000, SectionFlags.Read | SectionFlags.Write));
                Image.ReadOnlyAfterLoadRanges.Add((page, page + 0x1000));
                // NativeImage contains relocated memory, as in the production
                // loader; the fixture does not pretend raw ELF zero is a slot.
                WriteGotPointer(InterleavedSlot);
            }

            Node classAddress = function.NewNode(Op.Const, VT.I64, Head);
            classAddress.Imm = 0x5000; classAddress.Addr = Start + 4;
            Head.Nodes.Insert(Head.Nodes.IndexOf(_klass), classAddress);
            _klass.Op = Op.Load; _klass.Imm = 0; _klass.In = [classAddress];
            ulong oldFlag = Flag.Addr, flagAt = Start + (pageAfterFlag ? 12UL : 16UL);
            foreach (Node node in Head.Nodes.Where(n => n.Addr == oldFlag)) node.Addr = flagAt;
            Zero.Addr = Condition.Addr = Branch.Addr = Start + 24;
            Head.End = Branch.Addr + 4;
            ulong joinBytes = got ? 12UL : 8UL;
            Cold.Start = zeroBranch ? Head.End + joinBytes : Head.End; Cold.End = Cold.Start + 8;
            Join.Start = zeroBranch ? Head.End : Cold.End; Join.End = Join.Start + joinBytes;
            foreach (Node node in Cold.Nodes) node.Addr = Cold.Start;
            Cold.Nodes[^1].Addr = Cold.End - 4;
            foreach (Node node in Join.Phis.Concat(Join.Nodes)) node.Addr = Join.Start + (got ? 4UL : 0);
            Join.Nodes[^1].Addr = Join.End - 4;
            function.End = Math.Max(Cold.End, Join.End);

            InterleavedPage = function.NewNode(Op.Const, VT.I64, Head);
            ulong nativeRead = got ? InterleavedGot : InterleavedSlot;
            InterleavedPage.Imm = unchecked((long)(nativeRead & ~0xFFFUL));
            InterleavedPage.Addr = Start + (pageAfterFlag ? 16UL : 12UL);
            Node offset = function.NewNode(Op.Const, VT.I64, Head);
            offset.Imm = (long)(nativeRead & 0xFFF); offset.Addr = Start + 20;
            InterleavedAddress = function.NewNode(Op.Add, VT.I64, Head, InterleavedPage, offset);
            InterleavedAddress.Addr = Start + 20;
            InterleavedRead = function.NewNode(Op.Load, VT.I64, Head, InterleavedAddress);
            InterleavedRead.Addr = Start + 20;
            if (got && lifterFolded)
            {
                // Exactly A64Lifter.LoadAt's result shape. No load origin is
                // invented or inserted into the normalizer's private map.
                InterleavedRead.Op = Op.Const; InterleavedRead.In = []; InterleavedRead.Imm = (long)InterleavedSlot;
            }
            Head.Nodes.Insert(Head.Nodes.IndexOf(pageAfterFlag ? Zero : FlagOffset), InterleavedPage);
            Head.Nodes.InsertRange(Head.Nodes.IndexOf(Zero), [offset, InterleavedAddress, InterleavedRead]);
            if (got)
            {
                DescriptorRead = function.NewNode(Op.Load, VT.I64, Join, InterleavedRead);
                DescriptorRead.Addr = Join.Start;
                Join.Nodes.Insert(0, DescriptorRead); AfterCall.In[0] = DescriptorRead;
            }
            else AfterCall.In[0] = InterleavedRead;

            uint[] words = Enumerable.Repeat(0xD503201FU, checked((int)(function.End - Start) / 4)).ToArray();
            void Word(ulong at, uint word) => words[checked((int)(at - Start) / 4)] = word;
            Word(Start, Program.Branch(Start, Fixture.Before.Address, link: true));
            Word(Start + 4, Adrp(Start + 4, 0x5000, 0)); Word(Start + 8, 0xF9400000);
            Word(InterleavedPage.Addr, Adrp(InterleavedPage.Addr, nativeRead, 19));
            Word(Flag.Addr, 0xB940E008);
            Word(InterleavedRead.Addr, 0xF9400000U | ((uint)(nativeRead & 0xFFF) / 8 << 10) | (19U << 5) | 19U);
            Word(Branch.Addr, CompareBranch(Branch.Addr, zeroBranch ? Cold.Start : Join.Start, zeroBranch));
            Word(Call.Addr, Program.Branch(Call.Addr, Program.Tail, link: true));
            Word(Cold.End - 4, Program.Branch(Cold.End - 4, Join.Start));
            if (got) Word(Join.Start, 0xF9400260); // LDR X0,[X19] consumes the prepared metadata-slot address.
            Word(AfterCall.Addr, Program.Branch(AfterCall.Addr, Fixture.After.Address, link: true));
            Word(Join.End - 4, 0xD65F03C0);
            Check(Image.FunctionTable.RemoveAll(r => r.Start == Start) == 1 &&
                Image.Sections.RemoveAll(s => s.Va == Start) == 1, "replace only the fixture caller extent");
            Image.Add(Start, words);
        }

        internal void DuplicateInterleavedRead()
        {
            Node clone = Fixture.Function.NewNode(Op.Load, VT.I64, Head, InterleavedRead.In.ToArray());
            clone.Addr = InterleavedRead.Addr;
            Head.Nodes.Insert(Head.Nodes.IndexOf(InterleavedRead) + 1, clone);
        }

        internal void InterleavedEffect(bool call)
        {
            Node zero = Fixture.Function.NewNode(Op.Const, VT.I64, Head); zero.Imm = 0;
            zero.Addr = InterleavedRead.Addr; Head.Nodes.Insert(Head.Nodes.IndexOf(InterleavedRead), zero);
            AfterCall.In[0] = zero;
            InterleavedRead.Type = VT.None;
            if (call)
            {
                InterleavedRead.Op = Op.Call; InterleavedRead.In = [zero];
                InterleavedRead.Aux = new CallInfo { Target = Fixture.Before.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
                Image.Word(InterleavedRead.Addr, Program.Branch(InterleavedRead.Addr, Fixture.Before.Address, link: true));
            }
            else
            {
                InterleavedRead.Op = Op.Store; InterleavedRead.In = [InterleavedAddress, zero];
                Image.Word(InterleavedRead.Addr, 0xF9000000U | ((uint)(InterleavedSlot & 0xFFF) / 8 << 10) | (19U << 5) | 31U);
            }
        }

        internal string NativeCallerBytes()
        {
            if (!Image.TrySpan(Start, checked((int)(Fixture.Function.End - Start)), out var bytes))
                throw new InvalidOperationException("fixture caller bytes are missing");
            return Convert.ToHexString(bytes);
        }
    }
}
