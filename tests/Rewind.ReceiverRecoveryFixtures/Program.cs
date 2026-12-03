using System.Collections;
using System.Collections.Concurrent;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using CMethodAttributes = Mono.Cecil.MethodAttributes;
using CFieldAttributes = Mono.Cecil.FieldAttributes;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly Type Proof = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.UnusedReceiverProof")!;
    private static readonly Type SVal = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal")!;

    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static int Main(string[] args)
    {
        string? journal = null, report = null;
        var selected = new HashSet<string>(StringComparer.Ordinal);
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            switch (args[i])
            {
                case "--group": selected.UnionWith(args[i + 1].Split(',', StringSplitOptions.RemoveEmptyEntries)); break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group raw-proof,receiver-selection,call-semantics,metadata-derived-delta,forwarded-receiver-delta,metadata-phi-delta --journal file.jsonl --report file.json");
            }
        }
        if (journal == null) throw new ArgumentException("--journal is required; successful groups are never rerun for the same binaries/fixture.");
        var identity = new
        {
            fixture_sha256 = Hash(Assembly.GetExecutingAssembly().Location),
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location)
        };
        string key = Convert.ToHexStringLower(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(JsonSerializer.Serialize(identity))));
        var groups = new (string Id, Action Run)[]
        {
            ("raw-proof", RawProof), ("receiver-selection", ReceiverSelection), ("call-semantics", CallSemantics),
            ("metadata-derived-delta", MetadataDerivedDelta), ("forwarded-receiver-delta", ForwardedReceiverDelta),
            ("metadata-phi-delta", MetadataPhiDelta)
        };
        if (selected.Except(groups.Select(g => g.Id)).Any()) throw new ArgumentException("Unknown group");
        var passed = new HashSet<string>();
        if (File.Exists(journal))
            foreach (string line in File.ReadLines(journal))
            {
                if (string.IsNullOrWhiteSpace(line)) continue;
                using JsonDocument doc = JsonDocument.Parse(line);
                var root = doc.RootElement;
                if (root.GetProperty("identity_key").GetString() == key && root.GetProperty("status").GetString() == "pass")
                    passed.Add(root.GetProperty("group").GetString()!);
            }
        var results = new List<object>();
        bool failed = false;
        foreach (var group in groups)
        {
            if (selected.Count != 0 && !selected.Contains(group.Id)) continue;
            int before = assertions;
            string? error = null;
            bool skip = passed.Contains(group.Id);
            if (!skip)
                try { group.Run(); }
                catch (Exception e) { error = e.ToString(); failed = true; }
            var row = new
            {
                identity_key = key, group = group.Id, status = skip ? "skip-pass" : error == null ? "pass" : "fail",
                assertions = assertions - before, error, utc = DateTime.UtcNow.ToString("O")
            };
            string json = JsonSerializer.Serialize(row);
            File.AppendAllText(journal, json + Environment.NewLine);
            Console.WriteLine(json);
            results.Add(row);
        }
        var summary = new { suite = "receiver-recovery-r25", identity, identity_key = key, assertions, groups = results,
            scope = "New synthetic AArch64/model and emitted-IL fixtures only; no historical suite, game/native batch or Unity." };
        string output = JsonSerializer.Serialize(summary, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(output);
        if (report != null) File.WriteAllText(report, output + Environment.NewLine);
        return failed ? 1 : 0;
    }

    private static void Check(bool condition, string why)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(why);
    }
    private static object? Invoke(object? target, Type type, string name, params object?[] args)
    {
        bool Fits(Type parameter, object? value)
        {
            if (parameter.IsByRef) parameter = parameter.GetElementType()!;
            if (value == null) return !parameter.IsValueType || Nullable.GetUnderlyingType(parameter) != null;
            return parameter.IsInstanceOfType(value) || (Nullable.GetUnderlyingType(parameter)?.IsInstanceOfType(value) ?? false);
        }
        MethodInfo method = type.GetMethods(All).Single(m => m.Name == name && m.GetParameters().Length == args.Length &&
            m.GetParameters().Select((p, i) => Fits(p.ParameterType, args[i])).All(x => x));
        try { return method.Invoke(target, args); }
        catch (TargetInvocationException e) when (e.InnerException != null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw();
            throw;
        }
    }
    private static object? Invoke(object target, string name, params object?[] args) => Invoke(target, target.GetType(), name, args);
    private static void Set(object obj, string name, object value) => obj.GetType().GetField(name, All)!.SetValue(obj, value);
    private static object? Get(object obj, string name) => obj.GetType().GetField(name, All)!.GetValue(obj);

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("il2cpp", 0x1000, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Code(ulong at, params uint[] words)
        {
            for (int i = 0; i < words.Length; i++)
                System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)) + 4 * i), words[i]);
            FunctionTable.Add(new FunctionRange(at, at + (ulong)(4 * words.Length), 0));
        }
    }

    // These are actual constructors, including the metadata/binary constructors. The empty parsed model is
    // populated with a small linked definition graph before ProgramAnalysis constructs its ABI/context/cache.
    // No uninitialized HirBuilder, ProgramAnalysis, model or emitter is used.
    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly AssemblyModel AssemblyModel;
        public readonly TypeDef Owner, Other;
        public readonly MethodDef Ignored, ReadsThis, Forwarder, BranchReads, Unknown, Caller, CheckedCaller, SideEffect, VoidIgnored, RetX0, MoveLr, WritebackLr, AuthHint, PlainNop, Bti;
        public readonly ProgramAnalysis Analysis;
        public TypeSig Int => Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        public TypeSig Bool => Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        public TypeSig Void => Model.Sigs.Primitive(Il2CppTypeEnum.Void);

        public Fixture(bool staticCaller = false, bool otherCaller = false, bool derivedCaller = false, Action<Fixture>? configure = null)
        {
            var md = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null, [typeof(byte[]), typeof(int), typeof(int)], null)!
                .Invoke([new byte[32], 39, 3900]);
            var bin = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null, [typeof(NativeImage), typeof(int)], null)!
                .Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, md, bin);
            AssemblyModel = new AssemblyModel { Name = "ReceiverFixture" + Guid.NewGuid().ToString("N"), ImageName = "ReceiverFixture.dll" };
            Model.Assemblies = [AssemblyModel];
            Owner = Type("Owner"); Other = Type("Other");
            Ignored = Method(Owner, "Ignored", 0x1100, Int); Image.Code(0x1100, 0x528000e0, 0xd65f03c0); // mov w0,7; ret
            ReadsThis = Method(Owner, "ReadsThis", 0x1200, Int); Image.Code(0x1200, 0xf9400000, 0xd65f03c0); // ldr x0,[x0]; ret
            Forwarder = Method(Owner, "Forwarder", 0x1300, Int); Image.Code(0x1300, 0x17ffffc0); // b ReadsThis, forwarding x0
            BranchReads = Method(Owner, "BranchReads", 0x1400, Int); Image.Code(0x1400, 0x34000061, 0x528000e0, 0xd65f03c0, 0xd65f03c0);
            Unknown = Method(Owner, "Unknown", 0x1500, Int); Image.Code(0x1500, 0xffffffff, 0xd65f03c0);
            TypeDef callerType = derivedCaller ? Type("Derived") : otherCaller ? Other : Owner;
            if (derivedCaller) callerType.BaseType = Owner.Sig;
            Caller = Method(callerType, "Caller", 0x1600, Int, staticCaller); Image.Code(0x1600, 0x52800020, 0xd65f03c0);
            SideEffect = Method(Owner, "SideEffect", 0x1700, Int, true); Image.Code(0x1700, 0x52800060, 0xd65f03c0);
            VoidIgnored = Method(Owner, "VoidIgnored", 0x1800, Void); Image.Code(0x1800, 0xd65f03c0); // untouched x0 is not a void return
            CheckedCaller = Method(Owner, "CheckedCaller", 0x1900, Int); Image.Code(0x1900, 0x52800040, 0xd65f03c0);
            RetX0 = Method(Owner, "RetX0", 0x1a00, Void); Image.Code(0x1a00, 0xd65f0000);
            MoveLr = Method(Owner, "MoveLr", 0x1b00, Void); Image.Code(0x1b00, 0xaa0003fe, 0xd65f03c0);
            WritebackLr = Method(Owner, "WritebackLr", 0x1c00, Void); Image.Code(0x1c00, 0xf84087c1, 0xd65f03c0);
            AuthHint = Method(Owner, "AuthHint", 0x1d00, Void); Image.Code(0x1d00, 0xd503233f, 0xd65f03c0);
            PlainNop = Method(Owner, "PlainNop", 0x1e00, Void); Image.Code(0x1e00, 0xd503201f, 0xd65f03c0);
            Bti = Method(Owner, "Bti", 0x1f00, Void); Image.Code(0x1f00, 0xd503245f, 0xd65f03c0);
            configure?.Invoke(this); // Complete each new native/model graph before analysis builds its context.
            Analysis = new ProgramAnalysis(Model, new Helpers());
        }
        public TypeDef Type(string name)
        {
            var type = new TypeDef { Index = Model.Types.Length, Name = name, Namespace = "Fixture", Assembly = AssemblyModel,
                Token = (uint)(0x02000001 + Model.Types.Length), Flags = 1, BaseType = Model.Sigs.Primitive(Il2CppTypeEnum.Object) };
            type.Sig = Model.Sigs.TypeDef(type); Model.Types = [..Model.Types, type]; AssemblyModel.Types.Add(type);
            ((Dictionary<string, TypeDef>)Get(Model, "_typesByName")!)[type.ReflectionName] = type;
            return type;
        }
        public MethodDef Method(TypeDef type, string name, ulong address, TypeSig returns, bool isStatic = false)
        {
            var method = new MethodDef { Index = Model.Methods.Length, DeclaringType = type, Name = name, ReturnType = returns,
                Address = address, Token = (uint)(0x06000001 + Model.Methods.Length), Flags = (ushort)(6 | MethodDef.HideBySig | (isStatic ? MethodDef.Static : 0)),
                Slot = MethodDef.InvalidSlot };
            type.Methods = [..type.Methods, method]; Model.Methods = [..Model.Methods, method];
            if (address != 0) Model.MethodsByAddress[address] = [method];
            return method;
        }
        public bool Accept(MethodDef method, Function? raw = null, bool landingPad = false, FunctionRange? range = null) =>
            (bool)Invoke(null, Proof, "Accepts", raw ?? Analysis.NewLifter().Lift(method.Address), method.Address, 0,
                Analysis.Abi.For(method, [], []), landingPad, range ?? Analysis.RangeOf(method.Address), Image)!;
        public bool Closed(CallTarget target, MethodDef? method = null) => (bool)Invoke(null, Proof, "ClosedTarget", target, method ?? Ignored)!;

        public (HMethod H, HBlock Block, HCall Call, HirBuilder Builder, Node NativeCall, HExpr? CheckedOwner) Build(HExpr stale, MethodDef? target = null, bool checkedReceiver = false, bool heldLocal = false,
            Action<Function, Node, IDictionary>? setup = null)
        {
            target ??= Ignored;
            var fn = new Function { Address = Caller.Address, End = Caller.Address + 8, Regs = RegisterModel.Arm64 };
            var block = new Block { Id = 0, Start = Caller.Address, End = Caller.Address + 8 }; fn.Blocks.Add(block);
            Node old = fn.NewNode(Op.Param, VT.I64, null);
            Node metadata = fn.NewNode(Op.Const, VT.I64, null); metadata.Imm = 0;
            Node call = fn.NewNode(Op.Call, VT.None, block, old, metadata); call.Addr = Caller.Address + 4;
            var info = new CallInfo { Target = target.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            call.Aux = info; block.Nodes.Add(call);
            Node? owner = null;
            if (checkedReceiver)
            {
                owner = fn.NewNode(Op.Param, VT.I64, null); call.In = [..call.In, owner];
                info.Slots.Add(new ArgSlot(ArgSlotKind.CheckedReceiver, 0));
            }
            var lifted = new LiftedMethod { Function = fn, Method = Caller, Abi = Analysis.Abi.For(Caller, [], []), Normalization = new NormalizeResult() };
            var builder = new HirBuilder(Analysis, lifted);
            var meanings = (IDictionary)Get(builder, "_sem")!;
            object Sem(HExpr expression) => Activator.CreateInstance(SVal, All, null, [expression], null)!;
            meanings[old] = Sem(stale);
            setup?.Invoke(fn, old, meanings);
            var h = (HMethod)Get(builder, "_h")!;
            var hb = new HBlock { Id = 0 }; h.Blocks.Add(hb);
            HExpr? checkedOwner = null;
            if (owner != null)
            {
                HVar local = h.NewLocal(Owner.Sig, "checkedOwner");
                checkedOwner = new HLocal(local) { Type = Owner.Sig };
                hb.Statements.Add(new HAssign(new HLocal(local) { Type = Owner.Sig }, new HArg(-1) { Type = Owner.Sig }));
                meanings[owner] = Sem(checkedOwner);
            }
            Set(builder, "_cur", hb); Set(builder, "_block", block); Set(builder, "_node", call); Set(builder, "_cfg", new Cfg(fn));
            ((Dictionary<Node, int>)Get(builder, "_position")!)[call] = 0;
            ((Dictionary<Block, HBlock>)Get(builder, "_hblock")!)[block] = hb;
            if (heldLocal)
            {
                Node phi = fn.NewNode(Op.Phi, VT.I64, block, old, old);
                ((Dictionary<Node, List<Node>>)Get(builder, "_heldPhiReads")!)[old] = [phi];
                Invoke(builder, "Materialize", old, Sem(stale), true);
            }
            Invoke(builder, "BuildCall", call, target, Array.Empty<TypeSig>(), Array.Empty<TypeSig>(), false, false,
                null, false, null, 0, false, false, null, null);
            HCall result = hb.Statements.OfType<HEval>().Select(e => e.Expression).OfType<HCall>().Last();
            return (h, hb, result, builder, call, checkedOwner);
        }
    }

    private static void MetadataPhiDelta()
    {
        (HMethod H, HCall Call, Node Phi, HVar Variable, bool Read, bool Pending, string Text) Run(string mode)
        {
            var f = new Fixture(configure: x => x.Caller.Parameters = [new ParamDef { Name = "choose", Type = x.Bool }]);
            var fn = new Function { Address = f.Caller.Address, End = f.Caller.Address + 32, Regs = RegisterModel.Arm64 };
            Block entry = new() { Id = 0 }, left = new() { Id = 1 }, right = new() { Id = 2 }, join = new() { Id = 3 };
            fn.Blocks.AddRange([entry, left, right, join]);
            entry.Succs.AddRange([left, right]); left.Preds.Add(entry); right.Preds.Add(entry);
            left.Succs.Add(join); right.Succs.Add(join); join.Preds.AddRange([left, right]);
            Node condition = fn.NewNode(Op.Param, VT.I1, null);
            entry.Nodes.Add(fn.NewNode(Op.Branch, VT.None, entry, condition));
            Node slot = fn.NewNode(mode == "load" ? Op.Load : Op.SlotValue, VT.I64, left);
            slot.Imm = 0x1080;
            if (mode == "load") slot.In = [fn.NewNode(Op.Param, VT.I64, null)];
            left.Nodes.Add(slot);
            Node empty = fn.NewNode(mode == "undef" ? Op.Undef : Op.Const, VT.I64, right);
            empty.Imm = mode == "nonzero" ? 1 : 0;
            right.Nodes.Add(empty);
            if (mode == "effect")
            {
                Node producer = fn.NewNode(Op.Call, VT.None, right);
                producer.Aux = new CallInfo { Target = f.SideEffect.Address };
                right.Nodes.Add(producer);
                empty = fn.NewNode(Op.Proj, VT.I64, right, producer);
                empty.Imm = CallResult.IntReturn; right.Nodes.Add(empty);
            }
            Node phi = fn.NewNode(Op.Phi, VT.I64, join, slot, empty); join.Phis.Add(phi);
            if (mode == "cycle") phi.In[1] = phi;
            Node metadata = fn.NewNode(Op.Const, VT.I64, null); metadata.Imm = 0;
            Node call = fn.NewNode(Op.Call, VT.None, join, phi, mode == "other-argument" ? phi : metadata);
            MethodDef target = mode == "receiver-read" ? f.ReadsThis : f.Ignored;
            call.Aux = new CallInfo { Target = target.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
            join.Nodes.Add(call);
            join.Nodes.Add(fn.NewNode(Op.Return, VT.None, join, mode == "data" ? phi : metadata));
            left.Nodes.Add(fn.NewNode(Op.Jump, VT.None, left)); right.Nodes.Add(fn.NewNode(Op.Jump, VT.None, right));
            var lifted = new LiftedMethod { Function = fn, Method = f.Caller, Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() };
            var builder = new HirBuilder(f.Analysis, lifted);
            var h = (HMethod)Get(builder, "_h")!;
            HBlock hentry = new() { Id = 0 }, hleft = new() { Id = 1 }, hright = new() { Id = 2 }, hjoin = new() { Id = 3 };
            h.Blocks.AddRange([hentry, hleft, hright, hjoin]);
            foreach (var (block, hb) in new[] { (entry, hentry), (left, hleft), (right, hright), (join, hjoin) })
                ((Dictionary<Block, HBlock>)Get(builder, "_hblock")!)[block] = hb;
            hentry.Statements.Add(new HBranch(new HArg(0) { Type = f.Bool }, hleft, hright));
            var meanings = (IDictionary)Get(builder, "_sem")!;
            ((ConcurrentDictionary<ulong, MetadataUsage?>)Get(f.Model, "_usageCache")!)[0x1080] =
                new MetadataUsage(UsageKind.TypeInfo, f.Owner.Index) { Type = mode == "mismatch" ? f.Other.Sig : f.Owner.Sig };
            Type klass = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SKlass")!;
            meanings[slot] = Activator.CreateInstance(klass, All, null, [f.Owner.Sig], null)!;
            if (mode == "effect") meanings[empty] = Activator.CreateInstance(SVal, All, null,
                [new HCall { Method = f.SideEffect, Arguments = [], Type = f.Int }], null)!;
            Set(builder, "_cfg", new Cfg(fn)); Set(builder, "_block", join); Set(builder, "_cur", hjoin);
            Invoke(builder, "DeclarePhis", join);
            HVar variable = ((Dictionary<Node, HVar>)Get(builder, "_phiVar")!)[phi];
            // Keep the normal I64 register-local type explicit, as after phi type refinement in production.
            ((HLocal)Get(meanings[phi]!, "Expr")!).Type = variable.Type;
            foreach (var (from, block) in new[] { (left, hleft), (right, hright) })
            {
                Set(builder, "_block", from); Set(builder, "_cur", block);
                foreach (HAssign copy in (IEnumerable<HAssign>)Invoke(builder, "PhiCopies", from, join)!) block.Statements.Add(copy);
                block.Statements.Add(new HJump(hjoin));
            }
            bool pending = HirPrinter.Print(h).Contains("__klass()") && h.Problems.Count == 0;
            Set(builder, "_block", join); Set(builder, "_cur", hjoin); Set(builder, "_node", call);
            ((Dictionary<Node, int>)Get(builder, "_position")!)[call] = 0;
            if (mode == "already-read") Invoke(builder, "Eval", phi);
            Invoke(builder, "BuildCall", call, target, Array.Empty<TypeSig>(), Array.Empty<TypeSig>(), false, false,
                null, false, null, 0, false, false, null, null);
            HCall recovered = hjoin.Statements.OfType<HEval>().Select(e => e.Expression).OfType<HCall>().Last();
            if (mode == "data")
                hjoin.Statements.Add(new HReturn(new HConv(HConvKind.I4, (HExpr)Invoke(builder, "Value", phi)!) { Type = f.Int }));
            else hjoin.Statements.Add(new HReturn(new HConst(0, f.Int)));
            Invoke(builder, "SettlePhis"); HirCleanup.Run(h);
            return (h, recovered, phi, variable, ((HashSet<Node>)Get(builder, "_phiRead")!).Contains(phi), pending, HirPrinter.Print(h));
        }

        var exact = Run("zero");
        Check(exact.Pending, "the fixture exercises a real held Klass-to-data copy from PhiCopies before settlement");
        Check(exact.Call.ReceiverUnused && !exact.Read && exact.H.Problems.Count == 0,
            "a metadata/zero phi used only by the proved receiver does not commit a data read");
        Check(!exact.Text.Contains("__klass()") && !exact.H.Locals.Contains(exact.Variable),
            "SettlePhis and HirCleanup actually remove the unread copy and its marker");
        var undefined = Run("undef");
        Check(undefined.Call.ReceiverUnused && !undefined.Read && undefined.H.Problems.Count == 0 && !undefined.Text.Contains("__klass()"),
            "a metadata/undefined phi also remains non-data after the real settlement path");
        var used = Run("data");
        Check(used.Read && used.H.Problems.Any(p => p.Contains("Klass value used as data")) && used.Text.Contains("__klass()"),
            "a mixed real data use keeps its phi read and unresolved metadata data conversion");
        var prior = Run("already-read");
        Check(prior.Read && prior.H.Problems.Any(p => p.Contains("Klass value used as data")) && prior.Text.Contains("__klass()"),
            "an earlier phi read is never cleared by unused-receiver recovery");
        foreach (string mode in new[] { "other-argument", "mismatch", "load", "nonzero", "cycle" })
        {
            var rejected = Run(mode);
            Check(rejected.Read && rejected.H.Problems.Any(p => p.Contains("Klass value used as data")),
                "the phi keeps normal bookkeeping for rejected boundary " + mode);
        }
        var effect = Run("effect");
        Check(effect.Read && effect.Text.Split("SideEffect(").Length == 2,
            "a real deferred call feeding the unused receiver remains evaluated exactly once");
        var observed = Run("receiver-read");
        Check(!observed.Call.ReceiverUnused && observed.H.Problems.Any(p => p.Contains("object the code did not keep")),
            "metadata-phi handling cannot bypass the native receiver-use proof");
    }

    private static MethodDef ReceiverForwarder(Fixture f, string name, ulong address, ulong target,
        uint[]? before = null, uint? callInstruction = null)
    {
        MethodDef method = f.Method(f.Owner, name, address, f.Int);
        var words = new List<uint> { 0xa9bf7bfd, 0x910003fd }; // stp fp,lr,[sp,#-16]!; mov fp,sp
        if (before != null) words.AddRange(before);
        long delta = checked((long)target - (long)(address + (ulong)(words.Count * 4)));
        if ((delta & 3) != 0 || delta is < -0x08000000 or >= 0x08000000) throw new ArgumentOutOfRangeException(nameof(target));
        words.Add(callInstruction ?? (0x94000000u | ((uint)(delta >> 2) & 0x03ffffffu)));
        words.Add(0xa8c17bfd); words.Add(0xd65f03c0); // ldp fp,lr,[sp],#16; ret
        f.Image.Code(address, words.ToArray());
        return method;
    }

    private static void ForwardedReceiverDelta()
    {
        MethodDef forward = null!;
        var f = new Fixture(configure: x => forward = ReceiverForwarder(x, "ForwardUnused", 0x1120, x.Ignored.Address));
        var recovered = f.Build(new HConst(true, f.Bool), forward);
        Check(recovered.Call.ReceiverUnused && recovered.H.Problems.Count == 0 && ReferenceEquals(recovered.Call.ReceiverIndependentTarget, forward),
            "a real BL forwarding only this to an exact proved leaf closes the outer native proof");
        Check(!f.Accept(forward), "the original strict leaf entry does not silently accept call users without a dependent proof");
        var currentThis = new HArg(-1) { Type = f.Owner.Sig };
        var inner = f.Build(currentThis, f.Ignored);
        Check(inner.Call.ReceiverUnused && ReferenceEquals(inner.Call.This, currentThis),
            "the exact current this expression is retained while the proved native call is marked direct");

        void Reject(string name, Action<Fixture> configure, ulong target = 0x1120)
        {
            var fixture = new Fixture(configure: configure);
            MethodDef method = fixture.Model.MethodsByAddress[target].Single();
            var result = fixture.Build(new HConst(true, fixture.Bool), method);
            Check(!result.Call.ReceiverUnused && result.H.Problems.Any(p => p.Contains("object the code did not keep")), name);
        }
        Reject("a callee that reads this still rejects the forwarding caller", x =>
            ReceiverForwarder(x, "ForwardRead", 0x1120, x.ReadsThis.Address));
        Reject("a receiver store is not hidden by the forwarding exception", x =>
        {
            MethodDef store = x.Method(x.Owner, "StoreReceiver", 0x1140, x.Int);
            store.Parameters = [new ParamDef { Type = x.Model.Sigs.Pointer(x.Int), Name = "destination" }];
            x.Image.Code(0x1140, 0xf9000020, 0x528000e0, 0xd65f03c0); // str x0,[x1]; mov w0,7; ret
            ReceiverForwarder(x, "ForwardStore", 0x1120, store.Address);
        });
        Reject("entry this passed as another actual parameter remains observable", x =>
        {
            MethodDef argument = x.Method(x.Owner, "ReadArgument", 0x1140, x.Int);
            argument.Parameters = [new ParamDef { Type = x.Model.Sigs.Pointer(x.Int), Name = "source" }];
            x.Image.Code(0x1140, 0xf9400020, 0xd65f03c0); // ldr x0,[x1]; ret, receiver x0 itself is unused
            ReceiverForwarder(x, "ForwardTwice", 0x1120, argument.Address, [0xaa0003e1]); // mov x1,x0
        });
        Reject("an unrecognized native target is not an unused-this proof", x =>
        {
            x.Image.Code(0x1140, 0x528000e0, 0xd65f03c0); // no managed declaration
            ReceiverForwarder(x, "ForwardUnknown", 0x1120, 0x1140);
        });
        Reject("a resolved method at another native address cannot prove the called bytes", x =>
        {
            x.Image.Code(0x1140, 0xf9400000, 0xd65f03c0); // the alias really reads this
            x.Model.MethodsByAddress[0x1140] = [x.Ignored]; // exact target mismatch despite one resolved method
            ReceiverForwarder(x, "ForwardAlias", 0x1120, 0x1140);
        });
        Reject("a raw indirect call cannot acquire the direct target proof", x =>
            ReceiverForwarder(x, "ForwardIndirect", 0x1120, 0x1140, callInstruction: 0xd63f0020)); // blr x1
        Reject("a nested unknown instruction invalidates the complete proof", x =>
            ReceiverForwarder(x, "ForwardUnknownCode", 0x1120, x.Unknown.Address));
        Reject("each forwarded callee still requires its own complete native range", x =>
        {
            x.Image.FunctionTable.RemoveAll(r => r.Start == x.Ignored.Address);
            ReceiverForwarder(x, "ForwardUnbounded", 0x1120, x.Ignored.Address);
        });
        Reject("a nested RET x0 remains a real receiver-dependent control use", x =>
            ReceiverForwarder(x, "ForwardControl", 0x1120, x.RetX0.Address));
        Reject("a shared native method address is not an exact managed callee", x =>
        {
            MethodDef alias = x.Method(x.Owner, "SharedLeaf", x.Ignored.Address, x.Int);
            x.Model.MethodsByAddress[x.Ignored.Address] = [x.Ignored, alias];
            ReceiverForwarder(x, "ForwardShared", 0x1120, x.Ignored.Address);
        });
        Reject("virtual methods do not supply this direct-call proof", x =>
        {
            x.Ignored.Flags |= MethodDef.Virtual;
            ReceiverForwarder(x, "ForwardVirtual", 0x1120, x.Ignored.Address);
        });
        Reject("generic method contexts do not supply this closed proof", x =>
        {
            x.Ignored.GenericParameters = [new GenericParam { Name = "T", OwnerMethod = x.Ignored, IsMethodParameter = true }];
            ReceiverForwarder(x, "ForwardGeneric", 0x1120, x.Ignored.Address);
        });

        MethodDef cycle = null!;
        var cyclic = new Fixture(configure: x =>
        {
            cycle = ReceiverForwarder(x, "CycleA", 0x1120, 0x1140);
            ReceiverForwarder(x, "CycleB", 0x1140, 0x1120);
        });
        var cycleResult = cyclic.Build(new HConst(true, cyclic.Bool), cycle);
        Check(!cycleResult.Call.ReceiverUnused && ((IEnumerable)Get(cycleResult.Builder, "_provingUnusedNativeReceivers")!).Cast<object>().Count() == 0,
            "mutually recursive forwarding fails closed and clears the in-progress proof set");

        var addresses = new ulong[] { 0x1120, 0x1140, 0x1160, 0x1180, 0x1220, 0x1240, 0x1260, 0x1280 };
        foreach (int count in new[] { 7, 8 })
        {
            MethodDef first = null!;
            var chain = new Fixture(configure: x =>
            {
                ulong next = x.Ignored.Address;
                for (int i = count - 1; i >= 0; i--)
                {
                    first = ReceiverForwarder(x, "Bounded" + i, addresses[i], next);
                    next = first.Address;
                }
            });
            bool accepted = chain.Build(new HConst(true, chain.Bool), first).Call.ReceiverUnused;
            Check(accepted == (count == 7), "the proof accepts eight complete bodies and rejects a ninth dependency");
        }

        var realThis = new HArg(-1) { Type = f.Owner.Sig };
        var reads = f.Build(realThis, f.ReadsThis);
        Check(!reads.Call.ReceiverUnused && ReferenceEquals(reads.Call.This, realThis),
            "current this stays an ordinary receiver when its actual bytes are read");
        var checkedCall = f.Build(currentThis, forward, checkedReceiver: true);
        Check(!checkedCall.Call.ReceiverUnused && ReferenceEquals(checkedCall.Call.This, checkedCall.CheckedOwner),
            "an explicit checked receiver takes precedence over transitive unused-this proof");
        var arbitrary = new Fixture(configure: x => x.Caller.Parameters = [new ParamDef { Name = "other", Type = x.Owner.Sig }]);
        var otherArgument = new HArg(0) { Type = arbitrary.Owner.Sig };
        var other = arbitrary.Build(otherArgument, arbitrary.Ignored);
        Check(!other.Call.ReceiverUnused && ReferenceEquals(other.Call.This, otherArgument),
            "the new direct marker does not extend to arbitrary typed argument objects");
        var local = new HVar { Name = "typedReceiver", Type = f.Owner.Sig };
        Check(!f.Build(new HLocal(local) { Type = f.Owner.Sig }, f.Ignored).Call.ReceiverUnused,
            "a typed local is not inferred to be the exact current this");

        // Exercise the actual emitter and runtime for Caller -> ForwardUnused -> Ignored. Both native
        // this edges are proved, so a null this must not acquire an inserted callvirt check in the middle.
        var emitter = new AssemblyEmitter(f.Model); emitter.Build();
        var output = new BodyEmitter(emitter, f.Model);
        Check(output.Emit(f.Ignored, Body(f.Ignored, new HReturn(new HConst(7, f.Int)))) == null &&
            output.Emit(forward, Body(forward, new HReturn(inner.Call))) == null &&
            output.Emit(f.Caller, Body(f.Caller, new HReturn(recovered.Call))) == null,
            "all three bodies in the native-proved direct chain emit successfully");
        Check(new[] { emitter[forward], emitter[f.Caller] }.All(m => m.Body.Instructions.Count(i => i.OpCode == OpCodes.Call) == 1 &&
            !m.Body.Instructions.Any(i => i.OpCode == OpCodes.Callvirt)),
            "both edges are actual IL call instructions with no newly added receiver-null check");
        checkedCall.H.Method = f.CheckedCaller;
        checkedCall.Block.Statements[^1] = new HReturn(checkedCall.Call);
        Check(output.Emit(f.CheckedCaller, checkedCall.H) == null && emitter[f.CheckedCaller].Body.Instructions.Any(i => i.OpCode == OpCodes.Callvirt),
            "the checked receiver path still emits its callvirt check");
        var module = emitter[f.Owner].Module;
        void Bridge(string name, MethodDefinition method)
        {
            var bridge = new MethodDefinition(name, CMethodAttributes.Public | CMethodAttributes.Static, module.TypeSystem.Int32);
            emitter[f.Owner].Methods.Add(bridge);
            var il = bridge.Body.GetILProcessor(); il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Call, method); il.Emit(OpCodes.Ret);
        }
        Bridge("InvokeForwardedOnNull", emitter[f.Caller]);
        Bridge("InvokeCheckedForwardedOnNull", emitter[f.CheckedCaller]);
        using var stream = new MemoryStream(); emitter.Assemblies[f.AssemblyModel].Write(stream);
        Type loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Owner", true)!;
        Check((int)loaded.GetMethod("InvokeForwardedOnNull")!.Invoke(null, null)! == 7,
            "the actual three-body direct chain accepts null this and returns the original result");
        bool nullThrow = false;
        try { loaded.GetMethod("InvokeCheckedForwardedOnNull")!.Invoke(null, null); }
        catch (TargetInvocationException e) when (e.InnerException is NullReferenceException) { nullThrow = true; }
        Check(nullThrow, "a checked call still throws on the same null receiver");
    }

    private static void MetadataDerivedDelta()
    {
        var klass = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SKlass")!;
        (HMethod H, HBlock Block, HCall Call, HirBuilder Builder, Node NativeCall, HExpr? CheckedOwner) Build(
            Fixture f, MethodDef? target = null, bool checkedReceiver = false, Op kind = Op.SlotValue,
            bool resolved = true, bool mismatch = false, TypeSig? metadataType = null)
        {
            TypeSig type = metadataType ?? f.Owner.Sig;
            return f.Build(new HConst(17, f.Int), target, checkedReceiver, setup: (function, node, meanings) =>
            {
                node.Op = kind; node.Imm = 0x1080;
                if (kind == Op.Load) node.In = [function.NewNode(Op.Param, VT.I64, null)];
                if (resolved)
                    ((ConcurrentDictionary<ulong, MetadataUsage?>)Get(f.Model, "_usageCache")!)[0x1080] =
                        new MetadataUsage(UsageKind.TypeInfo, type.Definition?.Index ?? 0) { Type = mismatch ? f.Other.Sig : type };
                meanings[node] = Activator.CreateInstance(klass, All, null, [type], null)!;
            });
        }

        var derived = new Fixture(derivedCaller: true); var result = Build(derived);
        Check(result.Call.ReceiverUnused && ReferenceEquals(result.Call.ReceiverIndependentTarget, derived.Ignored) &&
            result.Call.This is HArg { Index: -1 } own && ReferenceEquals(own.Type, derived.Owner.Sig) && result.H.Problems.Count == 0,
            "Exact metadata capture plus a closed derived this uses the original nonvirtual target without manufacturing a class-pointer receiver");
        Check(result.NativeCall.In[0].Op == Op.SlotValue && result.NativeCall.In[0].Imm == 0x1080 &&
            result.Block.Statements.OfType<HEval>().Count() == 1,
            "The native metadata capture remains intact and introduces no extra managed evaluation");

        var deeper = new Fixture(derivedCaller: true);
        TypeDef middle = deeper.Type("Middle"); middle.BaseType = deeper.Owner.Sig; deeper.Caller.DeclaringType.BaseType = middle.Sig;
        Check(Build(deeper).Call.ReceiverUnused, "Each actual closed base edge supports a transitive widening");
        var same = new Fixture(); Check(Build(same).Call.ReceiverUnused, "A verified metadata slot also works with the already-supported exact current class");
        var zero = new Fixture(derivedCaller: true);
        Check(zero.Build(new HConst(null, zero.Model.Sigs.Primitive(Il2CppTypeEnum.Object))).Call.ReceiverUnused,
            "The same closed derived-this proof also fixes zeroed receiver captures in the affected caller family");

        void Reject(Fixture f, string why, MethodDef? target = null, Op kind = Op.SlotValue,
            bool resolved = true, bool mismatch = false, TypeSig? metadataType = null)
        {
            var refused = Build(f, target, kind: kind, resolved: resolved, mismatch: mismatch, metadataType: metadataType);
            Check(!refused.Call.ReceiverUnused && refused.H.Problems.Count != 0, why);
        }
        Reject(new Fixture(derivedCaller: true), "A class-looking SlotValue without metadata resolution keeps its gap", resolved: false);
        Reject(new Fixture(derivedCaller: true), "Cached semantic class and independently resolved metadata type must be identical", mismatch: true);
        Reject(new Fixture(derivedCaller: true), "A potentially throwing class load is not discarded as a constant metadata capture", kind: Op.Load);
        var reads = new Fixture(derivedCaller: true);
        Reject(reads, "The newly admitted metadata capture still needs the full native unused-this proof", target: reads.ReadsThis);
        Reject(new Fixture(otherCaller: true), "An unrelated current this cannot stand in for the target's declaring class");
        Reject(new Fixture(staticCaller: true, derivedCaller: true), "A static caller has no current this to widen");
        var cyclic = new Fixture(derivedCaller: true);
        cyclic.Caller.DeclaringType.BaseType = cyclic.Other.Sig; cyclic.Other.BaseType = cyclic.Caller.DeclaringType.Sig;
        Reject(cyclic, "A cyclic base chain cannot establish a path to the target class");
        var generic = new Fixture(derivedCaller: true);
        TypeDef open = generic.Type("GenericBase`1"); open.GenericParameters = [new GenericParam { Position = 0, Name = "T", OwnerType = open }];
        open.BaseType = generic.Owner.Sig; generic.Caller.DeclaringType.BaseType = generic.Model.Sigs.GenericInst(open, [generic.Int]);
        Reject(generic, "This narrow widening does not infer through a generic base substitution");
        var openSlot = new Fixture(derivedCaller: true);
        TypeDef openClass = openSlot.Type("OpenClass`1"); openClass.GenericParameters = [new GenericParam { Position = 0, Name = "T", OwnerType = openClass }];
        Reject(openSlot, "A bare generic TypeInfo is not a closed metadata capture", metadataType: openClass.Sig);
        var checkedCase = new Fixture(derivedCaller: true); var checkedResult = Build(checkedCase, checkedReceiver: true);
        Check(!checkedResult.Call.ReceiverUnused && ReferenceEquals(checkedResult.Call.This, checkedResult.CheckedOwner),
            "A real checked receiver still takes precedence over the newly recognized stale metadata slot");

        var emitter = new AssemblyEmitter(derived.Model); emitter.Build();
        var bodyEmitter = new BodyEmitter(emitter, derived.Model);
        Check(bodyEmitter.Emit(derived.Ignored, Body(derived.Ignored, new HReturn(new HConst(7, derived.Int)))) == null &&
            bodyEmitter.Emit(derived.Caller, Body(derived.Caller, new HReturn(result.Call))) == null,
            "The exact-base HArg annotation emits a valid derived caller through the existing proof contract");
        var instructions = emitter[derived.Caller].Body.Instructions;
        Check(instructions.Count(i => i.OpCode == OpCodes.Call && i.Operand is MethodReference m && m.Name == "Ignored") == 1 &&
            !instructions.Any(i => i.OpCode == OpCodes.Callvirt || i.OpCode == OpCodes.Castclass || i.OpCode == OpCodes.Newobj),
            "Derived this widens without a runtime cast, allocation or added callvirt null check");
        var bridge = new MethodDefinition("InvokeDerivedOnNull", CMethodAttributes.Public | CMethodAttributes.Static,
            emitter[derived.Caller].Module.TypeSystem.Int32);
        emitter[derived.Caller.DeclaringType].Methods.Add(bridge);
        var il = bridge.Body.GetILProcessor(); il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Call, emitter[derived.Caller]); il.Emit(OpCodes.Ret);
        using var stream = new MemoryStream(); emitter.Assemblies[derived.AssemblyModel].Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Check((int)loaded.GetType("Fixture.Derived", true)!.GetMethod("InvokeDerivedOnNull")!.Invoke(null, null)! == 7,
            "The emitted derived-to-base direct chain preserves the proved no-read behavior even with null this");
    }

    private static void RawProof()
    {
        var f = new Fixture();
        Check(f.Accept(f.Ignored), "A known bounded body overwrites incoming x0 before its meaningful return");
        Check(!f.Accept(f.ReadsThis), "Memory reads through entry x0 reject the proof");
        Check(!f.Accept(f.Forwarder), "Tail-call forwarding of x0 rejects the proof");
        Check(!f.Accept(f.BranchReads), "One branch returning entry x0 rejects an integer-returning callee");
        Check(!f.Accept(f.Unknown), "Unmodeled native instructions reject the proof");
        Check(f.Accept(f.VoidIgnored), "Untouched x0 in a raw void ReturnValues list is ABI-dead, not a machine read");
        Check(!f.Accept(f.RetX0), "RET x0 observes the receiver as a control target even for a void ABI");
        Check(!f.Accept(f.MoveLr), "MOV x30,x0 followed by RET cannot disappear as an unused SSA alias");
        Check(!f.Accept(f.WritebackLr), "A memory base writeback to x30 is not a restoration of LR");
        Check(!f.Accept(f.AuthHint), "A pointer-authentication hint cannot hide control-register inputs");
        Check(f.Accept(f.PlainNop) && f.Accept(f.Bti), "Ordinary NOP and BTI remain valid, without implicit receiver inputs");
        Check(!f.Accept(f.Ignored, landingPad: true), "Any native EH landing pad rejects, including cleanup-only paths");
        Check(!(bool)Invoke(null, Proof, "Accepts", f.Analysis.NewLifter().Lift(f.Ignored.Address), f.Ignored.Address, 0,
            f.Analysis.Abi.For(f.Ignored, [], []), false, null, f.Image)!, "Missing reliable native range rejects the proof");
        Check(!f.Accept(f.Ignored, range: new FunctionRange(0x1100, 0x1108, 0, true)), "Chained ranges cannot prove a complete callee");
        Check(!f.Accept(f.Ignored, range: new FunctionRange(0x1104, 0x1108, 0)), "Range start must match exact entry");
        Check(!f.Accept(f.Ignored, range: new FunctionRange(0x1100, 0x1104, 0)), "A block extending beyond its bound rejects");
        Function raw = f.Analysis.NewLifter().Lift(f.VoidIgnored.Address);
        Node p = raw.Params[0]; Block b = raw.Entry;
        Node phi = raw.NewNode(Op.Phi, VT.I64, b, p, p); b.Phis.Add(phi);
        Node ret = b.Nodes.Single(n => n.Op == Op.Return); ret.In[0] = phi;
        Check(f.Accept(f.VoidIgnored, raw), "Pure phi chains used only by ABI-dead return positions are harmless");
        Node store = raw.NewNode(Op.Store, VT.None, b, p, p); b.Nodes.Insert(0, store);
        Check(!f.Accept(f.VoidIgnored, raw), "A live store defeats the void-return exception");

        Check(f.Closed(new CallTarget { Methods = [f.Ignored] }), "Only one exact closed method is a target proof");
        Check(!f.Closed(new CallTarget { Methods = [f.Ignored], Forwarded = true }), "Forwarded managed targets reject");
        Check(!f.Closed(new CallTarget { Methods = [f.Ignored, f.ReadsThis] }), "Shared native bodies reject method ambiguity");
        f.Ignored.GenericParameters = [new GenericParam { Name = "T", OwnerMethod = f.Ignored, IsMethodParameter = true }];
        Check(!f.Closed(new CallTarget { Methods = [f.Ignored] }), "Open/generic method contexts reject");
        f.Ignored.GenericParameters = [];
        f.Owner.GenericParameters = [new GenericParam { Name = "T", OwnerType = f.Owner }];
        Check(!f.Closed(new CallTarget { Methods = [f.Ignored] }), "Generic declaring-class contexts reject");
        f.Owner.GenericParameters = [];
        TypeDef generic = f.Type("OpenBox`1");
        generic.GenericParameters = [new GenericParam { Name = "T", OwnerType = generic }];
        f.Ignored.ReturnType = generic.Sig;
        Check(!f.Closed(new CallTarget { Methods = [f.Ignored] }), "Bare generic return definitions are not closed despite ContainsGenericParameter being false");
        f.Ignored.ReturnType = f.Int;
        f.Ignored.Parameters = [new ParamDef { Type = f.Model.Sigs.SzArray(f.Model.Sigs.SzArray(generic.Sig)) }];
        Check(!f.Closed(new CallTarget { Methods = [f.Ignored] }), "Nested array elements cannot hide a bare generic definition");
        f.Ignored.Parameters = [];
        f.Ignored.ReturnType = f.Model.Sigs.GenericInst(generic, [f.Int, f.Bool]);
        Check(!f.Closed(new CallTarget { Methods = [f.Ignored] }), "Generic instance argument arity must exactly match its definition");
        f.Ignored.ReturnType = f.Int;
        f.Owner.Flags |= TypeDef.Interface;
        Check(!f.Closed(new CallTarget { Methods = [f.Ignored] }), "Interface-relative receivers do not become a concrete class proof");
    }

    private static void ReceiverSelection()
    {
        var f = new Fixture();
        var badBool = f.Build(new HConst(true, f.Bool));
        Check(badBool.H.Problems.Count == 0 && badBool.Call.This is HArg { Index: -1 }, "A stale bool acquires only same-class current this");
        Check(ReferenceEquals(badBool.Call.ReceiverIndependentTarget, f.Ignored), "Direct marker is bound to the exact proved MethodDef");
        var array = new HVar { Name = "array", Type = f.Model.Sigs.SzArray(f.Model.Sigs.Primitive(Il2CppTypeEnum.Object)) };
        var badArray = f.Build(new HLocal(array) { Type = array.Type });
        Check(badArray.Call.ReceiverUnused && badArray.Call.This?.Type == f.Owner.Sig, "A stale object[] is never cast to the declaring class");
        var decimalType = f.Type("DecimalLike"); decimalType.IsValueType = true;
        var decimalLocal = new HVar { Name = "decimalResult", Type = decimalType.Sig };
        Check(f.Build(new HLocal(decimalLocal) { Type = decimalType.Sig }).Call.ReceiverUnused,
            "A stale Decimal-like value is not treated as an object receiver");
        Check(f.Build(new HConst(true, f.Bool), f.VoidIgnored).Call.ReceiverUnused,
            "The selection path accepts only the ABI-dead x0 return of an otherwise unused-this void callee");
        var zero = f.Build(new HConst(null, f.Model.Sigs.Primitive(Il2CppTypeEnum.Object)));
        Check(zero.Call.ReceiverUnused, "A null stale value does not introduce a replacement null check");
        var checkedValue = f.Build(new HConst(true, f.Bool), checkedReceiver: true);
        Check(!checkedValue.Call.ReceiverUnused && ReferenceEquals(checkedValue.Call.This, checkedValue.CheckedOwner) &&
              checkedValue.CheckedOwner is HLocal local && checkedValue.H.Locals.Contains(local.Variable),
            "An original checked receiver keeps its declared local identity and callvirt null check");
        var reads = f.Build(new HConst(true, f.Bool), f.ReadsThis);
        Check(!reads.Call.ReceiverUnused && reads.H.Problems.Any(p => p.Contains("object the code did not keep")), "A callee reading x0 remains a visible gap");
        var staticF = new Fixture(staticCaller: true);
        var noThis = staticF.Build(new HConst(true, staticF.Bool));
        Check(!noThis.Call.ReceiverUnused && noThis.H.Problems.Count != 0, "No same-class current this means no invented receiver");
        var otherF = new Fixture(otherCaller: true);
        var otherThis = otherF.Build(new HConst(true, otherF.Bool));
        Check(!otherThis.Call.ReceiverUnused && otherThis.H.Problems.Count != 0, "A different declaring class is not cast into a receiver");
        var effect = new HCall { Method = f.SideEffect, Type = f.Int };
        var effects = f.Build(effect);
        Check(effects.Block.Statements.Count == 2 && effects.Block.Statements[0] is HEval { Expression: HCall first } && ReferenceEquals(first, effect),
            "The original receiver's pending call is evaluated once before the recovered call");
        var held = f.Build(new HCall { Method = f.SideEffect, Type = f.Int }, heldLocal: true);
        Check(((Dictionary<Node, List<Node>>)Get(held.Builder, "_heldPhiReads")!).Count == 0 &&
              ((HashSet<Node>)Get(held.Builder, "_phiRead")!).Count == 1,
            "Replacing an apparently atomic HLocal commits its held phi reads");
        Invoke(held.Builder, "SettlePhis");
        Check(held.Block.Statements.OfType<HAssign>().Count(a => a.Value is HCall c && ReferenceEquals(c.Method, f.SideEffect)) == 1,
            "A call materialized while only looked at survives phi settlement exactly once");
        var field = new FieldDef { Name = "Value", DeclaringType = f.Owner, Type = f.Int };
        var read = f.Build(new HField { Field = field, Object = new HConst(null, f.Owner.Sig), Type = f.Int });
        Check(!read.Call.ReceiverUnused && read.H.Problems.Count != 0, "Deferred nullable field reads fail closed instead of being erased by generic purity folding");
        Type copy = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Hir.HirCopy")!;
        var copied = (HCall)Invoke(null, copy, "Of", badBool.Call, null)!;
        Check(ReferenceEquals(copied.ReceiverIndependentTarget, f.Ignored), "HirCopy keeps exact direct-call proof identity");
        Check(HirPrinter.Print(copied, badBool.H).Contains("direct-unused-this"), "Canonical HIR text distinguishes the proved direct call");
    }

    private static HMethod Body(MethodDef method, params HStmt[] statements) =>
        new() { Method = method, Blocks = [new HBlock { Id = 0, Statements = statements.ToList() }] };

    private static void CallSemantics()
    {
        var f = new Fixture();
        var recovered = f.Build(new HConst(true, f.Bool));
        var emitter = new AssemblyEmitter(f.Model); emitter.Build();
        var bodyEmitter = new BodyEmitter(emitter, f.Model);
        Check(bodyEmitter.Emit(f.Ignored, Body(f.Ignored, new HReturn(new HConst(7, f.Int)))) == null, "Ignored callee emits");
        Check(bodyEmitter.Emit(f.Caller, Body(f.Caller, new HReturn(recovered.Call))) == null, "Recovered direct caller emits");
        var ordinary = new HCall { Method = f.Ignored, This = new HArg(-1) { Type = f.Owner.Sig }, Type = f.Int };
        Check(bodyEmitter.Emit(f.CheckedCaller, Body(f.CheckedCaller, new HReturn(ordinary))) == null, "Ordinary instance caller emits");
        Check(emitter[f.Caller].Body.Instructions.Any(i => i.OpCode == OpCodes.Call && i.Operand is MethodReference m && m.Name == "Ignored"), "The proven case actually emits IL call");
        Check(!emitter[f.Caller].Body.Instructions.Any(i => i.OpCode == OpCodes.Callvirt), "The proven case emits no receiver-null-check instruction");
        Check(emitter[f.CheckedCaller].Body.Instructions.Any(i => i.OpCode == OpCodes.Callvirt), "An ordinary nonvirtual method still emits IL callvirt");

        var module = emitter[f.Owner].Module;
        var counter = new FieldDefinition("Counter", CFieldAttributes.Public | CFieldAttributes.Static, module.TypeSystem.Int32);
        emitter[f.Owner].Fields.Add(counter);
        var side = emitter[f.SideEffect]; side.Body.Instructions.Clear();
        var il = side.Body.GetILProcessor(); il.Emit(OpCodes.Ldsfld, counter); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add);
        il.Emit(OpCodes.Stsfld, counter); il.Emit(OpCodes.Ldc_I4_3); il.Emit(OpCodes.Ret);
        var effects = f.Build(new HCall { Method = f.SideEffect, Type = f.Int });
        effects.Block.Statements.Add(new HReturn(new HConst(9, f.Int)));
        Check(bodyEmitter.Emit(f.Caller, effects.H) == null, "Preserved effect plus recovered call emits");
        string[] calls = emitter[f.Caller].Body.Instructions.Where(i => i.Operand is MethodReference && i.OpCode == OpCodes.Call)
            .Select(i => ((MethodReference)i.Operand).Name).ToArray();
        Check(calls.SequenceEqual(["SideEffect", "Ignored"]), "Emitted IL evaluates the old receiver call once and in original order");

        MethodDefinition Bridge(string name, MethodDefinition target)
        {
            var bridge = new MethodDefinition(name, CMethodAttributes.Public | CMethodAttributes.Static, module.TypeSystem.Int32);
            emitter[f.Owner].Methods.Add(bridge);
            var writer = bridge.Body.GetILProcessor(); writer.Emit(OpCodes.Ldnull); writer.Emit(OpCodes.Call, target); writer.Emit(OpCodes.Ret);
            return bridge;
        }
        Bridge("InvokeDirectOnNull", emitter[f.Caller]); Bridge("InvokeCheckedOnNull", emitter[f.CheckedCaller]);
        using var stream = new MemoryStream(); emitter.Assemblies[f.AssemblyModel].Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type owner = loaded.GetType("Fixture.Owner", true)!;
        Check((int)owner.GetMethod("InvokeDirectOnNull")!.Invoke(null, null)! == 9, "The actual emitted direct-call chain accepts null this");
        Check((int)owner.GetField("Counter")!.GetValue(null)! == 1, "The retained receiver effect executes exactly once");
        bool nullThrow = false;
        try { owner.GetMethod("InvokeCheckedOnNull")!.Invoke(null, null); }
        catch (TargetInvocationException e) when (e.InnerException is NullReferenceException) { nullThrow = true; }
        Check(nullThrow, "The unchanged callvirt case still throws on null");

        var retargeted = new HCall { Method = f.ReadsThis, This = new HArg(-1) { Type = f.Owner.Sig }, Type = f.Int, ReceiverIndependentTarget = f.Ignored };
        Check(bodyEmitter.Emit(f.CheckedCaller, Body(f.CheckedCaller, new HReturn(retargeted)))?.Contains("proof no longer matches") == true,
            "Changing the MethodDef cannot reuse another target's unused-this proof");
        var virtualized = new HCall { Method = f.Ignored, This = new HArg(-1) { Type = f.Owner.Sig }, Type = f.Int, ReceiverIndependentTarget = f.Ignored, Virtual = true };
        Check(bodyEmitter.Emit(f.CheckedCaller, Body(f.CheckedCaller, new HReturn(virtualized))) != null, "Virtual/constrained contexts cannot inherit a direct proof");
    }
}
