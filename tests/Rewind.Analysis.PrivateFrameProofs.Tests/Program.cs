using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private const BindingFlags Static = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
    private static int assertions;
    private static void Check(bool condition, string reason) { assertions++; if (!condition) throw new InvalidOperationException(reason); }
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static Type SnapshotType => typeof(MethodPipeline).Assembly.GetType("Rewind.Analysis.Recover.CompleteCopyReadSnapshots", true)!;
    private static void Normalize(HMethod body, params ulong[] sites) => SnapshotType.GetMethod("Run", Static)!.Invoke(null, [body, sites]);
    private static bool Leaf(HMethod body) => (bool)SnapshotType.GetMethod("ClassReadLeaf", Static)!.Invoke(null, [body])!;
    private static int Fields(HMethod body, FieldDef field)
    {
        int count = 0;
        void Count(HExpr value)
        {
            if (value is HField selected && ReferenceEquals(selected.Field, field)) count++;
            switch (value)
            {
                case HField { Object: { } owner }: Count(owner); break;
                case HUnary unary: Count(unary.Operand); break;
                case HBinary binary: Count(binary.Left); Count(binary.Right); break;
                case HCompare compare: Count(compare.Left); Count(compare.Right); break;
                case HConv conversion: Count(conversion.Operand); break;
                case HAddressOf address: Count(address.Target); break;
                case HDeref dereference: Count(dereference.Pointer); break;
                case HCall call:
                    if (call.This != null) Count(call.This);
                    foreach (HExpr argument in call.Arguments) Count(argument); break;
            }
        }
        foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements))
            switch (statement)
            {
                case HAssign assignment: Count(assignment.Target); Count(assignment.Value); break;
                case HEval evaluation: Count(evaluation.Expression); break;
                case HReturn { Value: { } value }: Count(value); break;
                case HBranch branch: Count(branch.Condition); break;
            }
        return count;
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("synthetic", 0x1000, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        }
    }

    private sealed class Fixture
    {
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly TypeDef Owner, Pair, Triple;
        public readonly MethodDef Caller, Getter, Consume, Mutate;
        public readonly FieldDef Bits, Parent;
        public readonly TypeSig U4, U8, Bool;
        public Fixture()
        {
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            var assembly = new AssemblyModel { Name = "PrivateFrameProofFixture", ImageName = "PrivateFrameProofFixture.dll" };
            Model.Assemblies = [assembly];
            TypeDef Type(int index, string name, bool value)
            {
                var type = new TypeDef { Index = index, Name = name, Namespace = "Fixture", Assembly = assembly,
                    IsValueType = value, Token = 0x02000001U + (uint)index,
                    Flags = TypeDef.Sealed | 1 | (value ? TypeDef.SequentialLayout : 0) };
                type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type); return type;
            }
            Owner = Type(0, "Holder", false); Pair = Type(1, "Pair", true); Triple = Type(2, "Triple", true);
            U4 = Model.Sigs.Primitive(Il2CppTypeEnum.U4); U8 = Model.Sigs.Primitive(Il2CppTypeEnum.U8);
            Bool = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
            Bits = new FieldDef { DeclaringType = Owner, Name = "Bits", Type = U4, Offset = 16, Attrs = 6, Token = 0x04000001 };
            Parent = new FieldDef { DeclaringType = Owner, Name = "Parent", Type = Owner.Sig, Offset = 24, Attrs = 6, Token = 0x04000002 };
            Owner.Fields = [Bits, Parent];
            Pair.Fields = Enumerable.Range(0, 2).Select(i => new FieldDef { Index = i + 2, DeclaringType = Pair,
                Name = "Word" + i, Type = U8, Offset = 16 + i * 8, Attrs = 6, Token = 0x04000003U + (uint)i }).ToArray();
            Triple.Fields = Enumerable.Range(0, 3).Select(i => new FieldDef { Index = i + 4, DeclaringType = Triple,
                Name = "Word" + i, Type = U8, Offset = 16 + i * 8, Attrs = 6, Token = 0x04000005U + (uint)i }).ToArray();
            MethodDef Method(int index, string name, TypeSig result, bool isStatic, params TypeSig[] parameters) => new()
            {
                Index = index, DeclaringType = Owner, Name = name, Address = 0x1000UL + (ulong)index * 0x100,
                ReturnType = result, Flags = (ushort)(6 | (isStatic ? MethodDef.Static : 0)), Slot = MethodDef.InvalidSlot,
                Token = 0x06000001U + (uint)index,
                Parameters = parameters.Select((type, i) => new ParamDef { Position = i, Index = i + index * 8, Name = "arg" + i, Type = type }).ToArray(),
            };
            Caller = Method(0, "Read", U4, true, Owner.Sig, Bool);
            Getter = Method(1, "Test", Bool, false);
            Consume = Method(2, "Consume", Triple.Sig, true, U8, Pair.Sig, Model.Sigs.Primitive(Il2CppTypeEnum.R4));
            Mutate = Method(3, "Mutate", Model.Sigs.Primitive(Il2CppTypeEnum.Void), true);
            Owner.Methods = [Caller, Getter, Consume, Mutate];
            Model.Types = [Owner, Pair, Triple]; Model.Methods = Owner.Methods;
            Model.Fields = Owner.Fields.Concat(Pair.Fields).Concat(Triple.Fields).ToArray();
            foreach (MethodDef method in Model.Methods) Model.MethodsByAddress[method.Address] = [method];
            Analysis = new ProgramAnalysis(Model, new Helpers());
        }
        public HField Read(int argument = 0) => new() { Object = new HArg(argument) { Type = Owner.Sig }, Field = Bits, Type = U4 };
        public HExpr Bit(HExpr value, uint bit = 1) => new HCompare(HCompareOp.Ne,
            new HBinary(HBinaryOp.And, value, new HConst(bit, U4)) { Type = U4 }, new HConst(0U, U4)) { Type = Bool };
        public HMethod LeafBody()
        {
            var body = new HMethod { Method = Getter }; var block = new HBlock(); body.Blocks.Add(block);
            block.Statements.Add(new HReturn(Bit(Read(-1))) { Address = Getter.Address + 8 }); return body;
        }
        public HMethod Copy(bool repeated, uint bit = 1)
        {
            var body = new HMethod { Method = Caller };
            var entry = new HBlock { Id = 0 }; var pass = new HBlock { Id = 1 }; var fail = new HBlock { Id = 2 };
            body.Blocks = [entry, pass, fail];
            var flags = body.NewLocal(U4, "flags"); var condition = body.NewLocal(Bool, "condition");
            if (repeated)
            {
                entry.Statements.Add(new HAssign(new HLocal(condition) { Type = Bool }, Bit(Read(), bit)) { Address = 0x1010 });
                entry.Statements.Add(new HBranch(new HCompare(HCompareOp.Ne,
                    new HConv(HConvKind.U1, new HLocal(condition) { Type = Bool }) { Type = U4 }, new HConst(0U, U4)) { Type = Bool }, pass, fail) { Address = 0x1014 });
            }
            else
            {
                entry.Statements.Add(new HAssign(new HLocal(flags) { Type = U4 }, Read()) { Address = 0x1010 });
                entry.Statements.Add(new HBranch(Bit(new HLocal(flags) { Type = U4 }, bit), pass, fail) { Address = 0x1014 });
            }
            HExpr value = repeated ? Read() : new HLocal(flags) { Type = U4 };
            pass.Statements.Add(new HReturn(new HBinary(HBinaryOp.ShrUn, value, new HConst(3, U4)) { Type = U4 }) { Address = 0x1020 });
            fail.Statements.Add(new HReturn(new HConst(0U, U4)) { Address = 0x1030 });
            return body;
        }
    }

    private static string? Identity(HMethod body, Dictionary<object, int> members) => (string?)typeof(MethodPipeline).Assembly
        .GetType("Rewind.Analysis.Recover.CompleteBodyIdentity", true)!.GetMethod("Key", Static)!
        .Invoke(null, [body, members, false, null, false]);

    private static void CopyReads()
    {
        var f = new Fixture(); HMethod inline = f.Copy(false), outlined = f.Copy(true);
        Normalize(inline); Normalize(outlined);
        Check(Fields(inline, f.Bits) == 1 && Fields(outlined, f.Bits) == 1, "Only the dominated repeated ordinary read is coalesced");
        var members = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
        string? own = Identity(inline, members), copy = Identity(outlined, members);
        Check(own != null && own == copy, "Independent inline and expanded-leaf HIR have the same complete ordered key");
        HMethod different = f.Copy(true, 2); Normalize(different);
        Check(Identity(different, members) != own, "A different branch bit does not become the same copy");
        HMethod callBarrier = f.Copy(true);
        callBarrier.Blocks[1].Statements.Insert(0, new HEval(new HCall { Method = f.Mutate, Type = f.Mutate.ReturnType }) { Address = 0x1018 });
        Normalize(callBarrier);
        Check(Fields(callBarrier, f.Bits) == 2, "A call between reads invalidates the field snapshot");
        HMethod storeBarrier = f.Copy(true);
        storeBarrier.Blocks[1].Statements.Insert(0, new HAssign(f.Read(), new HConst(9U, f.U4)) { Address = 0x1018 });
        Normalize(storeBarrier);
        Check(Fields(storeBarrier, f.Bits) == 3, "A memory write retains itself and both observations");
        HMethod originalCall = f.Copy(true); Normalize(originalCall, 0x1018);
        Check(Fields(originalCall, f.Bits) == 2, "An unexpanded original native call is also a snapshot barrier");
        var diamond = new HMethod { Method = f.Caller }; var e = new HBlock(); var left = new HBlock { Id = 1 };
        var right = new HBlock { Id = 2 }; var join = new HBlock { Id = 3 }; diamond.Blocks = [e, left, right, join];
        e.Statements.Add(new HBranch(new HArg(1) { Type = f.Bool }, left, right) { Address = 0x1000 });
        left.Statements = [new HEval(f.Read()) { Address = 0x1010 }, new HJump(join) { Address = 0x1014 }];
        right.Statements = [new HJump(join) { Address = 0x1018 }];
        join.Statements = [new HReturn(f.Read()) { Address = 0x1020 }]; Normalize(diamond);
        Check(Fields(diamond, f.Bits) == 2, "A read absent on one incoming path cannot satisfy the join");
        HMethod leaf = f.LeafBody(); Check(Leaf(leaf), "The complete instance-field bit reader is an eligible class leaf");
        leaf.Blocks[0].Statements.Insert(0, new HAssign(f.Read(-1), new HConst(1U, f.U4)) { Address = 0x1100 });
        Check(!Leaf(leaf), "A class field write is not a read leaf");
        leaf = f.LeafBody(); leaf.Blocks[0].Statements.Insert(0, new HEval(new HCall { Method = f.Mutate }) { Address = 0x1100 });
        Check(!Leaf(leaf), "A side-effecting class helper cannot use the leaf rule");
        var pipeline = new MethodPipeline(f.Analysis); var caller = new HMethod { Method = f.Caller };
        var local = caller.NewLocal(f.Bool); var receiver = new HField { Object = new HArg(0) { Type = f.Owner.Sig }, Field = f.Parent, Type = f.Owner.Sig };
        var call = new HCall { Method = f.Getter, This = receiver, Type = f.Bool, NativeCopyTarget = f.Getter };
        var statement = new HAssign(new HLocal(local) { Type = f.Bool }, call) { Address = 0x1010 };
        caller.Blocks = [new HBlock { Statements = [statement] }];
        var replacement = (List<HStmt>?)typeof(MethodPipeline).GetMethod("SubstituteCompleteLinearCall", Instance)!
            .Invoke(pipeline, [caller, statement, call, f.LeafBody()]);
        Check(replacement is { Count: > 1 } && replacement[0] is HAssign { Value: HField }, "A class field receiver is captured as an object value before the expanded body");
        Check(replacement![0] is not HAssign { Value: HAddressOf }, "The class receiver variable is never passed as a byref");
        var shape = typeof(MethodPipeline).GetMethod("LinearCallShape", Static)!;
        Check((bool)shape.Invoke(null, [call])!, "An exact proved direct marker preserves class leaf eligibility");
        call.NativeCopyTarget = f.Mutate;
        Check(!(bool)shape.Invoke(null, [call])!, "A foreign direct marker cannot nominate this leaf");
    }

    private static (Function Function, Block Block, Node Sp) Graph()
    {
        var function = new Function { Address = 0x1000, End = 0x1080, Regs = RegisterModel.Arm64 };
        var block = new Block { Id = 0, Start = function.Address, End = function.End }; function.Blocks.Add(block);
        Node sp = function.NewNode(Op.Param, VT.I64, null); sp.Imm = function.Regs.StackPointer; function.Params[function.Regs.StackPointer] = sp;
        return (function, block, sp);
    }
    private static Node Constant(Function f, long n) { Node value = f.NewNode(Op.Const, VT.I64, null); value.Imm = n; return value; }
    private static Node At(Function f, Block b, Node sp, int offset)
    { Node value = f.NewNode(Op.Add, VT.I64, b, sp, Constant(f, offset)); b.Nodes.Add(value); return value; }

    private static void PhysicalInputs()
    {
        foreach (string variant in new[] { "exact", "stack", "unknown", "adapter", "duplicate", "unresolved", "foreign" })
        {
            var f = new Fixture(); var (function, block, sp) = Graph();
            var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0), new(ArgSlotKind.CheckedReceiver, 0) };
            slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
            slots.AddRange(Enumerable.Range(0, 4).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i)));
            slots.AddRange(Enumerable.Range(0, 4).Select(i => new ArgSlot(ArgSlotKind.Stack, i)));
            var loads = new List<Node>(); var inputs = new List<Node>();
            foreach (ArgSlot slot in slots)
            {
                if (slot.Kind != ArgSlotKind.Stack) { inputs.Add(Constant(function, 1)); continue; }
                Node address = At(function, block, sp, -128 + slot.Index * 8);
                Node load = function.NewNode(Op.Load, VT.I64, block, address); load.Addr = 0x1040;
                block.Nodes.Add(load); loads.Add(load); inputs.Add(load);
            }
            if (variant == "duplicate") slots[^1] = slots[^2];
            Node call = function.NewNode(Op.Call, VT.None, block, inputs.ToArray()); call.Addr = 0x1040;
            var info = new CallInfo { Indirect = true, Slots = slots }; call.Aux = info; block.Nodes.Add(call);
            Node written = function.NewNode(Op.Store, VT.None, block, At(function, block, sp, -16), Constant(function, 7)); block.Nodes.Add(written);
            block.Nodes.Add(function.NewNode(Op.Return, VT.None, block));
            Function owner = variant == "foreign" ? Graph().Function : function;
            var lifted = new LiftedMethod { Function = owner, Method = f.Caller, Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() };
            var builder = new HirBuilder(f.Analysis, lifted);
            if (variant == "stack") f.Consume.Parameters = Enumerable.Range(0, 9)
                .Select(i => new ParamDef { Index = i, Position = i, Name = "word" + i, Type = f.U8 }).ToArray();
            MethodAbi abi = f.Analysis.Abi.For(f.Consume, [], []);
            if (variant == "unknown") abi.Known = false;
            if (variant != "unresolved") builder.ChosenCalls[call] = (f.Consume, abi, variant == "adapter" ? 1 : 0);
            var pipeline = new MethodPipeline(f.Analysis);
            bool changed = (bool)typeof(MethodPipeline).GetMethod("TrimProvenPhysicalCallInputs", Instance)!.Invoke(pipeline, [function, builder])!;
            if (variant is not ("exact" or "stack")) { Check(!changed && info.Slots.Count == slots.Count, variant + " has no complete exclusion proof"); continue; }
            Check(changed, "The current exact indirect ABI feeds its unused physical inputs back");
            Check(info.Slots.Contains(new(ArgSlotKind.IntReg, 1)) && info.Slots.Contains(new(ArgSlotKind.IntReg, 2)), "Both words of the aggregate argument remain");
            Check(info.Slots.Contains(new(ArgSlotKind.IntReg, 8)), "The separate x8 result buffer remains");
            Check(info.Slots.Contains(new(ArgSlotKind.Target, 0)) && info.Slots.Contains(new(ArgSlotKind.CheckedReceiver, 0)), "Target and original receiver-check identities remain");
            Check(variant == "exact" ? !info.Slots.Any(slot => slot.Kind == ArgSlotKind.Stack) :
                info.Slots.Contains(new(ArgSlotKind.Stack, 0)) && info.Slots.Contains(new(ArgSlotKind.Stack, 1)) &&
                !info.Slots.Contains(new(ArgSlotKind.Stack, 2)), "The complete ABI retains consumed stack words and drops only excluded captures");
            DeadCode.Run(function);
            Check((variant == "exact" ? loads.All(load => load.Dead) :
                loads.Take(2).All(load => !load.Dead) && loads.Skip(2).All(load => load.Dead)) && !call.Dead && !written.Dead,
                "DCE removes only unused synthetic reads while preserving consumed memory, the original call and write");
            Check(!(bool)typeof(MethodPipeline).GetMethod("ResolvePrivateFrameParks", Instance)!.Invoke(pipeline, [lifted, builder])!, "A later graph alone cannot invent an original no-handler ticket");
        }
    }

    private static void ReferenceParks()
    {
        foreach (string variant in new[] { "closed", "unproved", "overlap", "phi", "no-exception-proof", "not-own-entry", "retaining-call" })
        {
            var (function, block, sp) = Graph();
            Node reference = function.NewNode(Op.Param, VT.I64, null); reference.Imm = 3; function.Params[3] = reference;
            Node slot = At(function, block, sp, -32), buffer = At(function, block, sp, -160), header = At(function, block, sp, -96);
            Node park = function.NewNode(Op.Store, VT.None, block, slot, reference); block.Nodes.Add(park);
            Node publication = function.NewNode(Op.Store, VT.None, block, header, buffer); block.Nodes.Add(publication);
            if (variant == "phi") block.Phis.Add(function.NewNode(Op.Phi, VT.I64, block, buffer, slot));
            if (variant == "overlap") block.Nodes.Add(function.NewNode(Op.Store, VT.None, block, slot, Constant(function, 0)));
            if (variant == "retaining-call")
            {
                Node escape = function.NewNode(Op.Call, VT.None, block, At(function, block, sp, -40));
                escape.Aux = new CallInfo { Target = 0x1800, Slots = [new(ArgSlotKind.IntReg, 0)] }; block.Nodes.Add(escape);
            }
            Node load = function.NewNode(Op.Load, VT.I64, block, slot); block.Nodes.Add(load);
            Node use = function.NewNode(Op.Store, VT.None, block, load, Constant(function, 23)); block.Nodes.Add(use);
            block.Nodes.Add(function.NewNode(Op.Return, VT.None, block));
            Func<Node, int, bool>? exception = variant == "no-exception-proof" ? null : static (_, _) => false;
            var references = variant == "not-own-entry" ? new HashSet<Node>() : new HashSet<Node> { reference };
            bool Proof(Node store, int protectedSlot) => variant != "unproved" && ReferenceEquals(store, publication) && protectedSlot == -32;
            ParkedAddresses.Run(function, static (_, _) => 16, exception, static (_, _) => false, references, Proof);
            if (variant == "closed") Check(load.Dead && ReferenceEquals(use.In[0], reference), "The original byref is restored only with a complete independent disjoint publication proof");
            else Check(!load.Dead && ReferenceEquals(use.In[0], load), variant + " cannot promote the ambiguous reference");
        }
        foreach (bool bounded in new[] { false, true })
        {
            var (function, block, sp) = Graph();
            Node buffer = At(function, block, sp, -160), carrier = At(function, block, sp, -96), slot = At(function, block, sp, -32);
            block.Nodes.Add(function.NewNode(Op.Store, VT.None, block, carrier, buffer));
            Node published = function.NewNode(Op.Load, VT.I64, block, carrier); block.Nodes.Add(published);
            Node observe = function.NewNode(Op.Call, VT.None, block, published);
            observe.Aux = new CallInfo { Target = 0x1810, Slots = [new(ArgSlotKind.IntReg, 0)] }; block.Nodes.Add(observe);
            block.Nodes.Add(function.NewNode(Op.Store, VT.None, block, slot, Constant(function, 11)));
            Node first = function.NewNode(Op.Load, VT.I64, block, slot); block.Nodes.Add(first);
            Node consume = function.NewNode(Op.Call, VT.None, block, first);
            consume.Aux = new CallInfo { Target = 0x1800, Slots = [new(ArgSlotKind.IntReg, 0)] }; block.Nodes.Add(consume);
            block.Nodes.Add(function.NewNode(Op.Store, VT.None, block, slot, Constant(function, 22)));
            Node second = function.NewNode(Op.Load, VT.I64, block, slot); block.Nodes.Add(second);
            block.Nodes.Add(function.NewNode(Op.Return, VT.None, block, second));
            int moved = StackSplitting.Run(function, [-32], reach: offset => bounded && offset == -160 ? 48 : -1);
            Check(bounded ? moved > 0 : moved == 0, bounded
                ? "An independently bounded lower publication does not merge the two higher slot lifetimes"
                : "An unbounded lower publication continues to block lifetime splitting");
        }
        CaptureExclusion();
    }

    private static void CaptureExclusion()
    {
        var f = new Fixture();
        Type type = typeof(MethodPipeline).Assembly.GetType("Rewind.Analysis.Recover.NativeArgumentCapture", true)!;
        object cache = type.GetConstructor(Instance, null, [typeof(ProgramAnalysis)], null)!.Invoke([f.Analysis]);
        var answers = (Dictionary<(ulong, ArgSlot), bool>)type.GetField("_answers", Instance)!.GetValue(cache)!;
        MethodInfo scoped = type.GetMethod("DoesNotRetain", Instance, null, [typeof(Node), typeof(int), typeof(ulong)], null)!;
        MethodInfo ordinary = type.GetMethod("DoesNotRetain", Instance, null, [typeof(Node), typeof(int)], null)!;
        MethodInfo recursive = type.GetMethod("DoesNotRetain", Instance, null, [typeof(ulong), typeof(ArgSlot)], null)!;
        FieldInfo excluded = type.GetField("_excludedBody", Instance)!;
        var (function, block, _) = Graph();
        Node call = function.NewNode(Op.Call, VT.None, block, Constant(function, 1));
        var slot = new ArgSlot(ArgSlotKind.IntReg, 0);
        var info = new CallInfo { Target = f.Getter.Address, Slots = [slot] }; call.Aux = info;
        // An already established synthetic summary is a cache fixture, not new native proof.
        answers[(f.Getter.Address, slot)] = true;
        Check(!(bool)scoped.Invoke(cache, [call, 0, f.Getter.Address])!, "The forbidden actual body is rejected before even a successful cached answer");
        Check(excluded.GetValue(cache) == null && (bool)ordinary.Invoke(cache, [call, 0])!, "The exclusion is restored and the ordinary cache entry remains unchanged");
        ulong alias = 0x1500;
        f.Model.MethodsByAddress[alias] = [f.Getter]; answers[(alias, slot)] = true; info.Target = alias;
        Check(!(bool)scoped.Invoke(cache, [call, 0, f.Getter.Address])!, "A resolved address alias cannot bypass the forbidden body");
        excluded.SetValue(cache, f.Getter.Address);
        try
        {
            Check(!(bool)recursive.Invoke(cache, [alias, slot])!, "The recursive address entry retains the outer caller exclusion");
            Check(!(bool)scoped.Invoke(cache, [call, 0, f.Mutate.Address])!, "A nested scope cannot weaken the existing exclusion");
            Check((ulong)excluded.GetValue(cache)! == f.Getter.Address, "A rejected nested request preserves its outer scope");
        }
        finally { excluded.SetValue(cache, null); }
        info.Target = f.Mutate.Address;
        Check(!(bool)scoped.Invoke(cache, [call, 0, f.Caller.Address])!, "Missing real ELF/FDE proof remains unknown under the scope");
        Check(!answers.ContainsKey((f.Mutate.Address, slot)), "A scoped failure does not poison the global negative cache");
        Check(!(bool)ordinary.Invoke(cache, [call, 0])! && answers.TryGetValue((f.Mutate.Address, slot), out bool known) && !known,
            "The ordinary unrestricted entry retains its original negative-cache behavior");
    }

    private static int Main(string[] args)
    {
        string? report = null; var selected = new HashSet<string>();
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 >= args.Length) throw new ArgumentException("Missing option value");
            if (args[i] == "--group") selected.UnionWith(args[i + 1].Split(','));
            else if (args[i] == "--report") report = args[i + 1]; else throw new ArgumentException("Unknown option");
        }
        (string Id, Action Run)[] groups = [("copy-read-snapshots", CopyReads), ("physical-call-inputs", PhysicalInputs), ("private-reference-parks", ReferenceParks)];
        if (selected.Except(groups.Select(group => group.Id)).Any()) throw new ArgumentException("Unknown group");
        var results = new List<object>(); bool failed = false;
        foreach (var group in groups)
        {
            if (selected.Count != 0 && !selected.Contains(group.Id)) continue;
            int before = assertions; string? error = null;
            try { group.Run(); } catch (Exception exception) { failed = true; error = exception.ToString(); }
            var result = new { group = group.Id, status = error == null ? "pass" : "fail", assertions = assertions - before, error };
            results.Add(result); Console.WriteLine(JsonSerializer.Serialize(result));
        }
        string receipt = JsonSerializer.Serialize(new { suite = "private-frame-proof-delta", assertions, groups = results,
            analysis_binary_sha256 = Hash(typeof(MethodPipeline).Assembly.Location), core_binary_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            fixture_binary_sha256 = Hash(typeof(Program).Assembly.Location),
            scope = "Synthetic HIR/IR, actual physical ABI and proof APIs; no game input, MakeProgram, Lift, Recover or historical suite." }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(receipt); if (report != null) File.WriteAllText(report, receipt + Environment.NewLine);
        return failed ? 1 : 0;
    }
}
