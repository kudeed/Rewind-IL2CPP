using System.Collections;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private static int assertions;
    private static readonly List<string> cases = [];
    private static readonly HelperInfo Allocate = new(HelperKind.SzArrayNew, 2, false, true, "fixture array allocation");
    private static readonly HelperInfo IsInstance = new(HelperKind.IsInst, 2, false, true, "fixture instance test");
    private static object Get(object target, string field) => target.GetType().GetField(field, Instance)!.GetValue(target)!;
    private static void Set(object target, string field, object value) => target.GetType().GetField(field, Instance)!.SetValue(target, value);
    private static object? Invoke(object target, string method, params object?[] values) =>
        target.GetType().GetMethod(method, Instance)!.Invoke(target, values);
    private static object Meaning(string name, params object?[] args) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!, Instance, null, args, null)!;
    private static void Check(bool condition, string why) { assertions++; if (!condition) throw new InvalidOperationException(why); }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Instruction(ulong address, uint word) => BitConverter.GetBytes(word).CopyTo(Memory, (int)(address - MemoryBase));
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly TypeDef Owner, Element;
        public readonly SzArraySig ArrayType;
        public readonly Function Function = new() { Address = 0x1000, End = 0x1400, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        public readonly Block NonNull = new() { Id = 1, Start = 0x1100, End = 0x1200 };
        public readonly Block Null = new() { Id = 2, Start = 0x1200, End = 0x1300 };
        public readonly Node Descriptor, Allocation, Array, Guard, ClassRead, ElementRead, CastCall, CastResult;
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        public readonly HBlock EntryOutput = new() { Id = 0 }, Output = new() { Id = 1 };
        public readonly IDictionary Meanings, Positions;

        public Fixture()
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "ExactArrayElementFixture", ImageName = "ExactArrayElementFixture.dll" };
            TypeDef Define(int index, string name)
            {
                var type = new TypeDef { Index = index, Token = 0x02000001U + (uint)index,
                    Assembly = assembly, Namespace = "Fixture", Name = name, Flags = 1 };
                type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type); return type;
            }
            Owner = Define(0, "Reader"); Element = Define(1, "Payload");
            ArrayType = Model.Sigs.SzArray(Element.Sig);
            TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            var method = new MethodDef { Index = 0, Token = 0x06000001, Name = "Check",
                DeclaringType = Owner, Address = Function.Address, ReturnType = obj,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
                Parameters = [new ParamDef { Index = 0, Position = 0, Name = "subject", Type = obj }] };
            Owner.Methods = [method]; Model.Assemblies = [assembly]; Model.Types = [Owner, Element]; Model.Methods = [method];
            var helpers = new Rewind.Analysis.Runtime.RuntimeHelpers();
            helpers.Add(0x1800, Allocate); helpers.Add(0x1810, IsInstance);
            Analysis = new ProgramAnalysis(Model, helpers);
            Function.Blocks.AddRange([Entry, NonNull, Null]);
            Entry.Succs.AddRange([NonNull, Null]); NonNull.Preds.Add(Entry); Null.Preds.Add(Entry);
            Node subject = Node(Entry, Op.Param, VT.I64);
            Descriptor = Node(Entry, Op.SlotValue, VT.I64);
            Node length = Constant(3);
            Allocation = Node(Entry, Op.Call, VT.None, Descriptor, length);
            Allocation.Aux = Call(0x1800);
            Array = Node(Entry, Op.Proj, VT.I64, Allocation); Array.Imm = CallResult.IntReturn;
            Node condition = Node(Entry, Op.CmpNe, VT.I1, Array, Constant(0));
            Guard = Node(Entry, Op.Branch, VT.None, condition);
            ClassRead = Node(NonNull, Op.Load, VT.I64, Array);
            Node elementAddress = Node(NonNull, Op.Add, VT.I64, ClassRead, Constant(Analysis.Klass.ElementClass));
            ElementRead = Node(NonNull, Op.Load, VT.I64, elementAddress);
            CastCall = Node(NonNull, Op.Call, VT.None, subject, ElementRead);
            CastCall.Aux = Call(0x1810);
            CastResult = Node(NonNull, Op.Proj, VT.I64, CastCall); CastResult.Imm = CallResult.IntReturn;
            Node(NonNull, Op.Return, VT.None, CastResult); Node(Null, Op.Return, VT.None, Constant(0));
            Builder = new HirBuilder(Analysis, new LiftedMethod { Function = Function, Method = method,
                ClassArguments = [], MethodArguments = [], Normalization = new NormalizeResult(),
                Abi = Analysis.Abi.For(method, [], []) });
            Hir = (HMethod)Get(Builder, "_h"); Hir.Blocks.AddRange([EntryOutput, Output]);
            Set(Builder, "_cfg", new Cfg(Function));
            // This boundary fixture explicitly requests saved call results to check their native
            // emission positions. It does not substitute for DecideMaterialization's own tests.
            var materialize = (ISet<Node>)Get(Builder, "_materialize");
            materialize.Add(Array); materialize.Add(CastResult);
            Meanings = (IDictionary)Get(Builder, "_sem"); Positions = (IDictionary)Get(Builder, "_position");
            Reindex();
            Image.Instruction(ClassRead.Addr, 0xF9400000);
            Image.Instruction(ElementRead.Addr, 0xF9400000 | ((uint)Analysis.Klass.ElementClass / 8 << 10));
            Meanings[Descriptor] = Meaning("SKlass", ArrayType);
            Meanings[subject] = Meaning("SVal", new HArg(0) { Type = obj });
            Set(Builder, "_cur", EntryOutput); Set(Builder, "_block", Entry);
            Invoke(Builder, "EmitHelperCall", Allocation, Allocate, false);
            // The production allocator translation has established the exact result's array type.
            Check(Meanings.Contains(Array), "the real SzArrayNew emitter must bind its result");
            Set(Builder, "_cur", Output); Set(Builder, "_block", NonNull);
            Meanings[ClassRead] = Meaning("SObjKlass", Array);
        }
        private static CallInfo Call(ulong target) => new() { Target = target,
            Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
        public Node Constant(long value) { Node node = Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node; }
        public Node Node(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
        }
        public void Reindex()
        {
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++)
                {
                    Positions[block.Nodes[i]] = i;
                    block.Nodes[i].Addr = block.Start + (ulong)i * 4;
                }
        }
        public object? ElementClass() => Invoke(Builder, "ClassDataLoad", ElementRead);
        public HExpr TranslateIsInst()
        {
            object proof = ElementClass() ?? throw new InvalidOperationException("element class was not proved");
            Meanings[ElementRead] = proof;
            Invoke(Builder, "EmitHelperCall", CastCall, IsInstance, false);
            return Output.Statements.OfType<HAssign>().Last().Value;
        }
    }

    private static void FreshArray()
    {
        var f = new Fixture();
        Node[] before = f.Function.Blocks.SelectMany(b => b.Nodes).ToArray();
        HExpr result = f.TranslateIsInst();
        Check(result is HTypeExpr { Op: HTypeOp.IsInst } test && ReferenceEquals(test.Target, f.Element.Sig) &&
            test.Operand is HArg { Index: 0 }, "the original type-test helper uses the exact allocation's element class");
        Check(f.Hir.Problems.Count == 0, "the proved type test does not become an opaque helper");
        Check(f.EntryOutput.Statements.Count == 1 && f.EntryOutput.Statements[0] is HAssign { Value: HNewArray array } &&
            ReferenceEquals(array.ElementType, f.Element.Sig), "the original allocation remains emitted once");
        Check(f.Output.Statements.Count == 1 && f.Output.Statements[0].Address == f.CastCall.Addr,
            "the type test stays at its native call position");
        Check(before.SequenceEqual(f.Function.Blocks.SelectMany(b => b.Nodes)) && !f.Guard.Dead &&
            !f.ClassRead.Dead && !f.ElementRead.Dead, "classification does not mutate native reads, guard or control flow");
        cases.Add("fresh_array_original_IsInst");
    }

    private static void Reject(string name, Action<Fixture> mutate)
    {
        var f = new Fixture(); mutate(f);
        Check(f.ElementClass() == null, name + " must not infer a runtime element class");
        Check(f.Output.Statements.Count == 0, name + " must not emit a substitute check");
        cases.Add(name);
    }

    private static void Main()
    {
        FreshArray();
        Reject("covariant_argument", f => { f.Array.Op = Op.Param; f.Array.In = []; });
        Reject("arbitrary_array_factory", f => ((CallInfo)f.Allocation.Aux!).Target = 0x1820);
        Reject("indirect_allocator", f => ((CallInfo)f.Allocation.Aux!).Indirect = true);
        Reject("nonreturning_allocator", f => ((CallInfo)f.Allocation.Aux!).NoReturn = true);
        Reject("other_return_projection", f => f.Array.Imm = CallResult.IntReturn2);
        Reject("unrelated_allocation_descriptor", f => f.Meanings[f.Descriptor] =
            Meaning("SKlass", f.Model.Sigs.SzArray(f.Model.Sigs.Primitive(Il2CppTypeEnum.String))));
        Reject("widened_static_array_type", f => f.Meanings[f.Array] =
            Meaning("SVal", new HArg(1) { Type = f.Model.Sigs.SzArray(f.Model.Sigs.Primitive(Il2CppTypeEnum.Object)) }));
        Reject("unknown_descriptor", f => f.Meanings.Remove(f.Descriptor));
        Reject("missing_length_argument", f => ((CallInfo)f.Allocation.Aux!).Slots.RemoveAt(1));
        var unguarded = new Fixture();
        unguarded.Guard.In = [unguarded.Constant(1)];
        HExpr unguardedTest = unguarded.TranslateIsInst();
        Check(unguardedTest is HTypeExpr { Op: HTypeOp.IsInst } unguardedInstance &&
            ReferenceEquals(unguardedInstance.Target, unguarded.Element.Sig) && unguarded.Hir.Problems.Count == 0,
            "An exact successful newarr allocation establishes its non-null runtime class without a separate guard");
        Check(unguarded.EntryOutput.Statements.Count == 1 && unguarded.EntryOutput.Statements[0] is HAssign { Value: HNewArray },
            "The original throwing allocation is retained once at its original point");
        cases.Add("fresh_allocation_without_redundant_null_guard");
        Reject("unrelated_header_owner", f => f.ClassRead.In = [f.Constant(0x1700)]);
        Reject("nonzero_header_offset", f => f.ClassRead.In =
            [f.Function.NewNode(Op.Add, VT.I64, f.NonNull, f.Array, f.Constant(8))]);
        Reject("other_class_member", f => f.ElementRead.In =
            [f.Function.NewNode(Op.Add, VT.I64, f.NonNull, f.ClassRead, f.Constant(f.Analysis.Klass.ElementClass + 8))]);
        Reject("partial_pointer_read", f => f.ElementRead.Type = VT.I32);
        Reject("acquire_element_read", f => f.Image.Instruction(f.ElementRead.Addr, 0xC8DFFC00));
        Reject("acquire_header_read", f => f.Image.Instruction(f.ClassRead.Addr, 0xC8DFFC00));
        Reject("dead_header_read", f => f.ClassRead.Dead = true);
        Reject("held_array_value", f => ((IDictionary)Get(f.Builder, "_heldProblems"))[f.Array] =
            new List<string> { "independent unresolved allocation" });
        Reject("reversed_native_read_order", f => {
            f.NonNull.Nodes.Remove(f.ClassRead); f.NonNull.Nodes.Insert(f.NonNull.Nodes.IndexOf(f.ElementRead) + 1, f.ClassRead);
            f.Reindex(); f.Image.Instruction(f.ClassRead.Addr, 0xF9400000); f.Image.Instruction(f.ElementRead.Addr, 0xF9400000);
        });
        Console.WriteLine(JsonSerializer.Serialize(new { passed = true, assertions, cases,
            scope = "exact allocation descriptor and original IsInst emission; covariance, null/order and nonordinary-load rejection" }));
    }
}
