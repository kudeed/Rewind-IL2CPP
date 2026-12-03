using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class RuntimeConstrainedCallCases
{
    private static readonly BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;

    internal static void Run()
    {
        string path = Path.Combine(AppContext.BaseDirectory, "Fixtures", "runtime-constrained-bridge-arm64.json");
        using JsonDocument document = JsonDocument.Parse(File.ReadAllBytes(path));
        JsonElement data = document.RootElement;
        var positive = new NativeFixture(data);
        Arm64RuntimeConstrainedCallContract.Contract contract = Match(positive)
            ?? throw new InvalidOperationException("complete original native constrained bridge did not bind");
        Program.Check(contract.Address == 0x1F2E2CC && contract.ClassInit == 0x1F631E0,
            "original complete bridge must bind to its public class-initializer endpoint");
        var relocated = new NativeFixture(data, 0x200000);
        Program.Check(Match(relocated)?.Address == contract.Address + 0x200000,
            "the entire contract may relocate; no absolute game helper address is a rule");

        foreach (int index in new[] { 0, 3, 9, 10, 13, 15, 18, 19, 20, 21, 23, 25, 29, 34, 41, 42, 43, 44, 48, 53, 55, 56, 58, 61, 64, 66, 67 })
        {
            var changed = new NativeFixture(data);
            ulong at = changed.Helper + (ulong)index * 4;
            changed.Word(at, changed.Word(at) ^ 1U);
            Program.Check(Match(changed) == null, "changed native branch/register/field/callee must fail: " + index);
        }
        foreach (int length in new[] { 268, 276 })
        {
            var changed = new NativeFixture(data); changed.Extent(changed.Helper, length);
            Program.Check(Match(changed) == null, "a prefix or adjacent function cannot complete the native proof");
        }
        var writable = new NativeFixture(data); writable.MakeWritable(writable.Helper);
        Program.Check(Match(writable) == null, "writable executable bridge is not frozen native evidence");
        var interior = new NativeFixture(data);
        Program.Check(Match(interior, knownEntry: interior.Helper + 4) == null,
            "an interior known entry invalidates the claimed complete extent");
        var badOwner = new NativeFixture(data);
        badOwner.Word(badOwner.Targets["il2cpp_method_get_class"], 0xF9400C00U);
        Program.Check(Match(badOwner) == null, "method owner offset needs its independent API anchor");
        Program.Check(Match(new NativeFixture(data), importName: "memmove") == null,
            "the fake-box copy target cannot be assigned a role by similar code");
        Program.Check(Match(new NativeFixture(data), nullRole: false) == null,
            "the reference-null path must keep a proven no-return NullReferenceException role");

        HashSet<GenericParam>? saved = HirBuilder.OwnParameters;
        try
        {
            var caller = new CallerFixture(contract);
            Program.Check(caller.Try(), "actual metadata ref T with explicit class and interface constraints may bind");
            HEval after = new(new HOpaque("later-observable-effect") { Type = caller.F.Long });
            caller.Body.Blocks[0].Statements.Add(after);
            Program.Check(caller.Body.Blocks is [var block] && block.Scope == 3 &&
                block.Statements is [var before, HEval { Expression: HCall invoke } effect, var later] &&
                ReferenceEquals(before, caller.Before) && ReferenceEquals(later, after) &&
                ReferenceEquals(invoke.Method, caller.F.Invoke) && ReferenceEquals(invoke.Constrained, caller.On) &&
                invoke.Virtual && invoke.This is HDeref { Pointer: HArg { Index: 0 } } &&
                effect.Address == caller.Call.Addr,
                "reference T emits only its constrained call at the existing point and EH scope, with no type test or cctor");

            var classWithConstructor = new CallerFixture(contract);
            classWithConstructor.Parameter.Flags |= GenericParam.DefaultConstructorConstraint;
            Program.Check(classWithConstructor.Try(), "an additional new() constraint does not weaken an explicit class constraint");

            // Keep the original contract abstract while a value type's actual vtable implementation belongs
            // to a derived interface. An extra inherited interface does not turn that owner into the value type.
            foreach (bool inherited in new[] { false, true })
            {
                var valueDefault = new CallerFixture(contract);
                MethodDef implementation = valueDefault.ValueTypeDefaultImplementation(inherited);
                Program.Check(valueDefault.F.Invoke.IsAbstract && implementation.DeclaringType.IsInterface &&
                    !implementation.IsAbstract && !ReferenceEquals(implementation.DeclaringType, valueDefault.F.Pair) &&
                    valueDefault.F.Pair.IsValueType && valueDefault.F.Pair.HasStaticConstructor,
                    "default implementation counterexample keeps an abstract contract and a distinct method owner");
                Program.Check(!valueDefault.Try() && valueDefault.Body.Blocks is [var untouched] &&
                    untouched.Statements is [var prior] && ReferenceEquals(prior, valueDefault.Before),
                    "value T with " + (inherited ? "inherited " : "") +
                    "default interface implementation must retain the native call and initialization choice");
            }

            foreach (var (name, change) in new (string, Action<CallerFixture>)[]
            {
                ("interface-only-unknown-kind", f => f.Parameter.Flags = 0),
                ("value-type-constraint", f => f.Parameter.Flags = GenericParam.NotNullableValueTypeConstraint),
                ("constructor-only-constraint", f => f.Parameter.Flags = GenericParam.DefaultConstructorConstraint),
                ("contradictory-reference-value-constraints", f => f.Parameter.Flags =
                    GenericParam.ReferenceTypeConstraint | GenericParam.NotNullableValueTypeConstraint),
                ("missing-constraint", f => f.Parameter.Constraints = []),
                ("foreign-parameter", f => f.Parameter.OwnerMethod = f.F.Stage),
                ("nonabstract-interface-member", f => f.F.Invoke.Flags &= unchecked((ushort)~MethodDef.Abstract)),
                ("noninterface-owner", f => f.F.Interface.Flags &= ~TypeDef.Interface),
                ("nonvoid-result", f => f.F.Invoke.ReturnType = f.F.Long),
                ("explicit-argument", f => f.F.Invoke.Parameters = [new() { Type = f.F.Long }]),
                ("argument-buffer", f => f.Call.In[4] = f.Constant(1)),
                ("return-buffer", f => f.Call.In[5] = f.Constant(1)),
                ("raw-identity-missing", f => f.Encoded = 0),
                ("descriptor-type-disagrees", f => f.Klass = f.F.Payload.Sig),
                ("metadata-not-byref", f => f.F.Caller.Parameters[0].Type = f.F.Receiver.Sig),
                ("duplicate-register", f =>
                {
                    f.Call.In = f.Call.In.Append(f.Call.In[0]).ToArray();
                    ((CallInfo)f.Call.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 0));
                }),
                ("live-secondary-return", f => f.UseSecondary()),
            })
            {
                var rejected = new CallerFixture(contract); change(rejected);
                Program.Check(!rejected.Try() && rejected.Body.Blocks[0].Statements.Count == 1,
                    "failed caller proof must leave native lowering/effects untouched: " + name);
            }
        }
        finally { HirBuilder.OwnParameters = saved; }
        Console.WriteLine("runtime constrained bridge source cases: " + Program.Checks + " total checks");
    }

    private static Arm64RuntimeConstrainedCallContract.Contract? Match(NativeFixture fixture,
        string importName = "memcpy", bool nullRole = true, ulong knownEntry = 0) =>
        Arm64RuntimeConstrainedCallContract.Match(fixture.Helper,
            new Arm64CompleteHelperBodies(fixture, _ => false, knownEntry == 0 ? [] : [knownEntry]),
            fixture, KlassLayout.For(MetaVersion.V31_1, 8),
            at => at == fixture.Copy ? importName : null, at => nullRole && at == fixture.ThrowNull);

    private sealed class NativeFixture : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal readonly ulong Helper, ThrowNull, Copy;
        internal readonly Dictionary<string, ulong> Targets;
        internal NativeFixture(JsonElement data, ulong delta = 0)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            Helper = data.GetProperty("helper").GetUInt64() + delta;
            ThrowNull = data.GetProperty("throw_null").GetUInt64() + delta;
            Copy = 0x49CF8F0 + delta;
            Targets = data.GetProperty("export_branch_targets").EnumerateObject()
                .ToDictionary(p => p.Name, p => p.Value.GetUInt64() + delta);
            var parts = data.GetProperty("functions").EnumerateArray().ToArray();
            MemoryBase = parts.Min(p => p.GetProperty("address").GetUInt64()) + delta;
            ulong end = parts.Max(p => p.GetProperty("end").GetUInt64()) + delta;
            Memory = new byte[checked((int)(end - MemoryBase))];
            foreach (JsonElement part in parts)
            {
                ulong at = part.GetProperty("address").GetUInt64() + delta;
                byte[] bytes = Convert.FromHexString(part.GetProperty("bytes").GetString()!);
                Program.Check(bytes.Length == part.GetProperty("length").GetInt32() &&
                    Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == part.GetProperty("sha256").GetString(),
                    "native fixture is the frozen complete original function");
                bytes.CopyTo(Memory, checked((int)(at - MemoryBase)));
                FunctionTable.Add(new FunctionRange(at, at + (ulong)bytes.Length, 0));
                Sections.Add(new ImageSection("native", at, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
            }
            foreach (JsonProperty item in data.GetProperty("exports").EnumerateObject())
                Exports[item.Name] = item.Value.GetUInt64() + delta;
        }
        internal uint Word(ulong at) => BinaryPrimitives.ReadUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4));
        internal void Word(ulong at, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4), value);
        internal void Extent(ulong at, int length)
        {
            int index = FunctionTable.FindIndex(r => r.Start == at);
            FunctionTable[index] = FunctionTable[index] with { End = at + (ulong)length };
        }
        internal void MakeWritable(ulong at)
        {
            int index = Sections.FindIndex(s => s.Va == at);
            Sections[index] = Sections[index] with { Flags = SectionFlags.Read | SectionFlags.Write | SectionFlags.Execute };
        }
    }

    private sealed class CallerFixture
    {
        internal readonly Fixture F = new(Result.Void);
        internal readonly GenericParam Parameter;
        internal readonly TypeSig On;
        internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x9000, End = 0x9100 };
        internal readonly Node Call, ParameterNode;
        internal readonly HEval Before;
        internal uint Encoded = 0x60000000;
        internal TypeSig Klass;
        internal HMethod Body = null!;
        private HirBuilder _builder = null!;
        private readonly Block _block = new() { Id = 0, Start = 0x9000, End = 0x9100 };
        private readonly Node _klassNode, _descriptor;
        private readonly Arm64RuntimeConstrainedCallContract.Contract _contract;

        internal CallerFixture(Arm64RuntimeConstrainedCallContract.Contract contract)
        {
            _contract = contract;
            Parameter = new GenericParam { Index = 100, Position = 0, Name = "TState",
                IsMethodParameter = true, OwnerMethod = F.Caller, Flags = GenericParam.ReferenceTypeConstraint,
                Constraints = [F.Interface.Sig] };
            F.Caller.GenericParameters = [Parameter];
            On = F.Model.Sigs.GenericParam(Parameter); Klass = On;
            F.Caller.Parameters = [new() { Position = 0, Name = "state", Type = F.Model.Sigs.ByRef(On) }];
            F.Caller.ReturnType = F.Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            F.Invoke.Parameters = [];
            Function.Blocks.Add(_block);
            ParameterNode = new Node { Id = Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = 0 };
            Function.Params[0] = ParameterNode;
            _klassNode = Add(Op.SlotValue, VT.I64);
            _descriptor = Add(Op.SlotValue, VT.I64);
            Node scratch = Constant(0), noArguments = Constant(0), noReturn = Constant(0);
            Call = Add(Op.Call, VT.None, _klassNode, _descriptor, scratch, ParameterNode, noArguments, noReturn);
            Call.Aux = new CallInfo { Target = contract.Address,
                Slots = Enumerable.Range(0, 6).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            Before = new HEval(new HOpaque("prior-observable-effect") { Type = F.Long });
        }
        internal Node Constant(long value) { Node node = Add(Op.Const, VT.I64); node.Imm = value; return node; }
        private Node Add(Op operation, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(operation, type, _block, inputs);
            node.Addr = 0x9000 + (ulong)_block.Nodes.Count * 4;
            _block.Nodes.Add(node); return node;
        }
        internal void UseSecondary()
        {
            Node projection = Add(Op.Proj, VT.I64, Call); projection.Imm = CallResult.IntReturn2;
            Add(Op.Return, VT.None, projection);
        }
        internal bool Try()
        {
            HirBuilder.OwnParameters = [Parameter];
            var analysis = new ProgramAnalysis(F.Model, new RuntimeHelpers());
            _builder = new HirBuilder(analysis, new LiftedMethod
            {
                Method = F.Caller, Function = Function, Abi = analysis.Abi.For(F.Caller, [], []),
                Normalization = new NormalizeResult(),
            });
            // This fixture invokes one emitter without Build(). Mirror its position setup from the current
            // graph on every attempt, including projections and other nodes inserted by negative cases.
            var positions = (Dictionary<Node, int>)typeof(HirBuilder).GetField("_position", Private)!.GetValue(_builder)!;
            foreach (Block nativeBlock in Function.Blocks)
                for (int i = 0; i < nativeBlock.Nodes.Count; i++) positions[nativeBlock.Nodes[i]] = i;
            typeof(HirBuilder).GetMethod("BindParameters", Private)!.Invoke(_builder, []);
            var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Private)!.GetValue(_builder)!;
            semantics[_klassNode] = new SKlass(Klass);
            semantics[_descriptor] = new SConstrained(On, new MethodInst { SpecIndex = -1, Method = F.Invoke }, Encoded);
            Body = (HMethod)typeof(HirBuilder).GetField("_h", Private)!.GetValue(_builder)!;
            var block = new HBlock { Id = 0, Scope = 3, Statements = [Before] };
            Body.Blocks.Add(block);
            typeof(HirBuilder).GetField("_cur", Private)!.SetValue(_builder, block);
            return (bool)typeof(HirBuilder).GetMethod("TryEmitConstrainedInterfaceVoidCall", Private)!
                .Invoke(_builder, [Call, false, _contract])!;
        }
        internal MethodDef ValueTypeDefaultImplementation(bool inherited)
        {
            Parameter.Flags = GenericParam.NotNullableValueTypeConstraint;
            TypeDef Interface(string name, TypeSig parent)
            {
                var type = new TypeDef { Index = F.Model.Types.Length, Assembly = F.Interface.Assembly,
                    Namespace = "Fixture", Name = name, Flags = 1 | TypeDef.Interface | TypeDef.Abstract,
                    Interfaces = [parent] };
                type.Sig = F.Model.Sigs.TypeDef(type);
                F.Model.Types = F.Model.Types.Append(type).ToArray();
                type.Assembly.Types.Add(type);
                return type;
            }
            TypeDef owner = Interface("IDerivedDefault", F.Interface.Sig);
            var implementation = new MethodDef
            {
                Index = F.Model.Methods.Length, DeclaringType = owner, Name = "ITypedReceiver.Invoke",
                Flags = 1 | MethodDef.Virtual | MethodDef.Final, Slot = 0, ReturnType = F.Invoke.ReturnType,
            };
            owner.Methods = [implementation];
            F.Model.Methods = F.Model.Methods.Append(implementation).ToArray();
            uint encoded = ((uint)UsageKind.MethodDef << 29) | ((uint)implementation.Index << 1);
            owner.InterfaceOffsets = [(F.Interface.Sig, 0)];
            owner.VTable = [encoded];
            TypeDef implemented = inherited ? Interface("IInheritedDefault", owner.Sig) : owner;
            if (inherited)
            {
                implemented.InterfaceOffsets = [(F.Interface.Sig, 0), (owner.Sig, 0)];
                implemented.VTable = [encoded];
            }
            F.Pair.Interfaces = [implemented.Sig];
            F.Pair.InterfaceOffsets = [(F.Interface.Sig, 0), (owner.Sig, 0)];
            F.Pair.VTable = [encoded];
            F.Pair.HasStaticConstructor = true;
            F.Pair.Flags |= TypeDef.BeforeFieldInit;
            return implementation;
        }
    }
}
