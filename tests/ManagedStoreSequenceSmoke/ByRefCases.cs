using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ByRefCases
{
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static void Check(bool value, string message)
    { if (!value) throw new InvalidOperationException(message); _checks++; }

    internal static void Run()
    {
        CheckNative();
        ProofFixture Make(string kind = "object", bool local = false)
        {
            var f = new ProofFixture(1);
            TypeSig element = kind switch
            {
                "string" => f.Sigs.Primitive(Il2CppTypeEnum.String),
                "array" => f.Sigs.SzArray(f.Sigs.Primitive(Il2CppTypeEnum.I4)),
                "class" => f.Owner.Sig,
                _ => f.Object,
            };
            TypeSig byref = f.Sigs.ByRef(element);
            HExpr pointer = local ? new HLocal(new HVar { Type = byref }) { Type = byref }
                : new HArg(0) { Type = byref };
            f.Stores[0].In[0] = f.Base; f.Call.In[0] = f.Base;
            f.Assignments[0].Target = new HDeref(pointer) { Type = element };
            f.Assignments[0].Value = new HArg(1) { Type = element };
            f.Rebuild(); return f;
        }
        void Accept(string name, ProofFixture f)
        {
            HStmt[] statements = f.Hir.Statements.ToArray(); Node[] nodes = f.Block.Nodes.ToArray();
            Check(f.Match(), name);
            Check(statements.SequenceEqual(f.Hir.Statements) && nodes.SequenceEqual(f.Block.Nodes),
                name + ": proof preserves the retained store and value producer");
            _positive++;
        }
        void Reject(string name, Action<ProofFixture> change)
        {
            var f = Make(); change(f); Check(!f.Match(), name); _negative++;
        }
        foreach (string kind in new[] { "object", "string", "array", "class" })
            Accept("exact managed byref " + kind, Make(kind));
        Accept("exact byref local", Make("string", local: true));
        var clear = Make("string"); clear.Assignments[0].Value = new HConst(null, clear.Sigs.Primitive(Il2CppTypeEnum.String));
        clear.Stores[0].In[1] = new Node { Op = Op.Const, Type = VT.I64, Imm = 0 }; clear.Rebuild();
        Accept("retained null reference store", clear);
        var producer = Make(); producer.Assignments[0].Value = new HCall { Type = producer.Object };
        producer.Rebuild(); Accept("existing value producer remains evaluated once", producer);
        var tail = Make(); tail.Call.Op = Op.TailCall; Accept("void tail after exact slot", tail);
        var nonvoid = Make(); nonvoid.ManagedVoid = false; Accept("normal helper inside nonvoid method", nonvoid);

        void Pointer(ProofFixture f, HExpr pointer)
        { ((HDeref)f.Assignments[0].Target).Pointer = pointer; f.Rebuild(); }
        Reject("native PointerSig is not managed byref", f => Pointer(f, new HArg(0) { Type = f.Sigs.Pointer(f.Object) }));
        Reject("untyped native integer is not byref", f => Pointer(f, new HArg(0)));
        Reject("integer argument annotation is not byref", f => Pointer(f, new HArg(0) { Type = f.Sigs.Primitive(Il2CppTypeEnum.I8) }));
        Reject("coerced local cannot hide native pointer", f => Pointer(f,
            new HLocal(new HVar { Type = f.Sigs.Pointer(f.Object) }) { Type = f.Sigs.ByRef(f.Object) }));
        Reject("coerced local cannot hide integer", f => Pointer(f,
            new HLocal(new HVar { Type = f.Sigs.Primitive(Il2CppTypeEnum.I8) }) { Type = f.Sigs.ByRef(f.Object) }));
        Reject("pointee annotation must equal exact element", f => Pointer(f,
            new HArg(0) { Type = f.Sigs.ByRef(f.Sigs.Primitive(Il2CppTypeEnum.String)) }));
        Reject("byref struct remains unproved", f =>
        {
            f.Owner.IsValueType = true; f.Assignments[0].Target.Type = f.Owner.Sig;
            Pointer(f, new HArg(0) { Type = f.Sigs.ByRef(f.Owner.Sig) });
        });
        Reject("byref scalar remains unproved", f =>
        {
            TypeSig scalar = f.Sigs.Primitive(Il2CppTypeEnum.I8); f.Assignments[0].Target.Type = scalar;
            Pointer(f, new HArg(0) { Type = f.Sigs.ByRef(scalar) });
        });
        Reject("unresolved generic element remains unproved", f =>
        {
            TypeSig generic = new GenericParamSig(new GenericParam { Name = "T", Position = 0 });
            f.Assignments[0].Target.Type = generic; Pointer(f, new HArg(0) { Type = f.Sigs.ByRef(generic) });
        });
        Reject("effectful pointer expression remains unproved", f => Pointer(f, new HCall { Type = f.Sigs.ByRef(f.Object) }));
        Reject("opaque typed pointer remains unproved", f => Pointer(f, new HOpaque("unknown") { Type = f.Sigs.ByRef(f.Object) }));
        Reject("address-of expression is outside this exact argument/local rule", f =>
            Pointer(f, new HAddressOf(new HArg(1) { Type = f.Object }) { Type = f.Sigs.ByRef(f.Object) }));
        Reject("pointer object replaced after witness", f =>
            ((HDeref)f.Assignments[0].Target).Pointer = new HArg(2) { Type = f.Sigs.ByRef(f.Object) });
        Reject("narrow native destination", f => { f.Base.Type = VT.I32; f.Rebuild(); });
        Reject("native destination narrowed after witness", f => f.Base.Type = VT.I32);
        Reject("narrow native store", f => { f.Stores[0].In[1].Type = VT.I32; f.Rebuild(); });
        Reject("different SSA destination", f => f.Call.In[0] = new Node { Op = Op.Param, Type = VT.I64 });
        Reject("adjacent slot is not the stored byref", f => f.Call.In[0] = new Node { Op = Op.Add, Type = VT.I64,
            In = [f.Base, new Node { Op = Op.Const, Type = VT.I64, Imm = 8 }] });
        Reject("store destination rewritten after witness", f =>
        {
            var other = new Node { Op = Op.Param, Type = VT.I64 };
            f.Stores[0].In[0] = other; f.Call.In[0] = other;
        });
        Reject("store moved to another block", f => f.Stores[0].Block = new Block());
        Reject("dead store", f => f.Stores[0].Dead = true);
        Reject("native store annotated with unknown semantics", f => f.Stores[0].Aux = new object());
        Reject("retained assignment identity changed", f =>
            f.Hir.Statements[0] = new HAssign(f.Assignments[0].Target, f.Assignments[0].Value));
        Reject("extra managed effect", f => f.Hir.Statements.Add(new HEval(new HOpaque("effect"))));
        foreach (Op op in new[] { Op.Load, Op.Store, Op.Call, Op.Jump })
            Reject("intervening native effect " + op, f =>
            {
                var effect = new Node { Op = op, Block = f.Block, Type = VT.I64, In = [f.Base, f.Stores[0].In[1]],
                    Aux = op == Op.Call ? new CallInfo { Target = 0x9000 } : null };
                f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Call), effect);
            });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("live physical result " + lane, f => f.Projection(lane));
        Reject("nonvoid tail", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        Reject("wrong ABI argument slot", f => ((CallInfo)f.Call.Aux!).Slots[0] = new(ArgSlotKind.Stack, 0));
        Reject("indirect helper call", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("unknown intrinsic helper", f => ((CallInfo)f.Call.Aux!).Intrinsic = "unknown");
        Reject("no-return helper", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        var crossed = new ProofFixture(2);
        crossed.Assignments[0].Target = new HDeref(new HArg(0) { Type = crossed.Sigs.ByRef(crossed.Object) }) { Type = crossed.Object };
        crossed.Rebuild();
        Check(!crossed.Match(), "no byref witness across another slot store"); _negative++;
        var laterByref = new ProofFixture(2);
        laterByref.Assignments[1].Target = new HDeref(new HArg(2) { Type = laterByref.Sigs.ByRef(laterByref.Object) }) { Type = laterByref.Object };
        laterByref.Rebuild();
        Check(!laterByref.Match(), "no search through later potentially aliasing byref"); _negative++;

        foreach (var spec in new[]
        {
            (Name: "Object", Kind: "object", Clear: false, Tail: false, Boolean: false),
            (Name: "String", Kind: "string", Clear: false, Tail: false, Boolean: false),
            (Name: "Array", Kind: "array", Clear: false, Tail: false, Boolean: false),
            (Name: "NullString2005Suffix", Kind: "string", Clear: true, Tail: false, Boolean: true),
            (Name: "VoidTail", Kind: "string", Clear: false, Tail: true, Boolean: false),
        })
        {
            var fixture = new ByRefHirFixture(spec.Kind, spec.Clear, spec.Tail, spec.Boolean);
            HMethod method = fixture.Build(); _graphs++;
            Check(method.Problems.Count == 0, spec.Name + " HirBuilder: " + string.Join("; ", method.Problems));
            Check(method.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Count(a => a.Target is HDeref) == 1,
                spec.Name + " retains one typed byref store");
            _runtime += RunEmitted(spec.Name, fixture, method);
        }
        foreach (string interruption in new[] { "read", "call", "raw-pointer", "scalar", "narrow", "unproved-helper" })
        {
            HMethod method = new ByRefHirFixture("object", interruption: interruption).Build(); _graphs++;
            Check(method.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "HirBuilder keeps barrier for " + interruption);
        }
        Console.WriteLine($"MANAGED_BYREF_STORE_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime}");
    }

    private static void CheckNative()
    {
        using var json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-byref-callers.json")));
        Check(json.RootElement.GetProperty("source_native_sha256").GetString() ==
            "c14148fa2bca4e8d09d0f5422db1b288fdcdaab8bf98f12a59988bf1e8da00f6", "frozen native input");
        foreach (JsonElement c in json.RootElement.GetProperty("candidates").EnumerateArray())
        {
            byte[] bytes = Convert.FromHexString(c.GetProperty("bytes").GetString()!);
            ulong start = c.GetProperty("start").GetUInt64();
            Check(bytes.Length == c.GetProperty("length").GetInt32() &&
                Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == c.GetProperty("sha256").GetString(), "complete native range");
            A64Instruction At(int offset) => A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(offset)), start + (ulong)offset);
            string token = c.GetProperty("identity").GetString()!;
            if (token == "Assembly-CSharp:0x06002005")
                Check(bytes.Length == 32 && At(4).Word == 0xAA0203E0 &&
                    At(12) is { Op: A64Op.Str, Size: 8, Rd: 31, Rn: 2, Imm: 0, Mode: A64Mode.Offset } &&
                    At(16) is { Op: A64Op.Bl, Target: HirFixture.Barrier } && At(20).Word == 0x2A1F03E0,
                    "2005 String& x2: full-width null store, same pointer in x0, helper, false return");
            else if (token == "Assembly-CSharp:0x060011A6")
                Check(At(0x4C).Word == 0xAA1303E0 &&
                    At(0x54) is { Op: A64Op.Str, Size: 8, Rd: 31, Rn: 19, Imm: 0, Mode: A64Mode.Offset } &&
                    At(0x58) is { Op: A64Op.Bl, Target: HirFixture.Barrier } &&
                    At(0x74) is { Op: A64Op.Str, Size: 8, Rn: 19, Imm: 0, Mode: A64Mode.Offset } &&
                    At(0x78) is { Op: A64Op.Ldr, Size: 8, Rd: 1, Rn: 8, Imm: 0, Mode: A64Mode.Offset } &&
                    At(0x7C) is { Op: A64Op.Bl, Target: HirFixture.Barrier },
                    "11A6 null path direct; second path retains real intervening load boundary");
            else throw new InvalidOperationException("unexpected native byref fixture");
        }
        Check(json.RootElement.GetProperty("candidates").GetArrayLength() == 2, "two reviewed String& native candidates only");
    }

    private static int RunEmitted(string name, ByRefHirFixture fixture, HMethod method)
    {
        string assemblyName = "ByRefStore_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(assemblyName, new Version(1, 0)), assemblyName, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var owner = new TypeDefinition("ByRefFixture", "Owner", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object); module.Types.Add(owner);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            fixture.Boolean ? module.TypeSystem.Boolean : module.TypeSystem.Void); owner.Methods.Add(run);
        TypeReference element = module.ImportReference(fixture.RuntimeType);
        run.Parameters.Add(new ParameterDefinition("destination", Mono.Cecil.ParameterAttributes.None, new ByReferenceType(element)));
        run.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, element));
        var emitter = new AssemblyEmitter(fixture.Model);
        ((Dictionary<Rewind.Model.TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!).Add(fixture.Owner, owner);
        ((Dictionary<Rewind.Model.MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, method);
        Check(error == null, name + " BodyEmitter: " + error);
        Check(run.Body.Instructions.Count(i => i.OpCode.Code is Code.Stobj or Code.Stind_Ref) == 1, name + " retains one managed IL store");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"), name + " has no opaque marker");
        using var stream = new MemoryStream(); assembly.Write(stream);
        MethodInfo invoke = System.Reflection.Assembly.Load(stream.ToArray()).GetType("ByRefFixture.Owner", true)!.GetMethod("Run")!;
        object Value(int n) => fixture.RuntimeType == typeof(string) ? new string((char)('a' + n), 3)
            : fixture.RuntimeType == typeof(object[]) ? new object[] { n } : new object();
        foreach (bool nullValue in new[] { false, true })
        {
            object? value = nullValue ? null : Value(1);
            object?[] args = [Value(0), value]; object? result = invoke.Invoke(null, args);
            Check(ReferenceEquals(args[0], fixture.Clear ? null : value), name + " CLR preserves exact reference/null through byref");
            if (fixture.Boolean) Check(result is false, name + " CLR preserves false return");
        }
        return 2;
    }
}

// These isolated suffix graphs use explicit fixture metadata and do not load or execute the game.
internal sealed class ByRefHirFixture
{
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly Rewind.Model.TypeDef Owner;
    internal readonly Rewind.Model.MethodDef Caller;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
    internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x2000 };
    internal readonly Type RuntimeType;
    internal readonly bool Clear, Boolean;

    internal ByRefHirFixture(string kind, bool clear = false, bool tail = false, bool boolean = false, string interruption = "")
    {
        Model = EmptyModel(); Clear = clear; Boolean = boolean;
        TypeSig element = kind == "string" ? Model.Sigs.Primitive(Il2CppTypeEnum.String)
            : kind == "array" ? Model.Sigs.SzArray(Model.Sigs.Primitive(Il2CppTypeEnum.Object))
            : Model.Sigs.Primitive(Il2CppTypeEnum.Object);
        RuntimeType = kind == "string" ? typeof(string) : kind == "array" ? typeof(object[]) : typeof(object);
        if (interruption == "scalar") element = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig destination = interruption == "raw-pointer" ? Model.Sigs.Pointer(element) : Model.Sigs.ByRef(element);
        Owner = new Rewind.Model.TypeDef { Index = 1, Namespace = "ByRefFixture", Name = "Owner", Flags = 1,
            Assembly = new AssemblyModel { Name = "ByRefStoreFixture" } };
        Owner.Sig = Model.Sigs.TypeDef(Owner);
        Caller = new Rewind.Model.MethodDef { Index = 1, Name = "Run", DeclaringType = Owner, Flags = Rewind.Model.MethodDef.Static | 6,
            ReturnType = Model.Sigs.Primitive(boolean ? Il2CppTypeEnum.Boolean : Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Name = "destination", Type = destination },
                new ParamDef { Position = 1, Name = "value", Type = element }] };
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing B3 mark-only proof")
            { ManagedStoreBarrierOnly = interruption != "unproved-helper", Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Model, helpers); Function.Blocks.Add(Block);
        Node pointer = Param(0, VT.I64), value = Param(1, interruption == "scalar" ? VT.I32 : VT.I64);
        if (clear) { value = Add(Op.Const, VT.I64); value.Imm = 0; }
        if (interruption == "narrow") value = Add(Op.Const, VT.I32);
        Add(Op.Store, VT.None, pointer, value);
        if (interruption == "read") Add(Op.Load, VT.I64, pointer);
        if (interruption == "call") Add(Op.Call, VT.None).Aux = new CallInfo { Target = 0x9000 };
        Add(tail ? Op.TailCall : Op.Call, VT.None, pointer).Aux =
            new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        if (!tail)
        {
            if (boolean) { Node zero = Add(Op.Const, VT.I32); zero.Imm = 0; Add(Op.Return, VT.None, zero); }
            else Add(Op.Return, VT.None);
        }
    }

    private Node Param(int register, VT type)
    { Node n = Function.NewNode(Op.Param, type, null); n.Imm = register; Function.Params[register] = n; return n; }
    private Node Add(Op op, VT type, params Node[] input)
    { Node n = Function.NewNode(op, type, Block, input); n.Addr = 0x1000 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(n); return n; }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
    private static Il2CppModel EmptyModel()
    {
        var image = new EmptyImage();
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        var metadata = typeof(MetadataFile).GetConstructor(flags, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(flags, null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
    }
    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
