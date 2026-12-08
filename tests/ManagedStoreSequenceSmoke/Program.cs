using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class Program
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _proofPositive, _proofNegative, _graphs, _runtime;
    internal static void Check(bool condition, string label)
    { if (!condition) throw new InvalidOperationException(label); _checks++; }

    private static void Main(string[] args)
    {
        if (args.SequenceEqual(new[] { "--v20-incoming-block-assignment-only" })) { IncomingBlockAssignmentCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v20-string-frame-production-only" })) { StringLiteralFrameCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-marker-phi-use-closure-only" })) { JoinMarkerPhiCases.RunUseClosure(); return; }
        if (args.SequenceEqual(new[] { "--v17-paired-this-field-only" })) { PairedReturnThisFieldCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-joined-marker-phi-only" })) { JoinMarkerPhiCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-joined-path-stores-only" })) { JoinPathStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v15-call-field-getter-only" })) { CallFieldGetterV15Cases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v15-central-store-wrapper" }))
        {
            TypedStoreBarrierV15Cases.Run();
            ManagedValueWrapperV15Cases.Run();
            CallFieldGetterV15Cases.Run();
            return;
        }
        if (args.SequenceEqual(new[] { "--v15-typed-store-barriers-only" })) { TypedStoreBarrierV15Cases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v15-public-read-boundary-only" })) { ManagedValueReadBoundaryV15Cases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-public-read-route-only" })) { PairEntryValuesCases.Run(); ManagedValueReadRouteV17Cases.Run(); PublicReadClassInitializationCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v15-managed-value-wrapper-only" })) { ManagedValueWrapperV15Cases.Run(); CallFieldGetterV15Cases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v14-incoming-reference-static-only" })) { IncomingReferenceStaticStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v14-boolean-sibling-store-only" })) { BooleanSiblingStoreCases.Run(); ParametricReferenceStoreCases.Run(); ClosedSiblingStoreCases.Run(); ScalarSiblingStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v14-object-aggregate-store-only" })) { ObjectAggregateStoreCases.Run(); IncomingObjectAggregateStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v18-incoming-object-aggregate-only" })) { IncomingObjectAggregateStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v14-array-aggregate-store-only" })) { ArrayAggregateStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-select-string-source-only" })) { SelectStringSourceCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v12-zero-tail-store-only" })) { ZeroTailStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v11-closed-siblings-only" })) { ClosedSiblingStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v11-allocated-reference-only" })) { AllocatedReferenceStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v11-metadata-static-only" })) { MetadataStaticStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v11-parametric-reference-only" })) { ParametricReferenceStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b19-retained-reference-store-only" })) { RetainedReferenceStoreCases.Run(); FrameLocalReferenceStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-frame-local-reference-only" })) { FrameLocalReferenceStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b18-snapshot-aggregate-only" })) { SnapshotAggregateWitnessCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b18-paired-return-store-only" })) { PairedReturnStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b15-value-only" })) { ClosedAggregateCopyCases.Run(); ClosedFieldStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b15-closed-field-store-only" })) { ClosedFieldStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b15-closed-aggregate-copy-only" })) { ClosedAggregateCopyCases.Run(); StackWholeCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-aggregate-reference-lane-only" })) { AggregateReferenceLaneCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-frame-reference-copy-only" })) { FrameReferenceCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-frame-call-tail-only" })) { FrameCallTailCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-join-phi-fallthrough-only" })) { JoinPhiFallthroughCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-join-protected-phi-only" })) { JoinProtectedPhiCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-class-copy-identity-only" })) { ClassClosedAggregateCopyCases.RunIdentity(); return; }
        if (args.SequenceEqual(new[] { "--v17-class-copy-wiring-only" })) { ClassClosedAggregateCopyCases.RunWiring(); return; }
        if (args.SequenceEqual(new[] { "--v17-class-closed-copy-only" })) { ClassClosedAggregateCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-join-value-this-only" })) { JoinValueThisCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v17-join-reference-local-owner-only" })) { JoinReferenceLocalOwnerCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-join-reference-store-only" })) { JoinReferenceStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-join-fallthrough-store-only" })) { JoinFallthroughStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-join-byref-store-only" })) { JoinByRefStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-join-reference-phi-only" })) { JoinReferencePhiCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-frame-single-reference-copy-only" })) { FrameSingleReferenceCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-single-register-aggregate-store-only" })) { SingleRegisterAggregateStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-frame-reference-zero-only" })) { FrameReferenceZeroCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-source-cast-reference-only" })) { SourceCastReferenceStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-register-aggregate-copy-only" })) { RegisterAggregateCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-frame-single-copy-only" })) { FrameSingleCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-opaque-pointer-layout-only" })) { OpaquePointerLayoutCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-scalar-sibling-only" })) { ScalarSiblingStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-array-receiver-entry-only" })) { ArrayReceiverEntryCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-array-receiver-store-only" })) { ArrayReceiverStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-incoming-aggregate-copy-only" })) { IncomingAggregateCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--v13-stack-whole-copy-only" })) { StackWholeCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b14-single-reference-store-only" })) { SingleReferenceStoreCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b13-aggregate-copy-only" })) { AggregateCopyCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b12-stack-consumer-only" })) { StackValueCases.RunConsumerOnly(); return; }
        if (args.SequenceEqual(new[] { "--b12-static-only" })) { StaticReloadCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b12-wb-only" })) { StackValueCases.Run(); StaticReloadCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--b11-only" })) { ByRefCases.Run(); ValueOwnerCases.Run(); return; }
        if (args.SequenceEqual(new[] { "--byref-only" })) { ByRefCases.Run(); return; }
        if (args.Length != 0) throw new ArgumentException("Expected --v13-stack-whole-copy-only, --v13-frame-local-reference-only, --v12-zero-tail-store-only, --v11-closed-siblings-only, --v11-allocated-reference-only, --v11-metadata-static-only, --v11-parametric-reference-only, --b19-retained-reference-store-only, --b18-snapshot-aggregate-only, --b18-paired-return-store-only, --b15-value-only, --b15-closed-field-store-only, --b15-closed-aggregate-copy-only, --b14-single-reference-store-only, --b13-aggregate-copy-only, --b12-stack-consumer-only, --b12-static-only, --b12-wb-only, --b11-only, --byref-only or no arguments");
        ManagedValueWrapperV15Cases.Run(); CallFieldGetterV15Cases.Run();
        ManagedValueReadBoundaryV15Cases.Run();
        using var json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-callers.json")));
        JsonElement native = json.RootElement.GetProperty("candidate");
        byte[] bytes = Convert.FromHexString(native.GetProperty("bytes").GetString()!);
        ulong start = native.GetProperty("start").GetUInt64();
        Check(bytes.Length == 96 && Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() ==
            native.GetProperty("sha256").GetString(), "frozen complete ReleaseLevelConfig native range");
        A64Instruction Decode(int at) => A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(at)), start + (ulong)at);
        Check(Decode(0x40) is { Op: A64Op.Str, Rd: 31, Rn: 19, Size: 8, Imm: 64, Mode: A64Mode.Offset } &&
              Decode(0x44) is { Op: A64Op.Str, Rd: 31, Rn: 19, Size: 8, Imm: 56, Mode: A64Mode.PreIndex } &&
              Decode(0x48) is { Op: A64Op.Str, Rd: 31, Rn: 19, Size: 8, Imm: 16, Mode: A64Mode.Offset },
            "native three stores use original owner offsets 64, 56, 72");
        Check(Decode(0x5C) is { Op: A64Op.B, Target: HirFixture.Barrier },
            "60010BE width-only evidence: actual struct metadata prevents treating all three stores as references");

        CheckActualScalarNative(json.RootElement.GetProperty("actual_scalar_candidates"));

        void Accept(string name, ProofFixture f)
        {
            HStmt[] statements = f.Hir.Statements.ToArray(); Node[] nodes = f.Block.Nodes.ToArray();
            Check(f.Match(), name); Check(statements.SequenceEqual(f.Hir.Statements) && nodes.SequenceEqual(f.Block.Nodes), name + " does not mutate code");
            _proofPositive++;
        }
        void Reject(string name, Action<ProofFixture> change, int count = 2, int target = 0)
        {
            var f = new ProofFixture(count, target); change(f); Check(!f.Match(), name); _proofNegative++;
        }
        Accept("one last-store witness retains previous behavior", new ProofFixture(1));
        Accept("older reference slot across one typed reference write", new ProofFixture(2));
        Accept("middle reference slot across one later write", new ProofFixture(3, 1));
        Accept("first reference slot across 31 later writes", new ProofFixture(32));
        Accept("33 stores still allow the last-store path", new ProofFixture(33, 32));
        Accept("void tail with two stores", new ProofFixture(2, tail: true));
        Reject("33-store search stops at bound", _ => { }, 33);
        Reject("unrelated slot remains open", _ => { }, 2, 8);
        Reject("same displacement on a different SSA base", f => f.Call.In[0] = new Node { Op = Op.Add, Type = VT.I64,
            In = [new Node { Op = Op.Param, Type = VT.I64 }, f.Stores[0].In[0].In[1]] });
        Reject("original store removed", f => f.Block.Nodes.Remove(f.Stores[0]));
        Reject("intervening store removed", f => f.Block.Nodes.Remove(f.Stores[1]));
        Reject("original store dead", f => f.Stores[0].Dead = true);
        Reject("intervening store dead", f => f.Stores[1].Dead = true);
        Reject("original assignment removed", f => f.Hir.Statements.RemoveAt(0));
        Reject("intervening assignment removed", f => f.Hir.Statements.RemoveAt(1));
        Reject("original assignment replaced", f => f.Hir.Statements[0] = new HAssign(f.Assignments[0].Target, f.Assignments[0].Value));
        Reject("intervening assignment value changed", f => f.Assignments[1].Value = new HConst(null, f.Object));
        Reject("intervening assignment target changed", f => f.Assignments[1].Target = new HArg(7) { Type = f.Object });
        Reject("HIR order changed", f => f.Hir.Statements.Reverse());
        Reject("native order changed", f => (f.Block.Nodes[0], f.Block.Nodes[1]) = (f.Block.Nodes[1], f.Block.Nodes[0]));
        Reject("different basic block", f => f.Stores[0].Block = new Block());
        Reject("native destination rewritten", f => f.Stores[0].In[0] = new Node { Op = Op.Param, Type = VT.I64 });
        Reject("native source rewritten", f => f.Stores[1].In[1] = new Node { Op = Op.Param, Type = VT.I64 });
        Reject("native reference width narrowed", f => f.Stores[1].In[1].Type = VT.I32);
        Reject("annotated/unknown store semantics", f => f.Stores[1].Aux = new object());
        Reject("unrecorded native store", f => f.Insert(new Node { Op = Op.Store, In = f.Stores[1].In }));
        Reject("native read", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.Stores[0].In[0]] }));
        Reject("unknown native call", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x9000 } }));
        Reject("another barrier remains an intervening effect", f => f.Insert(new Node { Op = Op.Call,
            In = [f.Stores[0].In[0]], Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } }));
        Reject("atomic/volatile intrinsic", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Intrinsic = "atomic" } }));
        Reject("control-flow terminator", f => f.Insert(new Node { Op = Op.Jump }));
        Reject("unrecorded HIR effect", f => f.Hir.Statements.Insert(1, new HEval(new HOpaque("unknown"))));
        Reject("typed opaque source is not a complete intervening write", f =>
        { f.Assignments[1].Value = new HOpaque("unknown") { Type = f.Object }; f.Rebuild(); });
        Reject("call expression is not a stable intervening reference", f =>
        { f.Assignments[1].Value = new HCall { Type = f.Object }; f.Rebuild(); });
        Reject("false reference annotation on scalar local", f =>
        { f.Assignments[1].Value = new HLocal(new HVar { Type = f.Sigs.Primitive(Il2CppTypeEnum.I8) }) { Type = f.Object }; f.Rebuild(); });
        Reject("incompatible later reference value", f =>
        { f.Assignments[1].Value = new HArg(1) { Type = f.Sigs.Primitive(Il2CppTypeEnum.String) }; f.Rebuild(); });
        Reject("incompatible original reference value on crossing path", f =>
        { f.Assignments[0].Value = new HArg(1) { Type = f.Sigs.Primitive(Il2CppTypeEnum.String) }; f.Rebuild(); });
        Reject("unproved later field receiver", f =>
        { ((HField)f.Assignments[1].Target).Object = new HArg(0) { Type = f.Object }; f.Rebuild(); });
        Reject("unproved original field receiver on crossing path", f =>
        { ((HField)f.Assignments[0].Target).Object = new HArg(0) { Type = f.Object }; f.Rebuild(); });
        Reject("mismatched declaring type annotation", f =>
        { ((HField)f.Assignments[1].Target).DeclaringType = f.Object; f.Rebuild(); });
        Reject("scalar store interrupts the witness chain", f =>
        { ((HField)f.Assignments[1].Target).Field.Type = f.Sigs.Primitive(Il2CppTypeEnum.I8); f.Rebuild(); });
        Reject("raw-pointer destination interrupts the witness chain", f =>
        { f.Assignments[1].Target = new HDeref(new HArg(3)) { Type = f.Object }; f.Rebuild(); });
        Reject("non-void tail", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("live physical lane " + lane, f => f.Projection(lane));
        Reject("indirect helper call", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("no-return helper call", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        Reject("wrong ABI argument", f => ((CallInfo)f.Call.Aux!).Slots[0] = new(ArgSlotKind.Stack, 0));

        ProofFixture Mixed(long native, int managed, int count = 2)
        {
            var f = new ProofFixture(count);
            for (int i = 1; i < count; i++) f.Scalar(i, native, managed);
            f.Rebuild(); return f;
        }
        foreach (var (name, nativeBits, managed) in new (string, long, int)[]
        {
            ("zero", 0, 0), ("minus one signed", -1, -1), ("minus one zero extended", uint.MaxValue, -1),
            ("positive maximum", int.MaxValue, int.MaxValue), ("negative minimum signed", int.MinValue, int.MinValue),
            ("negative minimum zero extended", 0x80000000L, int.MinValue)
        }) Accept("exact Int32 intermediate " + name, Mixed(nativeBits, managed));
        Accept("32-store mixed budget", Mixed(0, 0, 32));
        Check(!Mixed(0, 0, 33).Match(), "33-store mixed chain exceeds search budget");
        var singleScalar = new ProofFixture(1); singleScalar.Scalar(0, 0, 0); singleScalar.Rebuild();
        Check(singleScalar.Witness == null && ManagedStoreBarrierProof.Record(singleScalar.Stores[0], singleScalar.Assignments[0]) == null,
            "scalar cannot start RecordSequence or change the reference-only Record API");
        void RejectMixed(string name, Action<ProofFixture> change)
        {
            ProofFixture f = Mixed(-1, -1); change(f); f.Rebuild();
            Check(!f.Match(), name); _proofNegative++;
        }
        RejectMixed("barrier cannot target a scalar field", f => f.Call.In[0] = f.Stores[1].In[0]);
        RejectMixed("Int32 bit mismatch", f => ((HConst)f.Assignments[1].Value).Value = 0);
        RejectMixed("positive boundary cannot alias negative boundary", f => f.Scalar(1, int.MaxValue, int.MinValue));
        RejectMixed("out-of-width high bits are not a 32-bit constant", f => f.Stores[1].In[1].Imm = 0x1FFFFFFFFL);
        RejectMixed("below signed 32-bit minimum", f => f.Stores[1].In[1].Imm = (long)int.MinValue - 1);
        RejectMixed("64-bit store cannot stand for Int32", f => f.Stores[1].In[1].Type = VT.I64);
        RejectMixed("16-bit store cannot stand for Int32", f => f.Stores[1].In[1].Type = VT.I16);
        RejectMixed("32-bit parameter is not a constant", f => f.Stores[1].In[1].Op = Op.Param);
        RejectMixed("dead scalar constant", f => f.Stores[1].In[1].Dead = true);
        RejectMixed("UInt32 boxed value is not Int32", f => ((HConst)f.Assignments[1].Value).Value = uint.MaxValue);
        RejectMixed("Int64 boxed value is not Int32", f => ((HConst)f.Assignments[1].Value).Value = -1L);
        RejectMixed("scalar expression is not an exact constant", f =>
            f.Assignments[1].Value = new HBinary(HBinaryOp.Add, new HConst(-2, f.Sigs.Primitive(Il2CppTypeEnum.I4)),
                new HConst(1, f.Sigs.Primitive(Il2CppTypeEnum.I4))) { Type = f.Sigs.Primitive(Il2CppTypeEnum.I4) });
        RejectMixed("scalar target annotation must remain Int32", f => f.Assignments[1].Target.Type = f.Object);
        RejectMixed("scalar value annotation must remain Int32", f => f.Assignments[1].Value.Type = f.Object);
        RejectMixed("real field type must remain Int32", f =>
            ((HField)f.Assignments[1].Target).Field.Type = f.Sigs.Primitive(Il2CppTypeEnum.R4));
        RejectMixed("struct field cannot masquerade as Int32", f =>
        {
            var structure = new Rewind.Model.TypeDef { Index = 71, Name = "Pair", IsValueType = true, Assembly = f.Owner.Assembly };
            structure.Sig = f.Sigs.TypeDef(structure); ((HField)f.Assignments[1].Target).Field.Type = structure.Sig;
        });
        RejectMixed("scalar receiver has exact declaring owner", f =>
            ((HField)f.Assignments[1].Target).Object = new HArg(0) { Type = f.Object });
        RejectMixed("scalar declaring annotation cannot differ", f => ((HField)f.Assignments[1].Target).DeclaringType = f.Object);
        RejectMixed("scalar raw pointer target", f => f.Assignments[1].Target = new HDeref(new HArg(0)) { Type = f.Sigs.Primitive(Il2CppTypeEnum.I4) });
        RejectMixed("scalar static field outside instance proof", f => ((HField)f.Assignments[1].Target).Field.Attrs |= Rewind.Model.FieldDef.Static);
        RejectMixed("scalar annotation remains opaque", f => f.Stores[1].Aux = new object());
        RejectMixed("scalar assignment identity must survive", f => f.Hir.Statements[1] = new HAssign(f.Assignments[1].Target, f.Assignments[1].Value));
        RejectMixed("scalar native mutation to other destination", f => f.Stores[1].In[0] = new Node { Op = Op.Param, Type = VT.I32 });
        RejectMixed("load between reference and scalar", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.Stores[0].In[0]] }));
        RejectMixed("call between reference and scalar", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x9000 } }));
        RejectMixed("older reference still needs a complete value", f =>
            f.Assignments[0].Value = new HOpaque("unknown") { Type = f.Object });

        var boundary = new ProofFixture(2, 1);
        boundary.Stores[0].Block = new Block(); boundary.Rebuild();
        Check(boundary.Witness is { Previous: null }, "retained history is cut at a basic block boundary");

        var positives = new (string Name, HirFixture Fixture)[]
        {
            ("Single", new(1)),
            ("Two", new(2)),
            ("Middle", new(3, 1)),
            ("Boundary32", new(32)),
            ("Last33", new(33, 32)),
            ("VoidTail", new(2, tail: true)),
            ("SyntheticOffsetsClear", new(3, 0, tail: true, clear: true, gameOrder: true)),
            ("Actual12EFStoreSuffix", new(1, tail: true, nativeCase: "12EF")),
            ("Actual186CStoreSuffix", new(1, tail: true, nativeCase: "186C")),
            ("MixedInt32Min", new(1, tail: true, interruption: "scalar", scalarValue: int.MinValue)),
            ("MixedInt32Max", new(1, interruption: "scalar", scalarValue: int.MaxValue)),
            ("MixedInt32Middle", new(2, interruption: "scalar"))
        };
        foreach (var (name, fixture) in positives)
        {
            HMethod method = fixture.Build(); _graphs++;
            Check(method.Problems.Count == 0, "actual HirBuilder complete reference sequence " + name + ": " + string.Join("; ", method.Problems));
            HAssign[] stores = method.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Where(a => a.Target is HField).ToArray();
            Check(stores.Length == fixture.Count + (fixture.HasScalar ? 1 : 0), "every typed write retained " + name);
            string[] expectedOrder = fixture.Order.SelectMany((i, n) => fixture.HasScalar && n == 0
                ? new[] { fixture.Fields[i].Name, fixture.Scalar.Name } : new[] { fixture.Fields[i].Name }).ToArray();
            Check(stores.Select(s => ((HField)s.Target).Field.Name).SequenceEqual(expectedOrder), "native write order preserved " + name);
            _runtime += RunEmitted(name, fixture, method);
        }
        foreach (var (name, fixture) in new (string, HirFixture)[]
        {
            ("Bound33", new(33)),
            ("Unrelated", new(2, 8)),
            ("Read", new(2, interruption: "read")),
            ("ScalarExpression", new(2, interruption: "scalar-expression")),
            ("ScalarWidth", new(2, interruption: "scalar-width")),
            ("Raw", new(2, interruption: "raw-store")),
            ("Call", new(2, interruption: "call")),
            ("Atomic", new(2, interruption: "atomic")),
            ("UnprovedHelper", new(2, interruption: "unproved-helper"))
        })
        {
            HMethod method = fixture.Build(); _graphs++;
            Check(method.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)), "actual HirBuilder retains barrier " + name);
        }
        Console.WriteLine($"MANAGED_STORE_SEQUENCE_SMOKE_PASS checks={_checks} proof_positive={_proofPositive} proof_negative={_proofNegative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime}");
    }

    private static int RunEmitted(string name, HirFixture fixture, HMethod method)
    {
        string assemblyName = "StoreSequence_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(assemblyName, new Version(1, 0)),
            assemblyName, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var owner = new TypeDefinition("SequenceFixture", "Owner", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        module.Types.Add(owner);
        var constructor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.SpecialName |
            Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
        owner.Methods.Add(constructor);
        ILProcessor init = constructor.Body.GetILProcessor();
        init.Emit(OpCodes.Ldarg_0); init.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!)); init.Emit(OpCodes.Ret);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
        owner.Methods.Add(run);
        run.Parameters.Add(new ParameterDefinition("owner", Mono.Cecil.ParameterAttributes.None, owner));
        TypeReference referenceType = module.ImportReference(fixture.RuntimeReferenceType);
        run.Parameters.Add(new ParameterDefinition("first", Mono.Cecil.ParameterAttributes.None, referenceType));
        run.Parameters.Add(new ParameterDefinition("second", Mono.Cecil.ParameterAttributes.None, referenceType));
        var emitter = new AssemblyEmitter(fixture.Model);
        ((Dictionary<Rewind.Model.TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!).Add(fixture.Owner, owner);
        ((Dictionary<Rewind.Model.MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Caller, run);
        var fields = (Dictionary<Rewind.Model.FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        foreach (Rewind.Model.FieldDef field in fixture.Fields)
        {
            var defined = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, referenceType);
            owner.Fields.Add(defined); fields.Add(field, defined);
        }
        if (fixture.HasScalar)
        {
            var scalar = new FieldDefinition(fixture.Scalar.Name, Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int32);
            owner.Fields.Add(scalar); fields.Add(fixture.Scalar, scalar);
        }
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, method);
        Check(error == null, "production BodyEmitter " + name + ": " + error);
        Check(run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stfld) == fixture.Count + (fixture.HasScalar ? 1 : 0), "typed IL stores are retained " + name);
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "no opaque effect replaces sequence " + name);
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("SequenceFixture.Owner", true)!;
        MethodInfo invoke = loaded.GetMethod("Run")!;
        object first = fixture.RuntimeReferenceType == typeof(object) ? new object()
            : fixture.RuntimeReferenceType == typeof(Func<int>) ? new Func<int>(() => 17)
            : new Action<int, bool, UnityEngine.RectTransform>((_, _, _) => { });
        object second = fixture.RuntimeReferenceType == typeof(object) ? new object()
            : fixture.RuntimeReferenceType == typeof(Func<int>) ? new Func<int>(() => 29)
            : new Action<int, bool, UnityEngine.RectTransform>((_, _, _) => { });
        object?[][] cases = [[first, second], [null, second], [first, null]];
        foreach (object?[] input in cases)
        {
            object instance = Activator.CreateInstance(loaded)!;
            foreach (Rewind.Model.FieldDef field in fixture.Fields) loaded.GetField(field.Name)!.SetValue(instance, first);
            if (fixture.HasScalar) loaded.GetField(fixture.Scalar.Name)!.SetValue(instance, unchecked(fixture.ScalarValue + 1));
            invoke.Invoke(null, [instance, input[0], input[1]]);
            for (int i = 0; i < fixture.Count; i++)
            {
                object? expected = fixture.Clear || i % 3 == 1 ? null : i % 3 == 0 ? input[0] : input[1];
                Check(ReferenceEquals(loaded.GetField(fixture.Fields[i].Name)!.GetValue(instance), expected), "CLR store identity " + name + "/" + i);
            }
            if (fixture.HasScalar)
                Check((int)loaded.GetField(fixture.Scalar.Name)!.GetValue(instance)! == fixture.ScalarValue,
                    "CLR Int32 write preserved " + name);
        }
        return cases.Length;
    }

    private static void CheckActualScalarNative(JsonElement candidates)
    {
        foreach (JsonElement candidate in candidates.EnumerateArray())
        {
            byte[] bytes = Convert.FromHexString(candidate.GetProperty("bytes").GetString()!);
            ulong start = candidate.GetProperty("start").GetUInt64();
            string token = candidate.GetProperty("token").GetString()!;
            Check(bytes.Length == candidate.GetProperty("length").GetInt32() &&
                Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == candidate.GetProperty("sha256").GetString(),
                "complete frozen native range " + token);
            A64Instruction At(int offset) => A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(offset)), start + (ulong)offset);
            if (token == "0x60012EF")
            {
                Check(At(0x4C) is { Op: A64Op.Str, Size: 8, Rd: 31, Rn: 19, Imm: 144, Mode: A64Mode.PreIndex } &&
                    At(0x50) is { Op: A64Op.MovN, Is64: false, Rd: 8, Imm: 0, Amount: 0 } &&
                    At(0x54) is { Op: A64Op.Str, Size: 4, Rd: 8, Rn: 19, Imm: -32, Mode: A64Mode.Offset } &&
                    At(0x64) is { Op: A64Op.B, Target: HirFixture.Barrier },
                    "12EF null m_Click at 144, Int32 -1 m_Index at 112, proved tail helper");
                var fixture = new HirFixture(1, tail: true, nativeCase: "12EF");
                Check(fixture.Fields[0].Offset == At(0x4C).Imm && fixture.Scalar.Offset == At(0x4C).Imm + At(0x54).Imm &&
                    fixture.ScalarValue == -1 && fixture.Clear, "12EF typed graph matches decoded native fields/constant");
            }
            else if (token == "0x600186C")
            {
                Check(At(0x18) is { Op: A64Op.Str, Size: 8, Rd: 19, Rn: 20, Imm: 24, Mode: A64Mode.PreIndex } &&
                    At(0x1C) is { Op: A64Op.Str, Size: 4, Rd: 31, Rn: 20, Imm: -8, Mode: A64Mode.Offset } &&
                    At(0x30) is { Op: A64Op.B, Target: HirFixture.Barrier },
                    "186C Func<Int32> at 24, Int32 zero at 16, proved tail helper");
                var fixture = new HirFixture(1, tail: true, nativeCase: "186C");
                Check(fixture.Fields[0].Offset == At(0x18).Imm && fixture.Scalar.Offset == At(0x18).Imm + At(0x1C).Imm &&
                    fixture.ScalarValue == 0 && !fixture.Clear, "186C typed graph matches decoded native fields/constant");
            }
            else throw new InvalidOperationException("unexpected frozen native candidate " + token);
        }
        Check(candidates.GetArrayLength() == 2, "only the two reviewed actual scalar-store candidates");
    }
}
