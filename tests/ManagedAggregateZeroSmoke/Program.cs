using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private static int _checks, _positive, _negative, _graphs, _runtime;
    internal static void Check(bool condition, string label)
    { if (!condition) throw new InvalidOperationException(label); _checks++; }

    private static void Main()
    {
        CheckNative();
        StackMemsetProofCases.Run();
        LexicalStackFillCases.Run();
        void Accept(string label, AggregateFixture fixture)
        {
            HStmt[] hir = fixture.Hir.Statements.ToArray();
            Node[] nodes = fixture.Block.Nodes.ToArray();
            Check(fixture.Match(), label);
            Check(hir.SequenceEqual(fixture.Hir.Statements) && nodes.SequenceEqual(fixture.Block.Nodes),
                label + ": proof does not mutate retained code");
            _positive++;
        }
        void Reject(string label, Action<AggregateFixture> mutate, bool rebuild = false)
        {
            var fixture = new AggregateFixture();
            mutate(fixture); if (rebuild) fixture.Rebuild();
            Check(!fixture.Match(), label); _negative++;
        }
        Accept("complete original-order 64/56/72 fill with independent reference witness", new AggregateFixture());
        Accept("normal call with unused physical returns", new AggregateFixture(tail: false));
        var local = new AggregateFixture();
        var variable = new HVar { Type = local.Owner.Sig, Name = "owner" };
        var owner = new HLocal(variable) { Type = variable.Type };
        foreach (HAssign a in local.Assignments) ((HField)a.Target).Object = owner;
        local.Witness = ManagedZeroFillBarrierProof.Record(local.Stores, local.Assignments,
            local.Base, owner, local.Analysis.Layouts, 8);
        Accept("stable local owner", local);
        Reject("partial two-lane aggregate coverage", f => { f.Block.Nodes.Remove(f.Stores[2]); f.Stores.RemoveAt(2); }, true);
        Reject("overlapping native lanes", f => f.Stores[2].In[0] = f.Stores[0].In[0], true);
        Reject("out-of-range extra native lane", f => f.Stores[2].In[0] = f.At(80), true);
        Reject("wrong-width native zero", f => f.Stores[2].In[1] = f.Constant(0, VT.I32), true);
        Reject("nonzero aggregate lane", f => f.Stores[2].In[1] = f.Constant(1), true);
        Reject("nonliteral zero expression", f => f.Stores[2].In[1] =
            f.Add(Op.Sub, VT.I64, f.Base, f.Base), true);
        Reject("unknown store annotation", f => f.Stores[1].Aux = "atomic-or-unrecognized");
        Reject("original store removed", f => f.Block.Nodes.Remove(f.Stores[1]));
        Reject("original store dead", f => f.Stores[0].Dead = true);
        Reject("native store operand replaced after proof", f => f.Stores[1].In[1] = f.Constant(0));
        Reject("same offsets on an unrelated SSA base", f => f.Stores[0].In[0] =
            f.Add(Op.Add, VT.I64, f.Add(Op.Param, VT.I64), f.Constant(64)), true);
        Reject("ambiguous phi address", f => f.Stores[0].In[0] =
            f.Add(Op.Add, VT.I64, f.Add(Op.Phi, VT.I64, f.Base), f.Constant(64)), true);
        Reject("all fields of aggregate are never standalone WB witnesses", f => f.Call.In[0] = f.At(64));
        Reject("second aggregate reference lane is never standalone WB witness", f => f.Call.In[0] = f.At(72));
        Reject("different base for barrier address", f => f.Call.In[0] =
            f.Add(Op.Add, VT.I64, f.Add(Op.Param, VT.I64), f.Constant(56)));
        Reject("unaligned barrier address", f => f.Call.In[0] = f.At(57));
        Reject("nonvoid tail cannot consume the elided return", f => f.ManagedVoid = false);
        Reject("indirect helper", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("wrong argument register", f => ((CallInfo)f.Call.Aux!).Slots = [new(ArgSlotKind.IntReg, 1)]);
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("used physical return " + lane, f => {
                Node projection = f.Add(Op.Proj, VT.I64, f.Call);
                projection.Imm = lane; f.Used.Add(projection);
            });
        Reject("unknown HIR effect before barrier", f => f.Hir.Statements.Add(new HEval(new HOpaque("interruption"))));
        Reject("interleaved HIR effect", f => f.Hir.Statements.Insert(1, new HEval(new HOpaque("interruption"))));
        Reject("whole aggregate assignment removed", f => f.Hir.Statements.RemoveAt(1));
        Reject("whole aggregate assignment replaced", f => f.Hir.Statements[1] =
            new HAssign(f.Assignments[1].Target, f.Assignments[1].Value));
        Reject("changed aggregate default type", f => ((HTypeExpr)f.Assignments[1].Value).Target = f.Level.Sig);
        Reject("aggregate value is an arbitrary zero-like expression", f => f.Assignments[1].Value =
            new HOpaque("zero") { Type = f.ClosedHandle }, true);
        Reject("field owner identity mismatch", f => ((HField)f.Assignments[1].Target).Object =
            new HArg(1) { Type = f.Owner.Sig }, true);
        Reject("aggregate assignment type mismatch", f => ((HField)f.Assignments[1].Target).Type = f.Level.Sig, true);
        Reject("field native offset mismatch", f => f.HandleField.Offset = 72);
        Reject("field declared by another owner", f => f.HandleField.DeclaringType = f.Level);
        Reject("32-bit pointer model", f => f.Witness = f.Witness! with { PointerSize = 4 });
        Reject("reordered retained assignments", f => f.Hir.Statements.Reverse());
        Reject("read between original lanes prevents coalescing", f => f.Intervene(
            f.Add(Op.Load, VT.I64, f.Stores[0].In[0]), true), true);
        Reject("call between original lanes prevents coalescing", f => {
            Node call = f.Add(Op.Call, VT.None); call.Aux = new CallInfo { Target = 0x9000 };
            f.Intervene(call, true);
        }, true);
        Reject("unrecorded write between fill and barrier", f => f.Intervene(
            f.Add(Op.Store, VT.None, f.At(88), f.Constant(0))));
        Reject("read between fill and barrier", f => f.Intervene(
            f.Add(Op.Load, VT.I64, f.At(56))));
        Reject("call between fill and barrier", f => {
            Node call = f.Add(Op.Call, VT.None); call.Aux = new CallInfo { Target = 0x9000 }; f.Intervene(call);
        });
        foreach (string shape in new[] { "unknown", "pointer", "overlap" })
        {
            Check(new AggregateFixture(shape).Witness == null, "unknown/unsafe GC layout refused: " + shape);
            _negative++;
        }

        var single = new ProofFixture(1);
        Check(single.Match(), "pre-existing single reference rule remains accepted");
        var scalar = new ProofFixture(2);
        scalar.Scalar(1, -1, -1); scalar.Rebuild();
        Check(scalar.Match(), "pre-existing Int32 constant intervening-store rule remains accepted");
        scalar.Assignments[1].Value = new HConst(0, scalar.Sigs.Primitive(Il2CppTypeEnum.I4));
        Check(!scalar.Match(), "pre-existing Int32 semantic mismatch remains refused");

        foreach (bool tail in new[] { true, false })
        {
            var fixture = new AggregateFixture(tail: tail);
            HMethod method = fixture.Build();
            Check(method.Problems.Count == 0, "production HirBuilder aggregate clear: " + string.Join("; ", method.Problems));
            HAssign[] retained = method.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HField).ToArray();
            Check(retained.Length == 2 && retained[0].Target is HField rf && ReferenceEquals(rf.Field, fixture.AddressField) &&
                retained[0].Value is HConst { Value: null } &&
                retained[1].Target is HField sf && ReferenceEquals(sf.Field, fixture.HandleField) &&
                retained[1].Value is HTypeExpr { Op: HTypeOp.Default },
                "PieceFill retained independent reference plus whole typed struct, not guessed lanes");
            HEval[] calls = method.Blocks.SelectMany(b => b.Statements).OfType<HEval>()
                .Where(e => e.Expression is HCall).ToArray();
            Check(calls.Length == 1 && calls[0].Expression is HCall dc && ReferenceEquals(dc.Method, fixture.Dispose),
                "original Dispose call remains once");
            _graphs++;
            _runtime += EmittedCases.Run(fixture, method);
        }
        var unproved = new AggregateFixture(helperProved: false).Build();
        Check(unproved.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "unproved runtime helper is retained"); _graphs++;
        var interrupted = new AggregateFixture();
        interrupted.Intervene(interrupted.Add(Op.Load, VT.I64, interrupted.Stores[1].In[0]));
        Check(interrupted.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "native read after full fill keeps barrier"); _graphs++;

        Console.WriteLine(JsonSerializer.Serialize(new { checks = _checks, proofPositive = _positive,
            proofNegative = _negative, productionGraphs = _graphs, emittedRuntimeCases = _runtime,
            nativeIdentity = "Assembly-CSharp:0x060010BE", actualGameExecuted = false }));
    }

    private static void CheckNative()
    {
        using var json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-case.json")));
        JsonElement native = json.RootElement.GetProperty("native");
        byte[] bytes = Convert.FromHexString(native.GetProperty("bytes").GetString()!);
        ulong start = native.GetProperty("start").GetUInt64();
        Check(bytes.Length == 96 && Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() ==
            native.GetProperty("sha256").GetString(), "complete immutable 10BE native caller");
        A64Instruction At(int offset) => A64Decoder.Decode(
            BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(offset)), start + (ulong)offset);
        Check(At(0x3C) is { Op: A64Op.Bl, Target: AggregateFixture.DisposeAddress },
            "original Dispose precedes all three clear stores");
        Check(At(0x40) is { Op: A64Op.Str, Rd: 31, Rn: 19, Size: 8, Imm: 64, Mode: A64Mode.Offset } &&
            At(0x44) is { Op: A64Op.Str, Rd: 31, Rn: 19, Size: 8, Imm: 56, Mode: A64Mode.PreIndex } &&
            At(0x48) is { Op: A64Op.Str, Rd: 31, Rn: 19, Size: 8, Imm: 16, Mode: A64Mode.Offset } &&
            At(0x5C) is { Op: A64Op.B, Target: AggregateFixture.Barrier },
            "native 64/56/72 coverage and tail helper");
        JsonElement metadata = json.RootElement.GetProperty("struct_metadata");
        JsonElement type = metadata.GetProperty("types")[0], fields = type.GetProperty("fields");
        Check(metadata.GetProperty("method_bodies_read").GetInt32() == 0 &&
            metadata.GetProperty("native_models").GetInt32() == 0 &&
            type.GetProperty("managed_field_layout").GetArrayLength() == 0,
            "field metadata evidence does not pretend managed FieldLayout is native layout");
        Check(fields.GetArrayLength() == 2 && fields[0].GetProperty("name").GetString() == "m_Asset" &&
            fields[0].GetProperty("type").GetString() == "!0" &&
            fields[1].GetProperty("name").GetString() == "m_Lease" &&
            fields[1].GetProperty("type").GetString() == "class SolitarySpark.AssetBundle.BundleReleaseLease",
            "actual handle contains generic asset and reference lease");
        var fixture = new AggregateFixture();
        TypeLayout layout = fixture.Analysis.Layouts.Of(fixture.ClosedHandle);
        Check(layout.Known && layout.Size == 16 && layout.Fields.Length == 2 &&
            layout.Fields[0].Offset == 0 && layout.Fields[0].Size == 8 && !layout.Fields[0].Type.IsValueType &&
            layout.Fields[1].Offset == 8 && layout.Fields[1].Size == 8 && !layout.Fields[1].Type.IsValueType,
            "closed generic model agrees with complete native 16-byte aggregate range");
    }
}
