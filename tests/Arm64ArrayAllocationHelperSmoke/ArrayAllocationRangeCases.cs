using System.Collections.Concurrent;
using System.Reflection;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ArrayAllocationRangeCases
{
    private static int _checks, _positive, _negative, _runtime;
    internal static void Check(bool value, string message)
    {
        if (!value) throw new InvalidOperationException(message);
        _checks++;
    }

    internal static void Run()
    {
        using JsonDocument data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        var image = new FixtureImage(data.RootElement);
        Helpers helpers = Program.Identify(image);
        using var output = new RangeRuntime();
        foreach (string kind in new[] { "SignedGeZero", "SignedGtMinusOne", "SwappedGeZero",
                     "UnsignedLtSignBit", "UnsignedLeIntMax", "EqualThree", "SignBitClear", "XorInvertedSigned" })
        {
            ArrayRangeProbe probe = FnFixture.GuardedArray(image, helpers, kind);
            string before = Graph(probe.Fixture.Function);
            bool accepted = ArrayAllocationRangeProof.IsBounded(probe.Fixture.Function,
                new Cfg(probe.Fixture.Function), probe.Call, probe.Length, true);
            Check(accepted, kind + ": retained edge proves the same native uint32 length"); _positive++;
            Check(Graph(probe.Fixture.Function) == before, kind + ": range proof does not mutate native IR or CFG");
            HMethod body = probe.Fixture.Build();
            HExpr[] expressions = Program.Expressions(body).ToArray();
            Check(expressions.OfType<HNewArray>().Count() == 1 &&
                !expressions.OfType<HOpaque>().Any() && body.Problems.Count == 0,
                kind + ": real HirBuilder emits one typed allocation without a fabricated marker");
            Check(body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().Count() == 1,
                kind + ": the original rejecting branch is retained");
            if (kind == "XorInvertedSigned")
                Check(!expressions.OfType<HUnary>().Any(u => u.Op == HUnaryOp.Not),
                    "boolean Xor(1) uses logical comparison inversion, not bitwise complement");
            output.Add(kind, probe.Fixture, body);
        }
        foreach (string kind in new[] { "NonZero", "SignedLeHundred", "UnsignedTooWide", "LowBitClear",
                     "DifferentValue", "GuardRejoins", "WideAllocator", "WideCompare", "InvertedSigned" })
        {
            ArrayRangeProbe probe = FnFixture.GuardedArray(image, helpers, kind);
            string before = Graph(probe.Fixture.Function);
            bool narrow = kind != "WideAllocator";
            Check(!ArrayAllocationRangeProof.IsBounded(probe.Fixture.Function,
                new Cfg(probe.Fixture.Function), probe.Call, probe.Length, narrow),
                kind + ": unsupported range retains the original native allocation"); _negative++;
            Check(Graph(probe.Fixture.Function) == before, kind + ": refusal has no IR/CFG mutation");
            HMethod body = probe.Fixture.Build();
            HExpr[] expressions = Program.Expressions(body).ToArray();
            Check(!expressions.OfType<HNewArray>().Any() &&
                  expressions.OfType<HOpaque>().Count(o => o.Text == "SzArrayNew") == 1 &&
                  body.Problems.Any(p => p.Contains("effective length is not proved", StringComparison.Ordinal)),
                kind + ": production fallback call and its range diagnostic remain exactly once");
            if (kind == "InvertedSigned")
                Check(expressions.OfType<HUnary>().Any(u => u.Op == HUnaryOp.Not),
                    "original bitwise Not guard remains explicit and cannot authorize a newarr");
        }
        // Invalid or unguarded topology is checked against the pure proof only;
        // it is never fed to the body emitter as a supposedly valid function.
        void Reject(string name, Action<ArrayRangeProbe> change)
        {
            var probe = FnFixture.GuardedArray(image, helpers, "SignedGeZero");
            change(probe);
            string before = Graph(probe.Fixture.Function);
            Check(!ArrayAllocationRangeProof.IsBounded(probe.Fixture.Function,
                new Cfg(probe.Fixture.Function), probe.Call, probe.Length, true), name); _negative++;
            Check(Graph(probe.Fixture.Function) == before, name + ": refusal remains read-only");
        }
        Reject("dead call", p => p.Call.Dead = true);
        Reject("dead guard", p => p.Guard.Dead = true);
        Reject("call absent from its block", p => p.Call.Block!.Nodes.Remove(p.Call));
        Reject("inconsistent predecessor edge", p => p.Allocation.Preds.Clear());
        Reject("both branch successors are identical", p =>
        {
            p.Guard.Block!.Succs[0] = p.Allocation;
            p.Reject.Preds.Clear();
        });
        Reject("a compare after allocation is not a precondition", p =>
        {
            Block entry = p.Fixture.Function.Entry;
            Node result = p.Allocation.Nodes.Single(n => n.Op == Op.Proj && ReferenceEquals(n.In[0], p.Call));
            p.Allocation.Nodes.Remove(p.Call); p.Allocation.Nodes.Remove(result);
            int at = entry.Nodes.IndexOf(p.Guard);
            p.Call.Block = entry; result.Block = entry;
            entry.Nodes.InsertRange(at, [p.Call, result]);
        });

        {
            var probe = FnFixture.GuardedArray(image, helpers, "SignedGeZero");
            var cfg = new Cfg(probe.Fixture.Function);
            var idom = (Dictionary<Block, Block?>)typeof(Cfg).GetField("_idom", Program.Private)!.GetValue(cfg)!;
            idom[probe.Fixture.Function.Entry] = probe.Allocation;
            string before = Graph(probe.Fixture.Function);
            Check(!ArrayAllocationRangeProof.IsBounded(probe.Fixture.Function,
                cfg, probe.Call, probe.Length, true), "cyclic dominator metadata cannot establish a guard"); _negative++;
            Check(Graph(probe.Fixture.Function) == before, "cyclic dominator refusal remains read-only");
        }

        _runtime = output.Run();
        Console.WriteLine($"ARRAY_ALLOCATION_RANGE_SMOKE_PASS checks={_checks} runtime_cases={_runtime} proof_positive={_positive} proof_negative={_negative}");
    }

    private static string Graph(Function function) => JsonSerializer.Serialize(function.Blocks.Select(b => new
    {
        b.Id, Preds = b.Preds.Select(p => p.Id).ToArray(), Succs = b.Succs.Select(s => s.Id).ToArray(),
        Nodes = b.Nodes.Select(n => new { n.Id, Op = n.Op.ToString(), Type = n.Type.ToString(), n.Imm, n.Dead,
            Inputs = n.In.Select(i => i.Id).ToArray() }).ToArray()
    }).ToArray());

    private sealed class RangeRuntime : IDisposable
    {
        private readonly AssemblyDefinition _assembly;
        private readonly TypeDefinition _host;
        private readonly List<string> _names = [];
        internal RangeRuntime()
        {
            string name = "GuardedArrayLength_" + Guid.NewGuid().ToString("N");
            _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
            _host = new TypeDefinition("Fixture", "Host",
                Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed,
                _assembly.MainModule.TypeSystem.Object);
            _assembly.MainModule.Types.Add(_host);
        }

        internal void Add(string name, FnFixture fixture, HMethod body)
        {
            ModuleDefinition module = _assembly.MainModule;
            var method = new MethodDefinition(name, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
                new ArrayType(module.TypeSystem.Object));
            method.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
            _host.Methods.Add(method);
            var emitter = new AssemblyEmitter(fixture.Model);
            var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
            methods.Add(fixture.Caller, method);
            string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
            Check(error == null, name + ": production emitter accepts retained guarded allocation: " + error);
            Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Newarr) == 1 &&
                method.Body.Instructions.All(i => i.Operand is not MethodReference m || m.DeclaringType.Name != "__Rewind"),
                name + ": generated IL has one real newarr and no gap marker");
            _names.Add(name);
        }

        internal int Run()
        {
            using var bytes = new MemoryStream(); _assembly.Write(bytes);
            Type host = System.Reflection.Assembly.Load(bytes.ToArray()).GetType("Fixture.Host", true)!;
            int calls = 0;
            foreach (string name in _names)
            foreach (long input in new[] { -1L, 0L, 2L, 3L, 0x100000002L, 0x80000000L })
            {
                uint word = unchecked((uint)input);
                bool accepted = name == "EqualThree" ? word == 3 : word <= int.MaxValue;
                var method = host.GetMethod(name)!;
                object[]? result = (object[]?)method.Invoke(null, [input]);
                Check(accepted ? result != null && result.Length == word && result.All(x => x == null) : result == null,
                    name + ": original guard, uint32 width, newarr length and zero initialization");
                calls++;
            }
            return calls;
        }
        public void Dispose() => _assembly.Dispose();
    }
}

internal sealed record ArrayRangeProbe(FnFixture Fixture, Node Call, Node Length, Node Guard,
    Block Allocation, Block Reject);

internal sealed partial class FnFixture
{
    internal static ArrayRangeProbe GuardedArray(FixtureImage image, Helpers helpers, string kind)
    {
        var fixture = new FnFixture(image, helpers, false, true, true);
        fixture.Cache(new MetadataUsage(UsageKind.TypeInfo, 0) { Type = fixture._array });
        Function function = fixture.Function;
        fixture._block.End = 0x1040;
        var allocation = new Block { Id = 1, Start = 0x1040, End = 0x1080 };
        var reject = new Block { Id = 2, Start = 0x1080, End = 0x1100 };
        function.Blocks.AddRange([allocation, reject]);
        Node At(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = function.NewNode(op, type, block, inputs);
            node.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(node);
            return node;
        }
        Node Constant(long value, VT type = VT.I32)
        {
            Node node = fixture.Constant(value, type); return node;
        }
        Node input = function.NewNode(Op.Param, VT.I64, null);
        input.Imm = 0; function.Params[0] = input;
        Node word = fixture.Add(Op.Trunc, VT.I32, input);
        Node lengthWord = kind == "DifferentValue" ? fixture.Add(Op.Add, VT.I32, word, Constant(1)) : word;
        Node length = fixture.Add(Op.ZExt, VT.I64, lengthWord);
        Node condition;
        bool whenTrue = true;
        switch (kind)
        {
            case "SignedGeZero":
            case "DifferentValue":
            case "GuardRejoins":
            case "WideAllocator":
                condition = fixture.Add(Op.CmpLtS, VT.I1, word, Constant(0)); whenTrue = false; break;
            case "SignedGtMinusOne":
                condition = fixture.Add(Op.CmpLeS, VT.I1, word, Constant(-1)); whenTrue = false; break;
            case "SwappedGeZero":
                condition = fixture.Add(Op.CmpLeS, VT.I1, Constant(0), word); break;
            case "UnsignedLtSignBit":
                condition = fixture.Add(Op.CmpLtU, VT.I1, word, Constant(0x80000000L)); break;
            case "UnsignedLeIntMax":
                condition = fixture.Add(Op.CmpLeU, VT.I1, word, Constant(int.MaxValue)); break;
            case "EqualThree":
                condition = fixture.Add(Op.CmpEq, VT.I1, word, Constant(3)); break;
            case "SignBitClear":
            case "LowBitClear":
                Node bits = fixture.Add(Op.And, VT.I32, word, Constant(kind == "SignBitClear" ? 0x80000000L : 1));
                condition = fixture.Add(Op.CmpEq, VT.I1, bits, Constant(0)); break;
            case "InvertedSigned":
            case "XorInvertedSigned":
                Node negative = fixture.Add(Op.CmpLtS, VT.I1, word, Constant(0));
                condition = kind == "InvertedSigned" ? fixture.Add(Op.Not, VT.I1, negative) :
                    fixture.Add(Op.Xor, VT.I1, negative, Constant(1, VT.I1));
                break;
            case "NonZero":
                condition = fixture.Add(Op.CmpNe, VT.I1, word, Constant(0)); break;
            case "SignedLeHundred":
                condition = fixture.Add(Op.CmpLeS, VT.I1, word, Constant(100)); break;
            case "UnsignedTooWide":
                condition = fixture.Add(Op.CmpLeU, VT.I1, word, Constant(uint.MaxValue)); break;
            case "WideCompare":
                condition = fixture.Add(Op.CmpLeS, VT.I1, Constant(0, VT.I64), input); break;
            default: throw new ArgumentException("Unknown guarded-length case: " + kind);
        }
        Node guard = fixture.Add(Op.Branch, VT.None, condition);
        fixture._block.Succs.AddRange(whenTrue ? [allocation, reject] : new[] { reject, allocation });
        allocation.Preds.Add(fixture._block); reject.Preds.Add(fixture._block);
        Node klass = At(allocation, Op.SlotValue, VT.I64); klass.Imm = SlotAddress;
        Node call = At(allocation, Op.Call, VT.None, klass, length);
        call.Aux = new CallInfo { Target = kind == "WideAllocator" ? 0x1EF4B38UL : 0x1F2D83CUL,
            Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] };
        Node result = At(allocation, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
        At(allocation, Op.Return, VT.None, result);
        if (kind == "GuardRejoins")
        {
            At(reject, Op.Jump, VT.None);
            reject.Succs.Add(allocation); allocation.Preds.Add(reject);
        }
        else
        {
            Node zero = At(reject, Op.Const, VT.I64); zero.Imm = 0;
            At(reject, Op.Return, VT.None, zero);
        }
        return new ArrayRangeProbe(fixture, call, length, guard, allocation, reject);
    }
}
