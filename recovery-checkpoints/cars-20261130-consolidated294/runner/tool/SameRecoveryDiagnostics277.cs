using System.Collections;
using System.IO.Compression;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;

// Driver-only diagnostics. Each worker starts one exact original-method scope.
// The observer snapshots only that method/native address/generic context, using
// objects from the ongoing original recovery; snapshot serialization performs no
// Lift, Recover or Build. No unrelated generic rejection fixture is linked here.
internal sealed class SameRecoveryDiagnostics277 : IDisposable
{
    private readonly int _method;
    private readonly ulong _address;
    private readonly string[] _classArguments, _methodArguments;
    private readonly string _output;
    private byte[]? _latest;
    private string? _latestIr;
    private HirBuilder? _latestBuilder;
    private int _rounds;
    private bool _disposed;
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // Enumerate through the non-generic IDictionary contract itself. LINQ Cast
    // would use Dictionary<TKey,TValue>.IEnumerable and yield KeyValuePair.
    private static IEnumerable<DictionaryEntry> DictionaryEntries(IDictionary values)
    {
        ArgumentNullException.ThrowIfNull(values);
        IDictionaryEnumerator entries = values.GetEnumerator();
        try { while (entries.MoveNext()) yield return entries.Entry; }
        finally { (entries as IDisposable)?.Dispose(); }
    }

    internal static void ValidateDictionaryEnumeration()
    {
        var node = new Node { Op = Op.Param, Type = VT.I64 };
        object value = new();
        IDictionary generic = new Dictionary<Node, object> { [node] = value };
        IDictionary nongeneric = new Hashtable { [node] = value };
        foreach (IDictionary dictionary in new[] { generic, nongeneric })
        {
            var rows = DictionaryEntries(dictionary).ToArray();
            if (rows.Length != 1 || !ReferenceEquals(rows[0].Key, node) || !ReferenceEquals(rows[0].Value, value))
                throw new InvalidDataException("Diagnostic IDictionary entry identity changed");
        }
        if (DictionaryEntries(new Dictionary<Node, object>()).Any())
            throw new InvalidDataException("Empty diagnostic dictionary invented entries");
    }


    public SameRecoveryDiagnostics277(MethodDef method, ulong address, TypeSig[] classArguments, TypeSig[] methodArguments, string output)
    {
        if (RecoveryInspection201.Observer != null) throw new InvalidOperationException("Recovery diagnostic observer already active in this worker");
        if (address == 0) throw new InvalidDataException("Original diagnostic scope requires an exact nonzero native entry");
        _method = method.Index; _address = address;
        _classArguments = classArguments.Select(t => t.Key).ToArray();
        _methodArguments = methodArguments.Select(t => t.Key).ToArray();
        _output = output;
        RecoveryInspection201.Observer = Observe;
    }

    private static object Abi(MethodAbi abi) => new
    {
        abi.Known, Return = abi.Return.ToString(), ReturnType = abi.ReturnType.Key,
        abi.ReturnSize, abi.ReturnCount, abi.ReturnIsDouble,
        Params = abi.Params.Select(p => new { Role = p.Role.ToString(), p.ArgumentIndex, Type = p.Type?.Key,
            Pass = p.Pass.ToString(), p.Position, p.IsDouble, p.Size, p.Count }).ToArray()
    };

    private void Observe(LiftedMethod lifted, HirBuilder builder, HMethod result)
    {
        if (lifted.Method.Index != _method || lifted.Function.Address != _address ||
            !lifted.ClassArguments.Select(t => t.Key).SequenceEqual(_classArguments) ||
            !lifted.MethodArguments.Select(t => t.Key).SequenceEqual(_methodArguments)) return;
        _rounds++;
        _latestBuilder = builder;
        var fn = lifted.Function;
        _latestIr = fn.Dump();
        var semantics = (IDictionary)(typeof(HirBuilder).GetField("_sem", Hidden)?.GetValue(builder)
            ?? throw new MissingFieldException("Actual recovery semantic cache missing"));
        // Use diagnostic references based on object identity. Native IR Ids are
        // retained as data, never assumed unique for synthesized/global nodes.
        var references = new Dictionary<Node, int>(ReferenceEqualityComparer.Instance);
        var pending = new Queue<Node>();
        void Include(Node node)
        {
            if (references.TryAdd(node, references.Count)) pending.Enqueue(node);
        }
        foreach (var node in fn.Params.Values) Include(node);
        foreach (var block in fn.Blocks) foreach (var node in block.Phis.Concat(block.Nodes)) Include(node);
        foreach (Node node in semantics.Keys) Include(node);
        foreach (var node in builder.ChosenCalls.Keys) Include(node);
        foreach (var fact in lifted.Normalization.Casts)
        {
            Include(fact.Object); Include(fact.Klass);
            if (fact.From is { } from) Include(from);
            if (fact.Over is { } over) foreach (var covered in over) Include(covered);
        }
        while (pending.TryDequeue(out var node))
        {
            foreach (var input in node.In) Include(input);
            if (node.Aux is Node auxiliary) Include(auxiliary);
            if (node.Aux is IEnumerable<Node> auxiliaries) foreach (var item in auxiliaries) Include(item);
        }
        int Reference(Node node) => references.TryGetValue(node, out int value) ? value
            : throw new InvalidDataException("Recovery diagnostic node reference closure is incomplete");
        object Describe(Node node)
        {
            object? sem = semantics.Contains(node) ? semantics[node] : null;
            var expression = sem?.GetType().GetField("Expr", BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)?.GetValue(sem) as HExpr;
            object? aux = node.Aux switch
            {
                null => null,
                CallInfo call => new { Kind = "CallInfo", Target = $"0x{call.Target:x}", call.Indirect, call.Intrinsic,
                    call.NoReturn, Slots = call.Slots.Select(s => new { Kind = s.Kind.ToString(), s.Index }).ToArray() },
                Node n => new { Kind = "Node", Reference = Reference(n) },
                IEnumerable<Node> ns => new { Kind = "Nodes", References = ns.Select(Reference).ToArray() },
                IEnumerable<Block> bs => new { Kind = "Blocks", References = bs.Select(b => b.Id).ToArray() },
                _ => new { Kind = node.Aux.GetType().FullName, Text = node.Aux.ToString() }
            };
            return new { Reference = Reference(node), NativeId = node.Id, Op = node.Op.ToString(), VT = node.Type.ToString(),
                Address = $"0x{node.Addr:x}", ImmediateBits = $"0x{node.UImm:x}", SignedImmediate = node.Imm,
                node.Dead, Block = node.Block?.Id, Inputs = node.In.Select(Reference).ToArray(), Aux = aux,
                Semantic = sem?.GetType().Name,
                SemanticScalars = sem?.GetType().GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)
                    .Where(f => f.FieldType == typeof(int) || f.FieldType == typeof(long) || f.FieldType == typeof(bool))
                    .ToDictionary(f => f.Name, f => f.GetValue(sem)),
                Expression = expression?.GetType().Name,
                ManagedType = expression?.Type?.Key, Local = (expression as HLocal)?.Variable.Name };
        }
        var program = (Rewind.Analysis.ProgramAnalysis)(typeof(HirBuilder).GetField("_p", Hidden)?.GetValue(builder)
            ?? throw new MissingFieldException("Actual recovery ProgramAnalysis missing"));
        var frameTypes = (Dictionary<int, TypeSig>)(typeof(HirBuilder).GetField("_frameTypes", Hidden)?.GetValue(builder)
            ?? throw new MissingFieldException("Actual recovery frame type map missing"));
        TypeSig ownerType = lifted.ClassArguments.Length == 0 ? lifted.Method.DeclaringType.Sig
            : program.Model.Sigs.GenericInst(lifted.Method.DeclaringType, lifted.ClassArguments);
        var layoutTypes = frameTypes.Values.Concat(builder.RefinedFrameTypes.Values).Append(ownerType)
            .GroupBy(t => t.Key).Select(g => g.First()).ToArray();
        var sourceLayouts = layoutTypes.Select(t =>
        {
            var layout = program.Layouts.Of(t);
            return new { Type = t.Key, Name = t.DisplayName, layout.Known, layout.Size, layout.Align,
                Fields = layout.Fields.Select(f => new { f.Offset, f.Size, Name = f.Field.Name, Type = f.Type.Key,
                    OriginalOwner = f.Field.DeclaringType.ReflectionName, Attributes = f.Field.Attrs }).ToArray() };
        }).ToArray();
        var originalFrameViews = (Dictionary<(int Offset, string TypeKey), HVar>)(typeof(HirBuilder)
            .GetField("_frameVars", Hidden)?.GetValue(builder) ?? throw new MissingFieldException("Original frame variable map missing"));
        var originalRawCells = (Dictionary<int, int>)(typeof(HirBuilder).GetField("_rawCells", Hidden)?.GetValue(builder)
            ?? throw new MissingFieldException("Original raw cell map missing"));
        var identities = new Dictionary<HVar, int>(ReferenceEqualityComparer.Instance);
        int Identity(HVar variable)
        {
            if (!identities.TryGetValue(variable, out int id)) identities.Add(variable, id = identities.Count);
            return id;
        }
        var snapshot = new
        {
            SameOriginalRecovery = true, AdditionalLift = false, AdditionalRecover = false,
            ObservedIrStage = "post-normalization/post-HIR-build BuildRounds observer", PreNormalizationRawIrCaptured = false,
            MethodIndex = _method, OriginalNativeAddress = $"0x{_address:x}",
            ClassArguments = _classArguments, MethodArguments = _methodArguments,
            BuildRoundsObserved = _rounds, Nodes = references.OrderBy(p => p.Value).Select(p => Describe(p.Key)).ToArray(),
            Parameters = fn.Params.Select(p => new { Register = p.Key, Reference = Reference(p.Value) }).ToArray(),
            Blocks = fn.Blocks.Select(b => new { b.Id, Start = $"0x{b.Start:x}", End = $"0x{b.End:x}", b.Scope,
                Predecessors = b.Preds.Select(p => p.Id).ToArray(), Successors = b.Succs.Select(p => p.Id).ToArray(),
                Phis = b.Phis.Select(Reference).ToArray(), Nodes = b.Nodes.Select(Reference).ToArray() }).ToArray(),
            TryRegions = fn.TryRegions.Select(r => new { r.Index, r.Outer, Funclet = $"0x{r.Funclet:x}" }).ToArray(),
            FrameTypes = frameTypes.OrderBy(p => p.Key).Select(p => new { Offset = p.Key, Type = p.Value.Key }).ToArray(),
            RefinedFrameTypes = builder.RefinedFrameTypes.OrderBy(p => p.Key).Select(p => new { Offset = p.Key, Type = p.Value.Key }).ToArray(),
            ClosedOriginalLayouts = sourceLayouts,
            FrameViewsAtObservedStage = originalFrameViews.Select(p => new { p.Key.Offset,
                DeclaredTypeKey = p.Key.TypeKey, VariableIdentity = Identity(p.Value), p.Value.Index,
                p.Value.Name, Type = p.Value.Type.Key, Size = program.Layouts.SizeOf(p.Value.Type).Size,
                SurvivesObservedLocals = result.Locals.Contains(p.Value) }).ToArray(),
            RawCellsAtObservedStage = originalRawCells.Select(p => new { Offset = p.Key, Bytes = p.Value }).ToArray(),
            LocalsAtObservedStage = result.Locals.Select(v => new { VariableIdentity = Identity(v), v.Index, v.Name, Type = v.Type.Key }).ToArray(),
            OwnAbi = Abi(lifted.Abi),
            ChosenCalls = builder.ChosenCalls.Select(p => new { Reference = Reference(p.Key),
                MethodIndex = p.Value.Method.Index, Method = p.Value.Method.FullName, p.Value.Shift, Abi = Abi(p.Value.Abi) }).ToArray(),
            CastFacts = lifted.Normalization.Casts.Select(fact=>new { At=fact.At.Id,
                Object=Reference(fact.Object),Klass=Reference(fact.Klass),
                From=fact.From is { } from?(int?)Reference(from):null,
                Over=fact.Over?.Select(Reference).ToArray() }).ToArray(),
            ProblemsAtObservedStage = result.Problems.ToArray(), HirAtObservedStage = HirPrinter.Print(result)
        };
        using var memory = new MemoryStream();
        using (var gzip = new GZipStream(memory, CompressionLevel.Fastest, leaveOpen: true)) JsonSerializer.Serialize(gzip, snapshot);
        _latest = memory.ToArray();

    }

    public void Complete(HMethod? body, Exception? failure, bool retainClean = false)
    {
        if (body != null && body.Problems.Count == 0 && failure == null && !retainClean) return;
        // The production final frame check runs after BuildRounds folding.
        // Capture those same surviving local identities now, using the builder
        // from this very recovery; do not Lift/Build/Eval anything again.
        if (_latestBuilder is { } builder)
        {
            T Read<T>(string name) => (T)(typeof(HirBuilder).GetField(name, Hidden)?.GetValue(builder)
                ?? throw new MissingFieldException("Actual final diagnostic field missing: " + name));
            var program = Read<Rewind.Analysis.ProgramAnalysis>("_p");
            var originalBody = Read<HMethod>("_h");


            var views = Read<Dictionary<(int Offset, string TypeKey), HVar>>("_frameVars")
                .Select(p => new { p.Key.Offset, DeclaredTypeKey = p.Key.TypeKey, p.Value.Name, p.Value.Index,
                    Type = p.Value.Type.Key, TypeName = p.Value.Type.DisplayName,
                    OriginalLayoutSize = program.Layouts.SizeOf(p.Value.Type).Size,
                    OriginalLayoutKnown = program.Layouts.SizeOf(p.Value.Type).Known,
                    ProductionCheckSize = Math.Max(1, program.Layouts.SizeOf(p.Value.Type).Size),
                    SurvivesProductionLocals = originalBody.Locals.Contains(p.Value),
                    SurvivesReturnedLocals = body?.Locals.Contains(p.Value) })
                .OrderBy(p => p.Offset).ThenBy(p => p.Type).ToArray();
            var surviving = views.Where(p => p.SurvivesProductionLocals).ToArray();
            var conflicts = new List<object>();
            for (int i = 1; i < surviving.Length; i++)
                if (surviving[i].Offset < (long)surviving[i - 1].Offset + surviving[i - 1].ProductionCheckSize)
                    conflicts.Add(new { Left = surviving[i - 1], Right = surviving[i] });
            using var frames = new FileStream(Path.Combine(_output, _method + ".final-frame201.json.gz"), FileMode.CreateNew, FileAccess.Write);
            using var zipped = new GZipStream(frames, CompressionLevel.Fastest);
            JsonSerializer.Serialize(zipped, new { MethodIndex = _method, SameOriginalRecovery = true,
                AdditionalLift = false, AdditionalRecover = false, BuildRoundsObserved = _rounds,
                BuilderFrameTypesRefined = builder.FrameTypesRefined, Views = views,
                RawCells = Read<Dictionary<int, int>>("_rawCells").OrderBy(p => p.Key)
                    .Select(p => new { Offset = p.Key, Bytes = p.Value }).ToArray(),
                ProductionAdjacentConflictPairs = conflicts,
                RegisteredFrameConflicts = builder.FrameConflicts.Order().ToArray(),
                FinalProblems = body?.Problems.ToArray(), Failure = failure?.ToString() });
        }
        if (_latestIr != null)
        {
            string irPath = Path.Combine(_output, _method + ".post-normalization-ir.txt");
            using var ir = new StreamWriter(new FileStream(irPath, FileMode.CreateNew, FileAccess.Write), new System.Text.UTF8Encoding(false));
            ir.WriteLine("Stage: post-normalization/post-HIR-build BuildRounds observer from the same original recovery; not pre-normalization raw IR.");
            ir.Write(_latestIr);
        }
        string path = Path.Combine(_output, _method + ".same-recovery201.json.gz");
        if (_latest == null)
        {
            // Explicit absence is diagnostic data, never a fabricated graph or
            // an excuse to perform a second Lift or Recover.
            File.WriteAllText(Path.Combine(_output, _method + ".same-recovery201-missing.json"),
                JsonSerializer.Serialize(new { MethodIndex = _method, Address = $"0x{_address:x}",
                    Captured = false, Reason = "Recovery failed before the scoped BuildRounds observer", Failure = failure?.ToString() }) + "\n");
            return;
        }
        using var file = new FileStream(path, FileMode.CreateNew, FileAccess.Write);
        file.Write(_latest);
    }

    public void Dispose()
    {
        if (_disposed) return;
        RecoveryInspection201.Observer = null;
        _latest = null;
        _latestIr = null;
        _latestBuilder = null;
        _disposed = true;
    }
}
