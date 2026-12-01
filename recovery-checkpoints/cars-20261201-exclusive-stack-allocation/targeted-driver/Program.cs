using ICSharpCode.Decompiler.Metadata;
using System.IO.Compression;
using System.Reflection;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;
using Mono.Cecil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;

internal static class Program
{
    private static readonly JsonSerializerOptions Json = new() { WriteIndented = true };
    private static int _exitCode;
    private static string Hash(byte[] bytes) => Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
    private static string HashFile(string path) => Hash(File.ReadAllBytes(path));
    private static void Need(bool condition, string reason) { if (!condition) throw new InvalidDataException(reason); }
    private static void Save(string path, object value) => File.WriteAllText(path, JsonSerializer.Serialize(value, Json) + "\n");
    private static ulong Hex(string value) => Convert.ToUInt64(value.StartsWith("0x", StringComparison.Ordinal) ? value[2..] : throw new InvalidDataException("Hexadecimal address required"), 16);
    private static void SaveException(string path, Exception exception)
    {
        using var stream = new FileStream(path + ".gz", FileMode.CreateNew, FileAccess.Write);
        using var gzip = new GZipStream(stream, CompressionLevel.SmallestSize);
        using var writer = new StreamWriter(gzip, new UTF8Encoding(false));
        writer.Write(exception.ToString());
    }

    public static int Main(string[] args)
    {
        Rewind.Analysis.Arm64.A64Lifter.LandingProofTrace = (rva, message) => { if (rva == 0x285F4DCUL) Console.WriteLine($"LANDING_PROOF fn=0x{rva:X} {message}"); };
        Exception? failure = null;
        var worker = new Thread(() => { try { Run(args); } catch (Exception exception) { failure = exception; } }, 1 << 30)
        { Name = "Consolidated284 known native and strict emission failures; one recovery per original method" };
        worker.Start();
        worker.Join();
        if (failure != null) { Console.Error.WriteLine(failure); return 2; }
        return _exitCode;
    }

    private static void Run(string[] args)
    {
        Need(args.Length == 4, "Expected affected-input29472, SHA, runtime-pins29472, SHA");
        Need(HashFile(args[0]) == args[1] && HashFile(args[2]) == args[3], "Frozen driver input changed");
        using var affectedDocument = JsonDocument.Parse(File.ReadAllBytes(args[0]));
        using var runtimeDocument = JsonDocument.Parse(File.ReadAllBytes(args[2]));
        var affected = affectedDocument.RootElement;
        var runtime = runtimeDocument.RootElement;
        Need(affected.GetProperty("schema").GetString() == "native-exclusive-allocation29472-v1", "Wrong typed-emission repair schema");
        Need(affected.GetProperty("selectedRootCount").GetInt32() == 1, "Exact one-root29472 repair count required");
        foreach (var pin in affected.GetProperty("evidencePins").EnumerateArray())
            Need(HashFile(pin.GetProperty("path").GetString()!) == pin.GetProperty("sha256").GetString(), "Original evidence pin drift");
        foreach (var pin in runtime.GetProperty("files").EnumerateArray())
            Need(HashFile(pin.GetProperty("referencePath").GetString()!) == pin.GetProperty("sha256").GetString(), "Frozen runtime reference drift");

        var loaded = new List<object>();
        foreach (var assembly in new[] { typeof(ProgramAnalysis).Assembly, typeof(Il2CppModel).Assembly,
                     typeof(NativeImage).Assembly, typeof(UnityVersion).Assembly, typeof(BodyEmitter).Assembly,
                     typeof(AssemblyDefinition).Assembly }.Distinct())
        {
            string name = assembly.GetName().Name ?? throw new InvalidDataException("Runtime assembly has no name");
            var expected = runtime.GetProperty("files").EnumerateArray().Single(p => p.GetProperty("assembly").GetString() == name);
            string reference = expected.GetProperty("referencePath").GetString()!;
            string want = expected.GetProperty("sha256").GetString()!;
            Need(HashFile(assembly.Location) == want, "Loaded runtime pin mismatch: " + name);
            loaded.Add(new { assembly = name, referencePath = reference, loadedPath = assembly.Location, sha256 = want });
        }
        string root = affected.GetProperty("output").GetString()!;
        Need(root == "/var/tmp/cars-work/cars-recovery-20261130-native29472-r1/native", "Output must be the independent29472 directory");
        Need(!Directory.Exists(root), "Preserve existing native evidence");
        Directory.CreateDirectory(root);
        Save(Path.Combine(root, "runtime-loaded-pins280.json"), loaded);
        byte[] native = File.ReadAllBytes(affected.GetProperty("native").GetProperty("path").GetString()!);
        byte[] metadata = File.ReadAllBytes(affected.GetProperty("metadata").GetProperty("path").GetString()!);
        Need(Hash(native) == affected.GetProperty("native").GetProperty("sha256").GetString(), "Original native image changed");
        Need(Hash(metadata) == affected.GetProperty("metadata").GetProperty("sha256").GetString(), "Original metadata changed");
        var frozen = affected.GetProperty("methods").EnumerateArray().ToDictionary(row => row.GetProperty("index").GetInt32(), row => row.Clone());
        var selectedIndices = frozen.Keys.ToHashSet();
        Need(selectedIndices.SetEquals(new[] { 29472 }), "Exact one-root29472 selection changed");

        foreach (var pair in frozen)
        {
            var row = pair.Value;
            Need((row.GetProperty("assembly").GetString() == "Assembly-CSharp" && row.GetProperty("image").GetString() == "Assembly-CSharp.dll" && row.GetProperty("assemblyIndex").GetInt32() == 2 ||
                  row.GetProperty("assembly").GetString() == "EnvKit" && row.GetProperty("image").GetString() == "EnvKit.dll" && row.GetProperty("assemblyIndex").GetInt32() == 13),
                 "Original Assembly-CSharp module identity required");
            ulong start = Hex(row.GetProperty("nativeAddress").GetString()!);
            ulong end = Hex(row.GetProperty("nativeEnd").GetString()!);
            int offset = row.GetProperty("nativeFileOffset").GetInt32();
            Need(end > start && offset >= 0 && (ulong)offset + end - start <= (ulong)native.Length, "Mapped native range invalid");
            byte[] bytes = native.AsSpan(offset, checked((int)(end - start))).ToArray();
            Need(Hash(bytes) == row.GetProperty("nativeSha256").GetString(), "Complete original mapped native bytes changed: " + pair.Key);
            File.WriteAllBytes(Path.Combine(root, pair.Key + ".original-native-bytes.bin"), bytes);
        }
        Save(Path.Combine(root, "original-input-preflight280.json"), new
        {
            complete = true, modelLoaded = false, selected = selectedIndices.Order().ToArray(),
            originalRangesVerified = true, additionalDiagnosticLift = 0, additionalDiagnosticRecover = 0,
            preNormalizationRawIrCaptured = false,
            rawIrBoundary = "No pre-normalization observer exists in the frozen SDK. Complete original bytes are retained; IR snapshots observe the same BuildRounds after normalization."
        });
        Need(UnityVersion.TryParse("6000.3.11f1", out var version), "Original Unity version invalid");
        var model = Il2CppModel.Load(NativeImage.Load(native, "original"), metadata, version);
        Need(model.Image.PointerSize == 8, "This existing emitter proof requires the original ARM64 pointer width");
        string[] signatures = affected.GetProperty("signaturePins").EnumerateArray().Select(p => p.GetProperty("path").GetString()!).ToArray();
        foreach (var signature in affected.GetProperty("signaturePins").EnumerateArray())
            Need(HashFile(signature.GetProperty("path").GetString()!) == signature.GetProperty("sha256").GetString(), "Helper signature changed");
        Need(signatures.Length > 0, "Original helper signature set missing");
        var discovered = HelperDiscovery.Discover(model, signatures, Console.WriteLine);
        Need(discovered.Kinds >= 20, "Original runtime helpers missing");
        var program = new ProgramAnalysis(model, discovered.Helpers, discovered.Context);
        var proofRejections = new System.Collections.Concurrent.ConcurrentDictionary<string, byte>();
        var typeProofRejections = new System.Collections.Concurrent.ConcurrentDictionary<string, byte>();
        HirBuilder.TypeProofTrace = (index, reason) =>
        {
            if (index is not (29431 or 29472 or 30291 or 30083)) return;
            string key = $"method={index} {reason}";
            if (typeProofRejections.TryAdd(key, 0) && typeProofRejections.Count <= 256)
                Console.Error.WriteLine("TYPE_PROOF " + key);
        };
        var fragmentRejections = new System.Collections.Concurrent.ConcurrentDictionary<string, byte>();
        HirBuilder.FragmentRejectionTrace = (index, address, reason) =>
        {
            if (index is not (28748 or 28749 or 29931)) return;
            if (reason.StartsWith("framevar ") && (index != 29931 ||
                !(reason.StartsWith("framevar offset=-440 ") || reason.StartsWith("framevar offset=-436 ") || reason.StartsWith("framevar offset=-432 ")))) return;
            string key = $"method={index} at=0x{address:X} {reason}";
            if (fragmentRejections.TryAdd(key, 0) && fragmentRejections.Count <= 128)
                Console.Error.WriteLine("FRAGMENT_PROOF " + key);
        };
        NativeMethodInfoReadProof.RejectionTrace = (rootAddress, targetAddress, register, reason) =>
        {
            if (rootAddress != 0x25fe9b0 || register != 3) return;
            string key = $"root=0x{rootAddress:X} target=0x{targetAddress:X} x{register} {reason}";
            if (proofRejections.TryAdd(key, 0) && proofRejections.Count <= 128)
                Console.Error.WriteLine("NATIVE_ARGUMENT_PROOF " + key);
        };
        // Original Session272 fully-shared metadata contract; no definition mutation.
        var sharedByIndex = new Dictionary<int, MethodInst>();
        var sharedProofs = new List<object>();
        foreach (var exact in affected.GetProperty("genericSharing").EnumerateArray())
        {
            int index = exact.GetProperty("index").GetInt32();
            Need(index is 28411 or 28413 && selectedIndices.Contains(index), "Unexpected original shared method");
            var method = model.Methods.Single(m => m.Index == index);
            Need(method.Address == 0 && !method.IsAbstract && AssemblyEmitter.HasIlBody(method) &&
                (method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition), "Original shared definition differs");
            int spec = exact.GetProperty("selectedSpecIndex").GetInt32();
            var candidates = program.InstsOf(method).Where(instance => instance.SpecIndex == spec).ToArray();
            Need(candidates.Length == 1, "Original metadata SpecIndex missing or ambiguous");
            var selectedInstance = candidates[0];
            Need(selectedInstance.Address == Hex(exact.GetProperty("nativeAddress").GetString()!) &&
                selectedInstance.ClassArguments.Select(t => t.DisplayName).SequenceEqual(exact.GetProperty("classArguments").EnumerateArray().Select(t => t.GetString()!)) &&
                selectedInstance.MethodArguments.Select(t => t.DisplayName).SequenceEqual(exact.GetProperty("methodArguments").EnumerateArray().Select(t => t.GetString()!)), "Original fully-shared address/context differs");
            sharedByIndex.Add(index, new MethodInst { Method = method,
                ClassArguments = method.DeclaringType.GenericParameters.Select(p => (TypeSig)model.Sigs.GenericParam(p)).ToArray(),
                MethodArguments = method.GenericParameters.Select(p => (TypeSig)model.Sigs.GenericParam(p)).ToArray(), Address = selectedInstance.Address });
            sharedProofs.Add(new { index, selectedSpecIndex = spec, definitionAddress = "0x0", nativeAddress = $"0x{selectedInstance.Address:x}",
                classArguments = selectedInstance.ClassArguments.Select(t => t.DisplayName).ToArray(), methodArguments = selectedInstance.MethodArguments.Select(t => t.DisplayName).ToArray(),
                contract = "Exact Session272 sharing over this definition's own generic parameters; no metadata mutation" });
        }
        Need(sharedByIndex.Count == 0, "No generic shared roots in this exact one-root repair");
        Save(Path.Combine(root, "generic-native-sharing.json"), sharedProofs);
        ulong BodyAddress(MethodDef method) => sharedByIndex.TryGetValue(method.Index, out var shared) ? shared.Address : method.Address;
        var selected = model.Methods.Where(method => selectedIndices.Contains(method.Index)).OrderBy(method => method.Index).ToArray();
        Need(selected.Length == 1, "Selected metadata definitions missing");
        foreach (var method in selected)
        {
            var row = frozen[method.Index];
            var module = method.DeclaringType.Assembly;
            Need(module.Name == row.GetProperty("assembly").GetString() && module.ImageName == row.GetProperty("image").GetString() && module.Index == row.GetProperty("assemblyIndex").GetInt32() &&
                 method.DeclaringType.ReflectionName == row.GetProperty("type").GetString() &&
                 method.Name == row.GetProperty("name").GetString() && method.Token == Convert.ToUInt32(row.GetProperty("token").GetString()![2..], 16) &&
                 BodyAddress(method) == Hex(row.GetProperty("nativeAddress").GetString()!) &&
                 method.Address == Hex(row.GetProperty("definitionAddress").GetString()!) &&
                 method.IsStatic == row.GetProperty("isStatic").GetBoolean() &&
                 method.ReturnType.DisplayName == row.GetProperty("returnTypeDisplayName").GetString() &&
                 method.GenericParameters.Length == row.GetProperty("genericArity").GetInt32() &&
                 method.DeclaringType.GenericParameters.Length == row.GetProperty("declaringTypeGenericArity").GetInt32() &&
                 !method.IsAbstract && AssemblyEmitter.HasIlBody(method) &&
                 (sharedByIndex.ContainsKey(method.Index) || !method.IsGenericDefinition && !method.DeclaringType.IsGenericDefinition),
                 "Complete original29472 method identity mismatch: " + method.Index);
            Need(method.Parameters.Select(parameter => parameter.Type.DisplayName).SequenceEqual(row.GetProperty("parameterTypes").EnumerateArray().Select(x => x.GetString()!)),
                 "Original parameter signature mismatch: " + method.Index);
            var range = program.RangeOf(BodyAddress(method)) ?? throw new InvalidDataException("Original native function range absent");
            Need(range.Start == BodyAddress(method) && range.End == Hex(row.GetProperty("nativeEnd").GetString()!), "Original complete function range mismatch: " + method.Index);
            Need(Hash(model.Image.Span(range.Start, checked((int)(range.End - range.Start))).ToArray()) == row.GetProperty("nativeSha256").GetString(), "Loaded native image range differs: " + method.Index);
        }
        Save(Path.Combine(root, "metadata-preflight280.json"), new
        {
            complete = true, selected = selected.Select(method => new
            {
                index = method.Index, assembly = method.DeclaringType.Assembly.Name, image = method.DeclaringType.Assembly.ImageName,
                assemblyIndex = method.DeclaringType.Assembly.Index, typeIndex = method.DeclaringType.Index,
                type = method.DeclaringType.ReflectionName, name = method.Name, token = $"0x{method.Token:x8}",
                nativeAddress = $"0x{BodyAddress(method):x}", definitionAddress = $"0x{method.Address:x}", genericShared = sharedByIndex.ContainsKey(method.Index), method.IsStatic,
                returnType = method.ReturnType.Definition?.ReflectionName ?? method.ReturnType.DisplayName,
                parameterTypes = method.Parameters.Select(parameter => parameter.Type.DisplayName).ToArray(),
                parameterNames = method.Parameters.Select(parameter => parameter.Name).ToArray()
            }).ToArray()
        });
        var emitter = new AssemblyEmitter(model);
        emitter.Build();
        foreach (var import in program.PInvokeDeclarations) emitter.SetImport(import);
        var writer = new BodyEmitter(emitter, model) { RawAllocator = program.RawAllocator, TypeFromHandle = program.TypeFromHandle };
        writer.RegisterOriginalArgumentAnalysis(program);
        var visitType = typeof(MethodPipeline).Assembly.GetType("Rewind.Analysis.Recover.FinallyFolding", throwOnError: true)!;
        var visitInfo = visitType.GetMethod("Visit", BindingFlags.Static | BindingFlags.NonPublic, null,
            new[] { typeof(HStmt), typeof(Action<HExpr>) }, null) ?? throw new MissingMethodException("FinallyFolding.Visit");
        var visit = visitInfo.CreateDelegate<Action<HStmt, Action<HExpr>>>();
        bool Compatible(TypeDef actual, TypeDef expected)
        {
            var seen = new HashSet<TypeDef>();
            for (TypeDef? type = actual; type != null && seen.Add(type); type = type.BaseType?.Definition)
                if (ReferenceEquals(type, expected)) return true;
            return false;
        }
        Rewind.Analysis.Passes.StackSplitting.Trace = null;
        Rewind.Analysis.Passes.StackSplitting.Detail = false;
        var rows = new Dictionary<int, JsonObject>();
        var pending = new List<(MethodDef Method, HMethod Body)>();
        int rootRecoverInvocations = 0, extraCompanionRecoverInvocations = 0;
        var rootInvocationCounts = new int[selected.Length];
        RecoveryThreads.Run(program, selected.Length, 1,
            (pipeline, slot) =>
            {
                var method = selected[slot];
                sharedByIndex.TryGetValue(method.Index, out var shared);
                using var diagnostic = new SameRecoveryDiagnostics277(method, shared?.Address ?? method.Address, shared?.ClassArguments ?? [], shared?.MethodArguments ?? [], root);
                HMethod? body = null;
                Exception? error = null;
                try
                {
                    Need(Interlocked.Increment(ref rootInvocationCounts[slot]) == 1, "Selected method recovered more than once");
                    Interlocked.Increment(ref rootRecoverInvocations);
                    body = shared != null ? pipeline.Recover(shared) : pipeline.Recover(method);
                }
                catch (Exception exception) { error = exception; }
                diagnostic.Complete(body, error, retainClean: true);
                return (Body: body, Failure: error);
            },
            (slot, recovered) =>
            {
                var method = selected[slot];
                var receivers = new List<object>();
                string[] problems;
                string[] notes;
                string? failure = null;
                if (recovered.Failure != null)
                {
                    failure = recovered.Failure.ToString();
                    SaveException(Path.Combine(root, method.Index + ".exception.txt"), recovered.Failure);
                    problems = new[] { "PIPELINE_EXCEPTION: " + recovered.Failure.Message };
                    notes = [];
                }
                else
                {
                    var body = recovered.Body ?? throw new InvalidDataException("Selected root returned no body");
                    Need(ReferenceEquals(body.Method, method), "Recovery changed original root identity");
                    Need(body.Locals.Select(v => v.Index).Distinct().Count() == body.Locals.Count &&
                         body.Locals.Select(v => v.Name).Distinct().Count() == body.Locals.Count, "Original local identity collision");
                    foreach (var block in body.Blocks)
                    foreach (var statement in block.Statements)
                        visit(statement, expression =>
                        {
                            if (expression is not HCall { This: { } receiver, Method: { IsStatic: false, DeclaringType: { IsValueType: false, IsInterface: false, IsGenericDefinition: false } expected } } call) return;
                            TypeSig? actual = receiver.Type ?? (receiver as HLocal)?.Variable.Type;
                            if (actual?.Definition is { } definition && !Compatible(definition, expected) || actual is PrimitiveSig { IsValueType: true })
                                receivers.Add(new { callee = call.Method.FullName, actual = actual?.DisplayName, expected = expected.ReflectionName });
                        });
                    string hirText = HirPrinter.Print(body);
                    string hirPath = Path.Combine(root, method.Index + ".hir.txt");
                    File.WriteAllText(hirPath, hirText);
                    string hirHash = Hash(Encoding.UTF8.GetBytes(hirText));
                    Save(Path.Combine(root, method.Index + ".native-address-types276.json"), NativeAddressTypeObserver276.Collect(body));
                    writer.RegisterRecoveredBody(method, body);
                    pending.Add((method, body));
                    problems = body.Problems.Select(problem => problem.ToString()).ToArray();
                    notes = body.Notes.ToArray();
                }
                rows.Add(method.Index, JsonSerializer.SerializeToNode(new
                {
                    index = method.Index, assembly = method.DeclaringType.Assembly.Name, image = method.DeclaringType.Assembly.ImageName, type = method.DeclaringType.ReflectionName,
                    name = method.Name, token = $"0x{method.Token:x8}", nativeAddress = $"0x{BodyAddress(method):x}", definitionAddress = $"0x{method.Address:x}", genericShared = sharedByIndex.ContainsKey(method.Index),
                    nativeEnd = frozen[method.Index].GetProperty("nativeEnd").GetString(),
                    nativeSha256 = frozen[method.Index].GetProperty("nativeSha256").GetString(),
                    isStatic = method.IsStatic, parameterTypes = method.Parameters.Select(p => p.Type.DisplayName).ToArray(),
                    returnType = method.ReturnType.Definition?.ReflectionName ?? method.ReturnType.DisplayName,
                    problems, notes, receiverTypeMismatches = receivers, pipelineFailure = failure,
                    emitError = failure == null ? "PENDING_BATCH_EMISSION" : "RECOVERY_FAILED",
                    historicalStatus = frozen[method.Index].GetProperty("historicalStatus").GetString(),
                    sourceCompilationAccepted = false, formalSourceEdited = false
                })!.AsObject());
                Save(Path.Combine(root, "selected-methods.json"), rows.OrderBy(row => row.Key).Select(row => row.Value).ToArray());
                Console.WriteLine("NATIVE29472_RECOVER index=" + method.Index + " problems=" + problems.Length);
            });

        var cache = pending.ToDictionary(item => item.Method, item => item.Body);
        var requiredBy = new Dictionary<MethodDef, HashSet<string>>();
        var queue = new Queue<MethodDef>();
        var failures = new Dictionary<MethodDef, string>();
        var scanFailures = new List<object>();
        void RequireCompanions(MethodDef caller, HMethod body, bool emittedAsCompanion)
        {
            foreach (var block in body.Blocks)
            foreach (var statement in block.Statements)
                visit(statement, expression =>
                {
                    MethodDef target;
                    string kind;
                    if (expression is HNewObject { NativeArgumentMap: not null } made)
                    {
                        target = made.Constructor; kind = "omitted-original-constructor-formal:" + string.Join(",", made.NativeArgumentMap);
                    }
                    else if (expression is HCall call &&
                             (call.ElidedNativeReceiver || call.NativeArgumentMap != null || emittedAsCompanion && call.ReceiverIndependent))
                    {
                        target = call.Method;
                        kind = call.ElidedNativeReceiver ? "elided-original-receiver" :
                            call.NativeArgumentMap != null ? "omitted-original-first-byref" : "transitive-original-receiver-independent";
                    }
                    else return;
                    Need(ReferenceEquals(caller.DeclaringType.Assembly, target.DeclaringType.Assembly), "Original companion crosses its proven assembly: " + target.FullName);
                    if (!requiredBy.TryGetValue(target, out var callers))
                    {
                        callers = []; requiredBy.Add(target, callers); queue.Enqueue(target);
                    }
                    callers.Add(caller.Index + ":" + caller.FullName + ":" + kind);
                });
        }
        void ScanCompanions(MethodDef caller, HMethod body, bool emittedAsCompanion)
        {
            try { RequireCompanions(caller, body, emittedAsCompanion); }
            catch (Exception exception)
            {
                scanFailures.Add(new { index = caller.Index, error = exception.ToString() });
                SaveException(Path.Combine(root, "companion-scan-" + caller.Index + ".exception.txt"), exception);
            }
        }
        foreach (var item in pending) ScanCompanions(item.Method, item.Body, false);

        var companionPipeline = new MethodPipeline(program);
        var companionScanned = new HashSet<MethodDef>();
        while (queue.TryDequeue(out MethodDef? target))
        {
            if (!companionScanned.Add(target)) continue;
            if (!cache.TryGetValue(target, out HMethod? body))
            {
                try
                {
                    Need((target.DeclaringType.Assembly.Name is "Assembly-CSharp" or "EnvKit") && AssemblyEmitter.HasIlBody(target) &&
                         target.Address != 0 && !target.IsGenericDefinition && !target.DeclaringType.IsGenericDefinition,
                         "Required companion is not a concrete original body: " + target.FullName);
                    extraCompanionRecoverInvocations++;
                    using var diagnostic = new SameRecoveryDiagnostics277(target, target.Address, [], [], root);
                    body = companionPipeline.Recover(target);
                    diagnostic.Complete(body, null, retainClean: true);
                    Need(ReferenceEquals(body.Method, target), "Companion identity changed");
                    cache.Add(target, body);
                    writer.RegisterRecoveredBody(target, body);
                    File.WriteAllText(Path.Combine(root, "companion-" + target.Index + ".hir.txt"), HirPrinter.Print(body));
                }
                catch (Exception exception)
                {
                    failures.Add(target, exception.ToString());
                    SaveException(Path.Combine(root, "companion-" + target.Index + ".exception.txt"), exception);
                    continue;
                }
            }
            if (body.Problems.Count == 0) ScanCompanions(target, body, true);
        }

        var closure = requiredBy.OrderBy(pair => pair.Key.Index).Select(pair =>
        {
            var method = pair.Key;
            var range = program.RangeOf(method.Address);
            cache.TryGetValue(method, out HMethod? body);
            return new
            {
                index = method.Index, assembly = method.DeclaringType.Assembly.Name, type = method.DeclaringType.ReflectionName,
                name = method.Name, token = $"0x{method.Token:x8}", nativeAddress = $"0x{BodyAddress(method):x}", definitionAddress = $"0x{method.Address:x}", genericShared = sharedByIndex.ContainsKey(method.Index),
                nativeEnd = range is { } value ? $"0x{value.End:x}" : null,
                nativeSha256 = range is { } extent ? Hash(model.Image.Span(extent.Start, checked((int)(extent.End - extent.Start))).ToArray()) : null,
                returnType = method.ReturnType.Definition?.ReflectionName ?? method.ReturnType.DisplayName,
                parameterTypes = method.Parameters.Select(parameter => parameter.Type.DisplayName).ToArray(),
                alreadySelectedDeclaration = selectedIndices.Contains(method.Index),
                hirSha256 = body == null ? null : Hash(Encoding.UTF8.GetBytes(HirPrinter.Print(body))),
                problems = body?.Problems.Select(problem => problem.ToString()).ToArray() ?? [],
                failure = failures.GetValueOrDefault(method), requiredBy = pair.Value.Order().ToArray()
            };
        }).ToArray();
        bool companionComplete = queue.Count == 0 && scanFailures.Count == 0 && closure.All(row => row.failure == null && row.problems.Length == 0 && row.hirSha256 != null);
        Save(Path.Combine(root, "companion-dependency-closure280.json"), new
        {
            selectedRootCount = selected.Length, extraCompanionRecoverInvocations,
            extraDependencyCount = closure.Count(row => !row.alreadySelectedDeclaration), dependencies = closure,
            scanFailures, complete = companionComplete, formalSourceEdited = false,
            scope = "Only exact same-assembly original bodies required by selected companion flags; selected roots are cached and never recovered again."
        });
        // Keep incomplete companion closure visible while emitting other roots for this one consolidated result.
        foreach (var item in pending)
        {
            string? error = null;
            try
            {
                error = writer.Emit(item.Method, item.Body);
                var emitted = emitter[item.Method];
                Save(Path.Combine(root, "29472.stack-allocation-proof.json"), StackAllocationProof29472.Check(item.Body, emitted, model.Image, typeProofRejections.Keys.ToArray()));
                Need(emitted.HasBody, "Emitter produced no selected method body");
                var markers = emitted.Body.Instructions.Where(instruction => instruction.Operand is MethodReference called &&
                    called.DeclaringType.Name == "__Rewind").Select(instruction => instruction.ToString()).ToArray();
                var il = new StringBuilder().AppendLine(emitted.FullName);
                foreach (var local in emitted.Body.Variables) il.AppendLine("LOCAL " + local.Index + " " + local.VariableType.FullName);
                foreach (var instruction in emitted.Body.Instructions) il.AppendLine(instruction.ToString());
                foreach (var handler in emitted.Body.ExceptionHandlers)
                    il.AppendLine("EH " + handler.HandlerType + " " + handler.CatchType?.FullName +
                        " try=" + handler.TryStart + ".." + handler.TryEnd + " handler=" + handler.HandlerStart + ".." + handler.HandlerEnd + " filter=" + handler.FilterStart);
                File.WriteAllText(Path.Combine(root, item.Method.Index + ".complete-emitted-il.txt"), il.ToString());
                Save(Path.Combine(root, item.Method.Index + ".emitted-marker-census.json"), markers);
                rows[item.Method.Index]["emittedMarkerCount"] = markers.Length;
                if (markers.Length > 0) error = (error == null ? "" : error + " | ") + "RESIDUAL_RECOVERY_MARKERS: " + string.Join("; ", markers);
            }
            catch (Exception exception)
            {
                error = "BODY_EMISSION_EXCEPTION: " + exception;
                SaveException(Path.Combine(root, item.Method.Index + ".emission-exception.txt"), exception);
            }
            rows[item.Method.Index]["emitError"] = error;
            Console.WriteLine("NATIVE29472_EMIT index=" + item.Method.Index + " result=" + (error ?? "OK"));
        }
        Directory.CreateDirectory(Path.Combine(root, "assemblies"));
        Save(Path.Combine(root, "padding-field-dependencies.json"), emitter.PaddingFieldDependencies);
        Save(Path.Combine(root, "zero-range-dependencies.json"), emitter.ZeroRangeDependencies);
        Save(Path.Combine(root, "methodinfo-proof-rejections.json"), proofRejections.Keys.OrderBy(s => s).ToArray());
        Save(Path.Combine(root, "fragment-proof-rejections.json"), fragmentRejections.Keys.OrderBy(s => s).ToArray());
        Save(Path.Combine(root, "type-proof-rejections.json"), typeProofRejections.Keys.OrderBy(s => s).ToArray());
        var outputAssemblies = new List<object>();
        var originalToEmittedTokens = new List<object>();
        var generatedZeroRangeMethods = new List<object>();
        foreach (var selectedAssembly in selected.Select(method => method.DeclaringType.Assembly).Distinct())
        {
        string outputAssembly = Path.Combine(root, "assemblies/" + selectedAssembly.ImageName);
        emitter.Assemblies.Single(pair => ReferenceEquals(pair.Key, selectedAssembly)).Value.Write(outputAssembly);
        string outputAssemblySha256 = HashFile(outputAssembly);
        outputAssemblies.Add(new { assembly = selectedAssembly.Name, path = outputAssembly, sha256 = outputAssemblySha256 });
        foreach (var method in selected.Where(method => ReferenceEquals(method.DeclaringType.Assembly, selectedAssembly)))
        {
            var output = emitter[method];
            string emittedToken = $"0x{output.MetadataToken.ToUInt32():x8}";
            originalToEmittedTokens.Add(new
            {
                index = method.Index, originalToken = $"0x{method.Token:x8}",
                assembly = selectedAssembly.Name, image = selectedAssembly.ImageName,
                originalTypeIndex = method.DeclaringType.Index, originalType = method.DeclaringType.ReflectionName,
                originalName = method.Name, originalReturnType = method.ReturnType.Key,
                originalParameterTypes = method.Parameters.Select(parameter => parameter.Type.Key).ToArray(),
                emittedToken, emittedSignature = output.FullName, outputAssemblyPath = outputAssembly, outputAssemblySha256
            });
            rows[method.Index]["emittedToken"] = emittedToken;
        }
        foreach (var dependency in emitter.ZeroRangeDependencies.Where(dependency => dependency.Assembly == selectedAssembly.Name))
        {
            var owner = selectedAssembly.Types.Single(type => type.Index == dependency.OriginalTypeIndex);
            var output = emitter[owner].Methods.Single(method => method.Name == dependency.Method);
            generatedZeroRangeMethods.Add(new
            {
                synthetic = true, originalMethodIndex = (int?)null, originalToken = (string?)null,
                assembly = selectedAssembly.Name, ownerOriginalIndex = owner.Index, owner = owner.ReflectionName,
                name = output.Name, emittedToken = $"0x{output.MetadataToken.ToUInt32():x8}",
                emittedSignature = output.FullName, outputAssemblyPath = outputAssembly, outputAssemblySha256
            });
        }
        // Strict IL decompilation is diagnostic only. Wiring still uses the
        // existing explicit FP-boundary exporter and its separate source gate.
        using (var pe = new PEFile(outputAssembly))
        {
            var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(
                outputAssembly, false, pe.Metadata.DetectTargetFrameworkId());
            resolver.AddSearchDirectory("/data/gms/06_il2cpp/dll_default");
            var settings = new ICSharpCode.Decompiler.DecompilerSettings(ICSharpCode.Decompiler.CSharp.LanguageVersion.CSharp9_0)
            {
                ThrowOnAssemblyResolveErrors = false, ShowXmlDocumentation = false,
                UseImplicitMethodGroupConversion = false
            };
            var decompiler = new ICSharpCode.Decompiler.CSharp.CSharpDecompiler(pe, resolver, settings);
            foreach (var item in pending.Where(item => ReferenceEquals(item.Method.DeclaringType.Assembly, selectedAssembly)))
            {
                try
                {
                    var handle = System.Reflection.Metadata.Ecma335.MetadataTokens.EntityHandle(
                        unchecked((int)emitter[item.Method].MetadataToken.ToUInt32()));
                    var tree = decompiler.Decompile(handle);
                    using var text = new StringWriter();
                    tree.AcceptVisitor(new ICSharpCode.Decompiler.CSharp.OutputVisitor.CSharpOutputVisitor(
                        text, settings.CSharpFormattingOptions));
                    string source = text.ToString();
                    File.WriteAllText(Path.Combine(root, item.Method.Index + ".strict-diagnostic.cs.txt"), source);
                    var diagnostics = source.Split('\n').Select((line, number) => new { line, number = number + 1 })
                        .Where(x => x.line.Contains("Expected ", StringComparison.Ordinal) ||
                            x.line.Contains("Unknown result type", StringComparison.Ordinal) ||
                            x.line.Contains("Invalid IL", StringComparison.Ordinal) ||
                            x.line.Contains("Stack underflow", StringComparison.Ordinal) ||
                            x.line.Contains("Incompatible", StringComparison.Ordinal) ||
                            x.line.Contains("__Rewind.", StringComparison.Ordinal) ||
                            x.line.Contains("__frame", StringComparison.Ordinal)).ToArray();
                    rows[item.Method.Index]["strictDiagnostics"] = JsonSerializer.SerializeToNode(diagnostics);
                    rows[item.Method.Index]["strictEmissionClean"] = diagnostics.Length == 0;
                    Console.WriteLine("NATIVE29472_STRICT index=" + item.Method.Index + " diagnostics=" + diagnostics.Length);
                }
                catch (Exception exception)
                {
                    rows[item.Method.Index]["strictEmissionClean"] = false;
                    rows[item.Method.Index]["strictException"] = exception.ToString();
                    SaveException(Path.Combine(root, item.Method.Index + ".strict-exception.txt"), exception);
                }
            }
        }
        }
        Save(Path.Combine(root, "original-to-emitted-token-map.json"), originalToEmittedTokens);
        Save(Path.Combine(root, "generated-zero-range-methods.json"), generatedZeroRangeMethods);
        foreach (var row in rows.Values)
        {
            bool clean = row["problems"]!.AsArray().Count == 0 && row["receiverTypeMismatches"]!.AsArray().Count == 0 &&
                         row["pipelineFailure"] == null && row["emitError"] == null;
            row["nativeDiagnosticClean"] = clean;
            row["sourceCompilationAccepted"] = false;
        }
        int nativeCleanCount = rows.Values.Count(row => row["nativeDiagnosticClean"]!.GetValue<bool>());
        foreach (var row in rows.Values)
            row["consolidatedClean"] = row["nativeDiagnosticClean"]!.GetValue<bool>() &&
                row["strictEmissionClean"] is JsonValue strictValue && strictValue.GetValue<bool>();
        int cleanCount = rows.Values.Count(row => row["consolidatedClean"]!.GetValue<bool>());
        bool invocationCountValid = rootRecoverInvocations == selected.Length && rootInvocationCounts.All(count => count == 1);
        Save(Path.Combine(root, "selected-methods.json"), rows.OrderBy(pair => pair.Key).Select(pair => pair.Value).ToArray());
        Save(Path.Combine(root, "report.json"), new
        {
            complete = invocationCountValid && rows.Count == selected.Length, methods = rows.OrderBy(pair => pair.Key).Select(pair => pair.Value).ToArray(),
            selectedRootCount = selected.Length, rootRecoverInvocations, perRootRecoverCounts = selected.Select((method, slot) => new { index = method.Index, count = rootInvocationCounts[slot] }).ToArray(),
            extraCompanionRecoverInvocations, companionClosureComplete = companionComplete, nativeCleanCount, cleanCount, remainingSelectedCount = selected.Length - cleanCount,
            additionalDiagnosticLift = 0, additionalDiagnosticRecover = 0, preNormalizationRawIrCaptured = false,
            observedIrStage = "Complete same-recovery BuildRounds graph after normalization; initial raw IR was not observed.",
            currentRuntimePinsSha256 = HashFile(args[2]), originalSelectionSha256 = HashFile(args[0]),
            nativeLibrarySha256 = Hash(native), metadataSha256 = Hash(metadata), selectedAssemblies = outputAssemblies,
            paddingFieldDependencies = emitter.PaddingFieldDependencies,
            zeroRangeDependencies = emitter.ZeroRangeDependencies, originalToEmittedTokens, generatedZeroRangeMethods,
            sparseAssemblyOnlySelectedRootsAndRequiredCompanionsRecovered = true, otherMethodsRevalidated = false,
            historicalEvidence = affected.GetProperty("historicalEvidence").Clone(), originalNativeIdentityVerified = true,
            mainGameplayCountsChanged = false, sourceCompiled = false, formalSourceEdited = false, unityExecuted = false,
            nativeEmissionAccepted = invocationCountValid && cleanCount == selected.Length && companionComplete, sourceIntegrationAccepted = false, fullGameComplete = false
        });
        _exitCode = !invocationCountValid || rows.Count != selected.Length ? 2 : cleanCount == selected.Length && companionComplete ? 0 : 1;
        Console.WriteLine("NATIVE29472_FINISHED roots=" + rows.Count + " clean=" + cleanCount + " companionsComplete=" + companionComplete + " exit=" + _exitCode);
    }
}
