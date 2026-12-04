using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Model;
using Rewind.Output;
using CMethodAttributes = Mono.Cecil.MethodAttributes;
using CTypeAttributes = Mono.Cecil.TypeAttributes;

internal sealed class SharedTailRuntime : IDisposable
{
    private readonly AssemblyDefinition _assembly, _core, _fixtures;
    private readonly TypeDefinition _host;
    private readonly List<SharedTailFixture> _cases = [];
    internal SharedTailRuntime()
    {
        string name = "SharedReferenceAppend_" + Guid.NewGuid().ToString("N");
        _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        _core = AssemblyDefinition.ReadAssembly(typeof(List<>).Assembly.Location);
        _fixtures = AssemblyDefinition.ReadAssembly(typeof(SharedTailRuntimeProbe).Assembly.Location);
        _host = new TypeDefinition("Generated", "Append", CTypeAttributes.Public | CTypeAttributes.Abstract | CTypeAttributes.Sealed,
            _assembly.MainModule.TypeSystem.Object);
        _assembly.MainModule.Types.Add(_host);
    }

    internal void Add(SharedTailFixture f)
    {
        ModuleDefinition module = _assembly.MainModule;
        var method = new MethodDefinition(f.Name, CMethodAttributes.Public | CMethodAttributes.Static, module.TypeSystem.Int32);
        foreach (Type type in new[] { typeof(List<string>), typeof(int), typeof(string[]), typeof(int), typeof(bool) })
            method.Parameters.Add(new ParameterDefinition(module.ImportReference(type)));
        _host.Methods.Add(method);
        TypeDefinition list = _core.MainModule.GetType("System.Collections.Generic.List`1");
        TypeDefinition probe = _fixtures.MainModule.GetType(nameof(SharedTailRuntimeProbe));
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", SharedTailFixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", SharedTailFixture.Private)!.GetValue(emitter)!;
        types.Add(f.Host, _host); types.Add(f.ListDefinition, list); types.Add(f.RuntimeHost, probe);
        methods.Add(f.Caller, method);
        methods.Add(f.Add, list.Methods.Single(m => m.Name == "Add" && !m.IsStatic && m.Parameters.Count == 1));
        methods.Add(f.Count, list.Methods.Single(m => m.Name == "get_Count" && !m.IsStatic && m.Parameters.Count == 0));
        methods.Add(f.Observe, probe.Methods.Single(m => m.Name == nameof(SharedTailRuntimeProbe.Observe)));
        methods.Add(f.Read, probe.Methods.Single(m => m.Name == nameof(SharedTailRuntimeProbe.Read)));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, f.Body);
        Program.Check(error == null, f.Name + ": complete actual BodyEmitter: " + error);
        Program.Check(method.Body.ExceptionHandlers.Count == 0 &&
            method.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "Add") == f.Heads.Length &&
            !method.Body.Instructions.Any(i => i.Operand is FieldReference field && field.DeclaringType.Name.StartsWith("List", StringComparison.Ordinal) ||
                i.Operand is MethodReference called && (called.Name == "AddWithResize" || called.DeclaringType.Name == "__Rewind")) &&
            !method.Body.Variables.Any(v => v.VariableType is ByReferenceType),
            f.Name + ": actual IL has public Adds and no List private access, byref tail or gap surrogate");
        _cases.Add(f);
    }

    internal int Run()
    {
        using var stream = new MemoryStream(); _assembly.Write(stream);
        Type host = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Append", true)!;
        FieldInfo version = typeof(List<string>).GetField("_version", BindingFlags.Instance | BindingFlags.NonPublic)!;
        int cases = 0;
        foreach (SharedTailFixture fixture in _cases)
        {
            MethodInfo method = host.GetMethod(fixture.Name)!;
            int Call(List<string>? target, int arm, string?[]? source, int index, bool skip) =>
                (int)method.Invoke(null, [target, arm, source, index, skip])!;
            foreach (int capacity in new[] { 0, 1, 8 })
            foreach (bool full in new[] { false, true })
            foreach (string? value in new string?[] { null, "", "#comment", new string('x', 37) })
            foreach (int arm in Enumerable.Range(0, fixture.Heads.Length))
            {
                var actual = new List<string>(capacity);
                if (full) for (int i = 0; i < capacity; i++) actual.Add("existing" + i);
                var expected = new List<string>(actual.Capacity); expected.AddRange(actual);
                string?[] source = ["unchosen-left", "unchosen-right", "unchosen-third", "unchosen-fourth"];
                source[arm] = value;
                var old = actual.GetEnumerator(); int beforeVersion = (int)version.GetValue(actual)!;
                SharedTailRuntimeProbe.Reset();
                int result = Call(actual, arm, source, 0, false); expected.Add(value!);
                Program.Check(result == expected.Count && actual.SequenceEqual(expected) && actual.Capacity == expected.Capacity &&
                    ReferenceEquals(actual[^1], value) && (int)version.GetValue(actual)! == unchecked(beforeVersion + 1),
                    fixture.Name + ": reference identity/null, size, capacity and one version increment");
                Program.Check(SharedTailRuntimeProbe.Events.SequenceEqual(Events(fixture, arm, read: true, after: true)),
                    fixture.Name + ": exactly the selected source and original continuation");
                bool invalidated = false; try { old.MoveNext(); } catch (InvalidOperationException) { invalidated = true; }
                Program.Check(invalidated, fixture.Name + ": previous enumerator invalidated once"); cases++;
            }
            foreach (int arm in Enumerable.Range(0, fixture.Heads.Length))
            {
                var target = new List<string>(4) { "original" };
                version.SetValue(target, int.MaxValue); var old = target.GetEnumerator();
                SharedTailRuntimeProbe.Reset(); Call(target, arm, ["a", "b", "c"], 0, false);
                Program.Check((int)version.GetValue(target)! == int.MinValue && target.Count == 2, fixture.Name + ": unchecked version wrap");
                bool invalidated = false; try { old.MoveNext(); } catch (InvalidOperationException) { invalidated = true; }
                Program.Check(invalidated, fixture.Name + ": wrap still invalidates existing enumerator"); cases++;

                target = new List<string>(8) { "unchanged" }; old = target.GetEnumerator();
                int before = (int)version.GetValue(target)!, capacity = target.Capacity;
                SharedTailRuntimeProbe.Reset();
                Program.Check(Call(target, arm, null, int.MaxValue, true) == 1 && target.SequenceEqual(new[] { "unchanged" }) &&
                    target.Capacity == capacity && (int)version.GetValue(target)! == before && old.MoveNext() &&
                    SharedTailRuntimeProbe.Events.SequenceEqual(new[] { "entry", "after" }), fixture.Name + ": unselected source never evaluated"); cases++;

                void Failure(List<string>? list, string?[]? source, int index, Type type, Exception? exact, bool after, string label)
                {
                    int prior = list == null ? 0 : (int)version.GetValue(list)!;
                    int count = list?.Count ?? 0, oldCapacity = list?.Capacity ?? 0;
                    string[] previous = list?.ToArray() ?? [];
                    Exception? caught = null;
                    try { Call(list, arm, source, index, false); }
                    catch (TargetInvocationException e) when (e.InnerException != null) { caught = e.InnerException; }
                    Program.Check(caught != null && (exact == null ? type.IsInstanceOfType(caught) : ReferenceEquals(caught, exact)),
                        fixture.Name + ": " + label + " exception identity/type");
                    Program.Check(SharedTailRuntimeProbe.Events.SequenceEqual(Events(fixture, arm, read: true, after: after)),
                        fixture.Name + ": " + label + " original stop point");
                    if (list != null)
                        Program.Check(list.Count == count + (after ? 1 : 0) &&
                            (int)version.GetValue(list)! == unchecked(prior + (after ? 1 : 0)) &&
                            list.Take(count).SequenceEqual(previous) &&
                            (after ? ReferenceEquals(list[^1], source![index + arm]) : list.Capacity == oldCapacity),
                            fixture.Name + ": " + label + " preserves mutation order");
                    cases++;
                }
                SharedTailRuntimeProbe.Reset();
                Failure(new List<string>(4) { "safe" }, null, 0, typeof(NullReferenceException), null, false, "null source");
                SharedTailRuntimeProbe.Reset();
                Failure(new List<string>(4) { "safe" }, ["short"], 50, typeof(IndexOutOfRangeException), null, false, "source bound");
                SharedTailRuntimeProbe.Reset();
                Failure(null, ["a", "b", "c"], 0, typeof(NullReferenceException), null, false, "null list after source");
                if (fixture.CallsSource)
                {
                    SharedTailRuntimeProbe.Reset(); var sourceFailure = new ApplicationException("source");
                    SharedTailRuntimeProbe.Failure = sourceFailure; SharedTailRuntimeProbe.ThrowAt = "read";
                    Failure(new List<string>(4) { "safe" }, ["a", "b", "c"], 0, typeof(ApplicationException), sourceFailure, false, "source call");
                }
                SharedTailRuntimeProbe.Reset(); var continuationFailure = new ApplicationException("continuation");
                SharedTailRuntimeProbe.Failure = continuationFailure; SharedTailRuntimeProbe.ThrowAt = "after";
                Failure(new List<string>(4) { "safe" }, ["a", "b", "c"], 0, typeof(ApplicationException), continuationFailure, true, "continuation");
            }
        }
        SharedTailRuntimeProbe.Reset();
        return cases;
    }
    private static string[] Events(SharedTailFixture fixture, int arm, bool read, bool after) =>
        new[] { "entry", "arm" + arm }.Concat(read && fixture.CallsSource ? new[] { "read" } : [])
            .Concat(after ? new[] { "after" } : []).ToArray();
    public void Dispose() { _assembly.Dispose(); _core.Dispose(); _fixtures.Dispose(); }
}

public static class SharedTailRuntimeProbe
{
    public static readonly List<string> Events = [];
    public static string? ThrowAt;
    public static Exception? Failure;
    public static void Reset() { Events.Clear(); ThrowAt = null; Failure = null; }
    public static void Observe(string stage)
    { Events.Add(stage); if (ThrowAt == stage) throw Failure ?? new InvalidOperationException(stage); }
    public static string Read(string[] source, int index) { Observe("read"); return source[index]; }
}
