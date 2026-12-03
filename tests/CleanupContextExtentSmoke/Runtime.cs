using Rewind.Analysis.Ir;

// Execute the COMPLETE MIR before/after StackSplitting. The cleanup remains an
// opaque, effectful call. This oracle is not a claim that BodyEmitter can emit the
// original unresolved helper; it checks the pass's memory, EH, producer and lane
// preservation under a concrete full cleanup contract.
internal static class Runtime
{
    internal sealed record Scenario(int State, bool Matching, string? ThrowAt, int Progress);
    internal sealed class View { internal int Order = 9; internal bool A = true, B = true; internal float Progress; }
    internal sealed class Request { internal int Id = 7; }
    internal sealed class Fault(Exception original) : Exception { internal readonly Exception Original = original; }
    internal sealed record Result(object? First, object? Second, ulong FirstBits, ulong SecondBits,
        int Order, bool A, bool B, float Progress, object? ReturnLow, object? ReturnHigh,
        Exception? Caught, string[] Events, object[] Captures);

    internal static Result Run(Fixture fixture, Scenario scenario, View view, Request request, object high, Exception fault)
    {
        const long self = 0x100000, wrapper = 0x200000;
        var memory = new Dictionary<long, object> { [self] = scenario.State, [self + 24] = view, [self + 40] = request };
        var values = new Dictionary<Node, object> { [fixture.Sp] = 0L, [fixture.Self] = self };
        var calls = new Dictionary<Node, object[]>(); var events = new List<string>();
        var observed = new List<(object Ref, ulong Bits)>(); var captures = new List<object>();
        object? returnLow = null, returnHigh = null; Exception? pending = null, caught = null;
        var handlers = fixture.Function.TryGates().ToDictionary(p => p.Region, p => p.Gate.Succs[0]);
        object Get(Node n) => n.IsConst ? n.Type == VT.I32 ? unchecked((int)n.Imm) : n.Imm : values[n];
        long Pointer(Node n) => Convert.ToInt64(Get(n));
        void Effect(string name)
        {
            events.Add(name);
            if (scenario.ThrowAt == name) throw new Fault(fault);
        }
        object[] Invoke(Node n)
        {
            var info = (CallInfo)n.Aux!; object[] args = n.In.Select(Get).ToArray();
            if (info.Target == Fixture.Observe)
            {
                long at = Convert.ToInt64(args[0]);
                observed.Add((memory[at], unchecked((ulong)Convert.ToInt64(memory[at + 8]))));
                events.Add("observe:" + observed.Count); return [];
            }
            if (info.Target == Fixture.BodyEffect) { Effect("body"); return []; }
            if (info.Target == Fixture.ReturnEffect) { returnLow = args[0]; returnHigh = args[1]; events.Add("return-lanes"); return []; }
            if (info.Target == Fixture.CatchEffect) { caught = (Exception)args[0]; events.Add("catch"); return []; }
            if (info.Target != Fixture.Root) throw new InvalidOperationException("unknown test call target");
            captures.AddRange(args.Skip(1));
            long root = Convert.ToInt64(args[0]); events.Add("cleanup-enter");
            int state = Convert.ToInt32(memory[Convert.ToInt64(memory[root + 8])]);
            long stateObject = Convert.ToInt64(memory[Convert.ToInt64(memory[root + 16])]);
            var held = (View)memory[Convert.ToInt64(memory[root + 24])];
            var selected = (Request)memory[stateObject + 40];
            if (state < 0 && selected.Id == (scenario.Matching ? selected.Id : selected.Id + 1))
            {
                held.A = false; held.B = false; held.Order = -1; events.Add("heap-writes");
                Effect("order"); Effect("progress"); held.Progress = scenario.Progress;
                Effect("close");
            }
            object pendingValue = memory[root];
            if (pendingValue is Exception exception) throw new Fault(exception);
            if (Convert.ToInt64(pendingValue) != 0) throw new InvalidOperationException("unexpected pending context value");
            events.Add("cleanup-return"); return [0L, high];
        }
        Block? block = fixture.Function.Entry; int steps = 0;
        while (block != null)
        {
            if (++steps > 128) throw new InvalidOperationException("test MIR did not terminate");
            Block active = block; block = null;
            try
            {
                foreach (Node n in active.Nodes.Where(n => !n.Dead))
                    switch (n.Op)
                    {
                        // StackSplitting inserts offset constants into the live block.
                        case Op.Const when n.Type is VT.I32 or VT.I64: values[n] = Get(n); break;
                        case Op.Add: values[n] = checked(Pointer(n.In[0]) + Pointer(n.In[1])); break;
                        case Op.Load: values[n] = memory[Pointer(n.In[0])]; break;
                        case Op.Store: memory[Pointer(n.In[0])] = Get(n.In[1]); break;
                        case Op.Call: calls[n] = Invoke(n); break;
                        case Op.Proj:
                            values[n] = calls[n.In[0]][n.Imm == CallResult.IntReturn ? 0 : n.Imm == CallResult.IntReturn2 ? 1 :
                                throw new InvalidOperationException("unhandled physical return lane")]; break;
                        case Op.Idiom when n.Imm == (long)IdiomKind.TryEntry: values[n] = false; break;
                        case Op.Idiom when n.Imm == (long)IdiomKind.CaughtWrapper:
                            memory[wrapper] = pending ?? throw new InvalidOperationException("handler entered without an exception"); values[n] = wrapper; break;
                        case Op.Branch: block = active.Succs[(bool)Get(n.In[0]) ? 0 : 1]; break;
                        case Op.Jump: block = active.Succs.Single(); break;
                        case Op.Return: block = null; break;
                        default: throw new InvalidOperationException("unsupported MIR operation " + n.Op);
                    }
            }
            catch (Fault thrown)
            {
                pending = thrown.Original;
                int scope = active.Scope;
                while (scope >= 0 && (scope & 1) != 0) scope = fixture.Function.TryRegions[scope >> 1].Outer;
                if (scope < 0) throw;
                block = handlers[scope >> 1];
            }
        }
        if (observed.Count != 2) throw new InvalidOperationException("both original lifetimes must be observed");
        return new Result(observed[0].Ref, observed[1].Ref, observed[0].Bits, observed[1].Bits,
            view.Order, view.A, view.B, view.Progress, returnLow, returnHigh, caught, events.ToArray(), captures.ToArray());
    }
}
