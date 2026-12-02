using Rewind.Analysis.Recover;
int recomputed = 0;
var cache = new BoundedRecoveryDictionary<(string Method, int Depth), object>(2);
object first = cache.GetOrAdd(("method", -1), _ => { recomputed++; return new object(); });
if (!ReferenceEquals(first, cache.GetOrAdd(("method", -1), _ => throw new Exception("Unexpected recompute"))))
    throw new Exception("A cached immutable result changed.");
cache.GetOrAdd(("method", 0), new object());
cache.GetOrAdd(("other", 0), new object());
if (cache.Count > 2 || cache.ContainsKey(("method", -1))) throw new Exception("Completed old entry was not evicted.");
object again = cache.GetOrAdd(("method", -1), _ => { recomputed++; return new object(); });
if (recomputed != 2 || ReferenceEquals(first, again)) throw new Exception("Evicted body was not recomputed.");
if (!cache.ContainsKey(("other", 0))) throw new Exception("Independent depth key was lost too soon.");
Parallel.For(0, 20000, i => cache.GetOrAdd(("parallel" + i, i % 4), new object()));
if (cache.Count > 2) throw new Exception("Concurrent insertion escaped the cache bound.");
bool propagated = false;
try { cache.GetOrAdd(("failure", 0), _ => throw new InvalidOperationException("analysis failure")); }
catch (InvalidOperationException e) when (e.Message == "analysis failure") { propagated = true; }
if (!propagated || cache.ContainsKey(("failure", 0))) throw new Exception("Failed computation was hidden or cached.");
Console.WriteLine("PASS: bounded completed entries, depth keys, immutable hits, exact recomputation, parallel pressure, exception propagation.");
