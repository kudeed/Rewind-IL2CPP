using System.Reflection;
using System.Text;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;

internal static class UnusedMethodInfoInterfaceDiagnostic
{
    internal static string Describe(UnusedMethodInfoInterfaceCases.Case c, HirBuilder builder, HMethod body,
        int captured, int trimmed)
    {
        var text = new StringBuilder(); text.AppendLine($"captured={captured} trimmed={trimmed}");
        if (!builder.ChosenCalls.TryGetValue(c.Consumer, out var selected))
            return text.AppendLine("consumer has no ChosenCalls entry").ToString();
        var abi = selected.Abi;
        text.AppendLine($"chosen={selected.Method.FullName} shift={selected.Shift} return={abi.Return}/{abi.ReturnSize}");
        text.AppendLine(string.Join("; ", abi.Params.Select(p => $"{p.Role}@{p.Position} {p.Pass} size{p.Size} count{p.Count} {p.Type?.DisplayName}")));
        object? Invoke(string name, params object?[] args) => typeof(UnusedMethodInfoInput)
            .GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic)!.Invoke(null, args);
        try
        {
            text.AppendLine("signature=" + Invoke("ExactSignature", c.F.Model, c.ConsumerMethod, abi));
            object?[] inputs = [c.Consumer, abi, -1];
            text.AppendLine("inputs=" + Invoke("ExactInputs", inputs) + " metadataIndex=" + inputs[2]);
            text.AppendLine("pure=" + Invoke("PureCapturedPhi", c.F.Function, c.Metadata));
            text.AppendLine("returns=" + Invoke("ReturnLanes", c.F.Function, c.Consumer, abi));
            var metadataChecks = new List<Func<bool>>();
            text.AppendLine("metadata=" + Invoke("CaptureMetadata", c.F.Model, c.ConsumerMethod, abi, metadataChecks) +
                " checks=" + metadataChecks.Count + " false=" + string.Join(',', metadataChecks.Select((f, i) => (f, i)).Where(p => !p.f()).Select(p => p.i)));
            foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements).Where(s => s.Address == c.Consumer.Addr))
            {
                HCall? call = statement switch { HEval e => e.Expression as HCall, HAssign a => a.Value as HCall, _ => null };
                text.AppendLine($"statement={statement.GetType().Name} call={call?.Method.FullName} type={call?.Type?.DisplayName} this={call?.This?.GetType().Name}/{call?.This?.Type?.DisplayName}");
                if (call == null) continue;
                var checks = new List<Func<bool>>();
                text.AppendLine("invocation=" + Invoke("CaptureInvocation", c.F.Model, body, c.Consumer, c.ConsumerMethod, statement, call, checks) +
                    " checks=" + checks.Count + " false=" + string.Join(',', checks.Select((f, i) => (f, i)).Where(p => !p.f()).Select(p => p.i)));
            }
            text.AppendLine("unique=" + Invoke("UniqueDefinition", c.F.Model, c.ConsumerMethod.Address, c.ConsumerMethod));
            foreach (ulong at in new[] { c.ConsumerMethod.Address, UnusedMethodInfoInterfaceCases.ThrowAddress })
            {
                var code = Invoke("CaptureCode", c.F.Analysis, at) as Func<bool>;
                text.AppendLine($"code@{at:X}={(code == null ? "null" : code().ToString())} functionStart={c.F.Analysis.Context.IsFunctionStart(at)} ranges={c.Image.FunctionTable.Count(r => r.Start == at)} range={c.F.Analysis.RangeOf(at)} helper={c.F.Analysis.Helpers.At(at)}");
            }
            if (c.F.Analysis.RangeOf(c.ConsumerMethod.Address) is { } range && abi.Params.FirstOrDefault(p => p.Role == ParamRole.MethodInfo) is { } metadata)
                text.AppendLine("native=" + Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(c.F.Analysis.Context, range.Start, range.End,
                    (byte)metadata.Position, abi.Return == ReturnKind.Integer ? 1u : 0u, at => c.F.Analysis.Helpers.At(at) is
                        { IntArgs: 0, FloatArgs: 0, NoReturn: true, ReturnsValue: false,
                          Kind: HelperKind.ThrowNullReference or HelperKind.ThrowIndexOutOfRange }));
            text.AppendLine("BL=" + Arm64ReceiverProof.ExactDirectTransfer(c.Image, c.Consumer.Addr, c.ConsumerMethod.Address, false));
        }
        catch (Exception error) { text.AppendLine("diagnostic=" + error); }
        return text.ToString();
    }
}
