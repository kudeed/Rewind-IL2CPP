using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

/// <summary>Removes only an independently proved unused hidden input of an exact original direct callee.</summary>
public static class DirectMethodInfoInputs
{
    public static int Trim(ProgramAnalysis program, Function function)
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || !ReferenceEquals(function.Regs, RegisterModel.Arm64)) return 0;
        var nativeProof = new NativeMethodInfoReadProof(program);
        int removed = 0;
        foreach (Block block in function.Blocks)
            foreach (Node call in block.Nodes)
            {
                if (call.Dead || call.Op is not (Op.Call or Op.TailCall) ||
                    call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || info.Target == 0) continue;
                if (info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
                    info.Slots.Any(s => s.Kind == ArgSlotKind.Target)) continue;
                // No score-based candidate selection, shared generic target, forwarded extern, or helper contract.
                CallTarget target = program.Resolve(info.Target);
                if (target.Forwarded || target.Helper != null || target.Methods.Count != 1 || target.Insts.Count != 0) continue;
                var method = target.Methods[0];
                if (method.Address != info.Target || method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition ||
                    method.IsAbstract || method.IsVirtual) continue;
                MethodAbi abi = program.Abi.For(method, [], []);
                var certificate = nativeProof.TryProve(method, abi);
                if (certificate == null) continue;
                var expected = ProgramAnalysis.SlotsFrom(abi, function.Regs).Slots
                    ?? throw new InvalidDataException("Exact direct-call ABI certificate has no captured-slot mapping");
                if (!ReferenceEquals(certificate.Abi, abi) || !expected.Contains(certificate.Slot))
                    throw new InvalidDataException("Direct native MethodInfo certificate does not match its original ABI");
                // An incomplete actual managed argument list is not authority to discard its hidden input.
                if (!expected.Where(s => s != certificate.Slot).All(info.Slots.Contains)) continue;
                int hidden = info.Slots.IndexOf(certificate.Slot);
                if (hidden < 0) continue;
                // Preserve all other captured slots, including unknown extras, and every original input node.
                call.In = call.In.Where((_, i) => i != hidden).ToArray();
                info.Slots.RemoveAt(hidden);
                removed++;
            }
        return removed;
    }
}
