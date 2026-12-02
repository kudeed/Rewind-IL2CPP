using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>The proof is taken from the complete raw lift, never from IR whose arguments were pruned.</summary>
internal static class UnusedReceiverProof
{
    internal static bool Accepts(Function raw, ulong address, int register, MethodAbi abi, bool hasLandingPad, FunctionRange? range, NativeImage image)
        => Accepts(raw, address, register, abi, hasLandingPad, range, image, null);

    internal static bool Accepts(Function raw, ulong address, int register, MethodAbi abi, bool hasLandingPad,
        FunctionRange? range, NativeImage image, Func<Node, int, bool>? forwardedThis)
    {
        if (register < 0 || !CompleteBody(raw, address, abi, hasLandingPad, range, image)) return false;
        if (!raw.Params.TryGetValue(register, out Node? entry)) return true;

        // A64Lifter.ReturnValues captures all possible return registers even for a void method. These are
        // not machine reads. Only the return lanes the actual ABI consumes can observe an incoming value.
        // Phi nodes are SSA plumbing. A direct call may forward the same receiver only when its exact
        // this slot has its own complete unused-entry proof; every other call input remains a use.
        bool Returned(int index) => abi.Return switch
        {
            ReturnKind.Void or ReturnKind.Buffer => false,
            ReturnKind.Integer or ReturnKind.StructInRegister => index == 0,
            ReturnKind.StructInRegisterPair => index is 0 or 3,
            ReturnKind.Float => index == 1,
            ReturnKind.Double => index is 1 or 2,
            ReturnKind.FloatAggregate => index is not (0 or 3), // conservatively keep every FP return lane
            _ => true,
        };
        Node[] nodes = raw.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
        var pending = new Queue<Node>();
        var seen = new HashSet<Node>();
        pending.Enqueue(entry);
        while (pending.TryDequeue(out Node? value))
        {
            if (!seen.Add(value)) continue;
            foreach (Node user in nodes)
                for (int i = 0; i < user.In.Length; i++)
                {
                    if (!ReferenceEquals(user.In[i], value)) continue;
                    if (user.Op == Op.Phi) pending.Enqueue(user);
                    else if (user.Op == Op.Call && forwardedThis?.Invoke(user, i) == true) continue;
                    else if (user.Op != Op.Return || Returned(i)) return false;
                }
        }
        return true;
    }

    internal static bool CompleteBody(Function raw, ulong address, MethodAbi abi, bool hasLandingPad,
        FunctionRange? range, NativeImage image) =>
        range is { Chained: false } bound && bound.Start == address && bound.End > address &&
        raw.End >= bound.End && raw.Blocks.All(b => b.Start >= bound.Start && b.End <= bound.End) &&
        !hasLandingPad && raw.Address == address && abi.Known && raw.Blocks.Count != 0 &&
        raw.Problems.Count == 0 && raw.TryRegions.Count == 0 && raw.Blocks.All(b => b.Scope == -1) &&
        ReferenceEquals(raw.Regs, RegisterModel.Arm64) && CompleteReturnControl(raw, image);

    // The raw lifter represents RET as ReturnValues(), without its branch register. Validate those
    // control dependencies directly before treating any raw return input as ABI-dead. Register moves
    // into LR otherwise disappear as SSA aliases, and pointer-authenticating hints can have hidden inputs.
    private static bool CompleteReturnControl(Function raw, NativeImage image)
    {
        if (image.Arch != CpuArch.Arm64) return false;
        foreach (Block block in raw.Blocks)
        {
            if ((block.Start & 3) != 0 || (block.End & 3) != 0 || block.End < block.Start ||
                block.End - block.Start > int.MaxValue ||
                !image.TrySpan(block.Start, (int)(block.End - block.Start), out _)) return false;
            for (ulong at = block.Start; at < block.End; at += 4)
            {
                A64Instruction i = A64Decoder.Decode(image.U32(at), at);
                if (i.Op is A64Op.Invalid or A64Op.Unknown) return false;
                if (i.Op == A64Op.Ret && (i.Rn != 30 || i.Word != 0xD65F03C0)) return false;
                // Authenticated register branches have modifier registers not represented by the lifter.
                if (i.Op == A64Op.Br && (i.Word & 0xFFFFFC1F) != 0xD61F0000 ||
                    i.Op == A64Op.Blr && (i.Word & 0xFFFFFC1F) != 0xD63F0000) return false;
                if (i.Op == A64Op.Nop && i.Word != 0xD503201F &&
                    (i.Word & 0xFFFFFF3F) != 0xD503241F) return false; // ordinary NOP or BTI only
                // An address update is a GP write even when the load itself targets a vector register.
                if (i.Rn == 30 && i.Mode is A64Mode.PreIndex or A64Mode.PostIndex) return false;
                bool writesLr = A64Cfg.Writes(i, 30) ||
                    (i.Op is A64Op.Cas or A64Op.Casp) && i.Ra == 30;
                if (!writesLr || i.Op is A64Op.Bl or A64Op.Blr) continue;
                // Ordinary 64-bit loads restore LR. If their address or stored data derives from x0,
                // the raw use graph below sees that real memory operation and rejects it independently.
                if (i.Op is A64Op.Ldr or A64Op.Ldp && !i.Vector && i.Size == 8 && !i.Signed) continue;
                return false;
            }
        }
        return true;
    }

    // ContainsGenericParameter alone does not reject a bare generic TypeDefSig. Check the complete
    // signature form, including types nested in arrays or pointers, with a bounded recursive proof.
    internal static bool ClosedSignature(TypeSig type, int budget = 32)
    {
        if (budget <= 0) return false;
        return type switch
        {
            PrimitiveSig => true,
            TypeDefSig t => t.Definition.GenericParameters.Length == 0,
            GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length &&
                g.Arguments.All(a => ClosedSignature(a, budget - 1)),
            SzArraySig a => ClosedSignature(a.ElementType, budget - 1),
            ArraySig a => ClosedSignature(a.ElementType, budget - 1),
            PointerSig p => ClosedSignature(p.ElementType, budget - 1),
            ByRefSig r => ClosedSignature(r.ElementType, budget - 1),
            _ => false,
        };
    }

    internal static bool ClosedTarget(CallTarget target, MethodDef method) =>
        target.Helper == null && !target.Forwarded && target.Insts.Count == 0 &&
        target.Methods.Count == 1 && ReferenceEquals(target.Methods[0], method) && method.Address != 0 &&
        !method.IsStatic && !method.IsVirtual && method.Name != ".ctor" &&
        (method.Flags & MethodDef.Abstract) == 0 && !method.DeclaringType.IsValueType &&
        !method.DeclaringType.IsInterface && method.GenericParameters.Length == 0 &&
        method.DeclaringType.GenericParameters.Length == 0 && ClosedSignature(method.ReturnType) &&
        method.Parameters.All(p => ClosedSignature(p.Type));
}
