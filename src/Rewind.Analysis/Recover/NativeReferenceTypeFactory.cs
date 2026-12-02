using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// A postcondition only: the complete original factory call still executes. Its normal return is an
// instance of the incoming runtime Type when that Type is known to describe a reference class.
internal sealed class NativeReferenceTypeFactory(ProgramAnalysis program)
{
    private static readonly ConditionalWeakTable<ProgramAnalysis, NativeReferenceTypeFactory> Cache = new();
    private readonly Dictionary<MethodDef, bool> _answers = [];

    internal static bool Preserves(ProgramAnalysis program, MethodDef method) => Cache.GetValue(program, p => new(p)).Preserves(method);

    private bool Preserves(MethodDef method)
    {
        lock (_answers)
        {
            if (_answers.TryGetValue(method, out bool found)) return found;
            _answers[method] = false;
            try { return _answers[method] = Check(method); }
            catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
            {
                _answers.Remove(method);
                throw new InvalidOperationException($"Runtime type factory proof failed for {method.FullName} at 0x{method.Address:X}", e);
            }
        }
    }

    private bool Check(MethodDef factory)
    {
        TypeDef? obj = program.Model.FindType("System.Object"), type = program.Model.FindType("System.Type");
        TypeDef? activator = program.Model.FindType("System.Activator"), nullable = program.Model.FindType("System.Nullable");
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.Format != ImageFormat.Elf ||
            obj == null || type == null || activator == null || nullable == null ||
            !ReferenceEquals(type.Assembly, obj.Assembly) || !ReferenceEquals(activator.Assembly, obj.Assembly) ||
            !ReferenceEquals(nullable.Assembly, obj.Assembly) || factory.Address == 0 || !factory.IsStatic ||
            factory.GenericParameters.Length != 0 || factory.DeclaringType.GenericParameters.Length != 0 ||
            factory.Parameters is not [var input] || !ReferenceEquals(input.Type.Definition, type) || !Object(factory.ReturnType)) return false;
        CallTarget registered = program.Resolve(factory.Address);
        if (registered.Helper != null || registered.Forwarded || registered.Insts.Count != 0 ||
            registered.Methods.Count != 1 || !ReferenceEquals(registered.Methods[0], factory)) return false;
        MethodAbi abi = program.Abi.For(factory, [], []);
        if (!abi.Known || (abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer) || abi.Return != ReturnKind.Integer || abi.ReturnBuffer != null ||
            abi.Params.Where(p => p.Role == ParamRole.Argument).ToArray() is not
                [ { Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 } ]) return false;
        FunctionRange? range = program.RangeOf(factory.Address);
        if (range is not { Chained: false } bound || bound.Start != factory.Address || bound.End <= bound.Start ||
            bound.End - bound.Start > 4096 || program.Model.Image is not ElfImage elf ||
            !elf.TryGetLsdaFreeUnwindRange(factory.Address, out FunctionRange native) || native.Chained ||
            native.Start != bound.Start || native.End != bound.End) return false;
        Function raw = program.NewLifter().Lift(factory.Address);
        if (!UnusedReceiverProof.CompleteBody(raw, factory.Address, abi, false, range, program.Model.Image) ||
            !raw.Params.TryGetValue(raw.Regs.IntArgs[0], out Node? incoming) ||
            !raw.Params.TryGetValue(raw.Regs.StackPointer, out Node? sp)) return false;
        Node[] nodes = raw.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
        if (nodes.Length > 2048 || nodes.Any(n => n.Dead)) return false;
        var calls = new Dictionary<Node, MethodDef>();
        foreach (Node node in nodes)
        {
            if (node.Op == Op.Store && (node.In.Length != 2 ||
                !StackAddress(node.In[0], sp) && !(node.In[1].Type == VT.I8 && node.In[0].IsConst && node.In[1].IsConstValue(1)))) return false;
            if (node.Op is not (Op.Call or Op.TailCall)) continue;
            if (node.Aux is not CallInfo info || info.Intrinsic != null || info.Slots.Count != node.In.Length ||
                info.Slots.Distinct().Count() != info.Slots.Count) return false;
            if (!info.Indirect && program.Helpers.At(info.Target) is { } helper)
            {
                if (node.Op == Op.TailCall || helper.Kind is not (HelperKind.MetadataInit or HelperKind.ClassInit or
                    HelperKind.ClassInitSlow or HelperKind.ThrowNullReference)) return false;
                // Initialization is retained, but it is never allowed to receive or publish the Type.
                for (int i = 0; i < helper.IntArgs; i++)
                    if (At(node, i) is { } argument && Contains(argument, incoming, [])) return false;
                continue;
            }
            MethodDef? called = info.Indirect ? VirtualTypeQuery(node, incoming, type) : DirectMethod(info.Target);
            if (called == null || !ReferenceEquals(called.DeclaringType.Assembly, obj.Assembly) || called.GenericParameters.Length != 0 ||
                !(Create(called) || Underlying(called) || TypeQuery(called))) return false;
            MethodAbi calledAbi = program.Abi.For(called, [], []);
            if (!calledAbi.Known || (calledAbi.UsesFullySharedRuntime || calledAbi.UsesFullySharedReturnBuffer) || calledAbi.ReturnBuffer != null ||
                calledAbi.Params.Any(p => p.Pass != PassKind.Integer || p.Count != 1 || p.Position is < 0 or > 7)) return false;
            calls.Add(node, called);
        }
        bool returned = false;
        foreach (Block block in raw.Blocks)
        {
            Node? term = block.Terminator;
            if (term?.Op == Op.TailCall)
            {
                if (!FactoryCall(term)) return false;
                returned = true;
            }
            else if (term?.Op == Op.Return)
            {
                if (term.In.Length == 0 || !FactoryValue(term.In[0], [])) return false;
                returned = true;
            }
        }
        return returned;

        bool Object(TypeSig signature) => signature is PrimitiveSig { Element: Il2CppTypeEnum.Object } || ReferenceEquals(signature.Definition, obj);
        bool Create(MethodDef method) => ReferenceEquals(method.DeclaringType, activator) && method.Name == "CreateInstance" &&
            method.IsStatic && Object(method.ReturnType) && method.Parameters is [var t, var nonPublic] &&
            ReferenceEquals(t.Type.Definition, type) && nonPublic.Type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean };
        bool Underlying(MethodDef method) => ReferenceEquals(method.DeclaringType, nullable) && method.Name == "GetUnderlyingType" &&
            method.IsStatic && ReferenceEquals(method.ReturnType.Definition, type) && method.Parameters is [var t] && ReferenceEquals(t.Type.Definition, type);
        bool TypeQuery(MethodDef method) => ReferenceEquals(method.DeclaringType, type) &&
            (method.Name == "get_IsGenericType" && !method.IsStatic && method.IsVirtual && method.Parameters.Length == 0 &&
                method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean } ||
             method.Name == "GetGenericTypeDefinition" && !method.IsStatic && method.IsVirtual && method.Parameters.Length == 0 &&
                ReferenceEquals(method.ReturnType.Definition, type) ||
             method.Name == "GetTypeFromHandle" && method.IsStatic && method.Parameters is [var handle] &&
                handle.Type.Definition is { FullName: "System.RuntimeTypeHandle" } handleType &&
                ReferenceEquals(handleType.Assembly, obj.Assembly) && ReferenceEquals(method.ReturnType.Definition, type) ||
             method.Name == "op_Equality" && method.IsStatic && method.Parameters.Length == 2 &&
                method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean } &&
                method.Parameters.All(p => ReferenceEquals(p.Type.Definition, type)));
        bool FactoryCall(Node call) => calls.TryGetValue(call, out MethodDef? method) && Create(method) &&
            At(call, 0) is { } supplied && TypeSource(supplied, []);
        bool FactoryValue(Node value, HashSet<Node> seen)
        {
            if (seen.Count > 64 || !seen.Add(value)) return false;
            if (value is { Op: Op.Proj, Imm: CallResult.IntReturn, In: [var source] }) return FactoryCall(source);
            return value.Op == Op.Phi && value.In.Length != 0 && value.In.All(n => FactoryValue(n, new(seen)));
        }
        bool TypeSource(Node value, HashSet<Node> seen)
        {
            if (ReferenceEquals(value, incoming)) return true;
            if (seen.Count > 64 || !seen.Add(value)) return false;
            if (value.Op == Op.Phi) return value.In.Length != 0 && value.In.All(n => TypeSource(n, new(seen)));
            // UnderlyingType(referenceType) is null. Activator(null, ...) cannot return normally,
            // so this arm contributes no counterexample; its original calls/exceptions stay intact.
            return value is { Op: Op.Proj, Imm: CallResult.IntReturn, In: [var source] } &&
                calls.TryGetValue(source, out MethodDef? method) && Underlying(method) &&
                At(source, 0) is { } argument && TypeSource(argument, seen);
        }
    }

    private MethodDef? DirectMethod(ulong address)
    {
        CallTarget target = program.Resolve(address);
        return !target.Forwarded && target.Helper == null && target.Insts.Count == 0 && target.Methods.Count == 1 &&
            target.Methods[0].Address == address ? target.Methods[0] : null;
    }

    private MethodDef? VirtualTypeQuery(Node call, Node incoming, TypeDef type)
    {
        if (call.Aux is not CallInfo { Indirect: true } info || info.Slots.Count == 0 || info.Slots[0].Kind != ArgSlotKind.Target ||
            !ReferenceEquals(At(call, 0), incoming) || call.In[0] is not { Op: Op.Load, Type: VT.I64, Aux: null, In: [var address] } ||
            !Offset(address, out Node klass, out long offset) ||
            klass is not { Op: Op.Load, Type: VT.I64, Aux: null, In: [var owner] } || !ReferenceEquals(owner, incoming) ||
            offset < program.Klass.VTable || (offset - program.Klass.VTable) % 16 != 0 ||
            At(call, 1) is not { Op: Op.Load, Type: VT.I64, Aux: null, In: [var metadata] } ||
            !Offset(metadata, out Node descriptorClass, out long descriptorOffset) || !ReferenceEquals(klass, descriptorClass) || descriptorOffset != offset + 8) return null;
        long slot = (offset - program.Klass.VTable) / 16;
        MethodDef[] methods = type.Methods.Where(m => !m.IsStatic && m.IsVirtual && m.HasSlot && m.Slot == slot &&
            m.GenericParameters.Length == 0 && m.Parameters.Length == 0 && m.Name is "get_IsGenericType" or "GetGenericTypeDefinition").ToArray();
        return methods is [var method] ? method : null;
    }

    private static Node? At(Node call, int register)
    {
        if (call.Aux is not CallInfo info || info.Slots.Count != call.In.Length) return null;
        for (int i = 0; i < info.Slots.Count; i++)
            if (info.Slots[i] == new ArgSlot(ArgSlotKind.IntReg, register)) return call.In[i];
        return null;
    }
    private static bool Offset(Node value, out Node basis, out long offset)
    {
        basis = null!; offset = 0;
        if (value.Op != Op.Add || value.In.Length != 2) return false;
        for (int i = 0; i < 2; i++)
            if (value.In[i].IsConst) { basis = value.In[1 - i]; offset = IrBuilder.SImm(value.In[i]); return true; }
        return false;
    }
    private static bool StackAddress(Node value, Node sp)
    {
        for (int depth = 0; depth < 16; depth++)
        {
            if (ReferenceEquals(value, sp)) return true;
            if (!Offset(value, out Node next, out _)) return false;
            value = next;
        }
        return false;
    }
    private static bool Contains(Node value, Node input, HashSet<Node> seen)
    {
        if (ReferenceEquals(value, input)) return true;
        if (!seen.Add(value)) return false;
        if (seen.Count > 128) return true;
        return value.In.Any(n => Contains(n, input, seen));
    }
}
