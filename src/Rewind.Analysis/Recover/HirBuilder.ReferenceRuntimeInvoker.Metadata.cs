using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This prepass runs before ProcessBlock. Never Eval, Peek or Decompose a future
    // value here: even a rejected candidate must leave its ordinary HIR meaning alone.
    private readonly Dictionary<Node, SMethod> _referenceInvokerLoads = [];

    private static bool ReferenceInvokerOffset(Node address, out Node basis, out long offset)
    {
        basis = address; offset = 0;
        for (int depth = 0; depth < 8; depth++)
        {
            if (basis.Dead || basis.Type != VT.I64) return false;
            if (basis.Op != Op.Add) return true;
            if (basis.Aux != null || basis.Imm != 0 || basis.In.Length != 2) return false;
            Node next, constant;
            if (basis.In[1].Op == Op.Const) (next, constant) = (basis.In[0], basis.In[1]);
            else if (basis.In[0].Op == Op.Const) (next, constant) = (basis.In[1], basis.In[0]);
            else return false;
            if (constant is not { Type: VT.I64, Dead: false, Aux: null, In.Length: 0 }) return false;
            try { offset = checked(offset + IrBuilder.SImm(constant)); }
            catch (OverflowException) { return false; }
            basis = next;
        }
        return false;
    }

    private SMethod? ReferenceInvokerMethod(Node root)
    {
        var cache = new Dictionary<Node, Sem?>();
        var active = new HashSet<Node>();
        var origins = new Dictionary<SRgctx, (GenericParam[] Classes, GenericParam[] Methods)>();
        int budget = 256;
        Sem? Visit(Node node)
        {
            if (cache.TryGetValue(node, out Sem? cached)) return cached;
            if (node.Dead || node.Type != VT.I64 || --budget < 0 || active.Count >= 32 || !active.Add(node)) return null;
            Sem? result = null;
            if (node is { Op: Op.SlotValue, In.Length: 0, Aux: null }) result = SlotSem(node);
            else if (node.Op == Op.Param) result = MetadataFieldEntryDescriptor(node);
            else if (node.Op == Op.Phi)
            {
                if (node.Block is { } block && block.Phis.Contains(node) && node.In.Length is > 0 and <= 128 &&
                    node.In.Length == block.Preds.Count)
                    foreach (Node input in node.In)
                    {
                        Sem? value = Visit(input);
                        if (!MetadataPhiJoin.Known(value) || result != null && !MetadataPhiJoin.Same(result, value!))
                        { result = null; break; }
                        result ??= value;
                    }
            }
            else if (node is { Op: Op.Load, In.Length: 1, Aux: null })
            {
                if (LateMethodRefSlot.Resolve(_m.Image, node, _m.ResolveUsageSlot) is { } usage)
                    result = UsageSem(usage);
                else if (ReferenceInvokerOffset(node.In[0], out Node basis, out long offset) && offset >= 0 && offset % _ptr == 0)
                    switch (Visit(basis))
                    {
                        case SMethod descriptor when MetadataFieldMethodContext(descriptor, out TypeSig[] contextClasses, out TypeSig[] contextMethods):
                        {
                            int klassAt = (_m.Version >= MetaVersion.V29_0 ? 4 : 3) * _ptr;
                            if (offset == klassAt)
                                result = new SKlass(contextClasses.Length == 0 ? descriptor.Method.DeclaringType.Sig :
                                    _m.Sigs.GenericInst(descriptor.Method.DeclaringType, contextClasses));
                            else if (offset == klassAt + 3 * _ptr && contextMethods.Length != 0)
                            {
                                var context = new SRgctx(_m.RgctxOf(descriptor.Method.DeclaringType.Assembly.ImageName,
                                    descriptor.Method.Token), contextClasses, contextMethods);
                                origins[context] = (descriptor.Method.DeclaringType.GenericParameters, descriptor.Method.GenericParameters);
                                result = context;
                            }
                            break;
                        }
                        case SKlass klass when offset == _p.Klass.RgctxData:
                        {
                            if (MetadataSelfType(klass.Type) is GenericInstSig instance &&
                                instance.Arguments.Length == instance.Definition.GenericParameters.Length && MetadataFieldType(instance))
                            {
                                var context = new SRgctx(_m.RgctxOf(instance.Definition.Assembly.ImageName,
                                    instance.Definition.Token), instance.Arguments, []);
                                origins[context] = (instance.Definition.GenericParameters, []);
                                result = context;
                            }
                            break;
                        }
                        case SRgctx context when offset / _ptr < context.Items.Count && origins.TryGetValue(context, out var owner):
                        {
                            RgctxItem item = context.Items[(int)(offset / _ptr)];
                            if (item.Kind == RgctxKind.Class && item.Type != null &&
                                MetadataFieldContextType(item.Type, owner.Classes, owner.Methods))
                            {
                                TypeSig type = _m.Sigs.Substitute(item.Type, context.ClassArguments, context.MethodArguments);
                                if (MetadataFieldType(type)) result = new SKlass(type);
                            }
                            else if (item.Kind == RgctxKind.Method && item.Method is { } method &&
                                method.ClassArguments.Length == method.Method.DeclaringType.GenericParameters.Length &&
                                method.MethodArguments.Length == method.Method.GenericParameters.Length &&
                                method.ClassArguments.Concat(method.MethodArguments).All(a =>
                                    MetadataFieldContextType(a, owner.Classes, owner.Methods)))
                            {
                                TypeSig[] classes = method.ClassArguments.Select(a =>
                                    _m.Sigs.Substitute(a, context.ClassArguments, context.MethodArguments)).ToArray();
                                TypeSig[] methods = method.MethodArguments.Select(a =>
                                    _m.Sigs.Substitute(a, context.ClassArguments, context.MethodArguments)).ToArray();
                                if (classes.Concat(methods).All(a => MetadataFieldType(a)))
                                    result = new SMethod(method.Method, new MethodInst { SpecIndex = -1, Method = method.Method,
                                        ClassArguments = classes, MethodArguments = methods });
                            }
                            break;
                        }
                    }
            }
            active.Remove(node);
            if (!MetadataPhiJoin.Known(result)) result = null;
            cache[node] = result;
            return result;
        }
        return Visit(root) as SMethod;
    }

    private TypeSig? ReferenceInvokerReceiverType(Node receiver)
    {
        if (receiver is { Op: Op.Param, Type: VT.I64, Dead: false } && _fn.Params.Values.Contains(receiver) &&
            _sem.TryGetValue(receiver, out Sem? meaning) && meaning is SVal { Expr: HArg argument } &&
            DispatchOperandType(argument) is { } declared) return declared;
        // The native ShopListPool path reads its receiver from one exact static field.
        // Prove only the field's declared type; normal block processing still evaluates
        // and captures that read at its original instruction before the call.
        if (receiver is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
            !ReferenceInvokerOffset(receiver.In[0], out Node statics, out long fieldOffset) ||
            fieldOffset is < 0 or > int.MaxValue ||
            statics is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
            !ReferenceInvokerOffset(statics.In[0], out Node klass, out long staticOffset) ||
            staticOffset != _p.Klass.StaticFields || MetadataFieldOwnerType(klass) is not { Definition: { } owner } type)
            return null;
        var fields = _p.Layouts.Statics(type).Where(f => f.Offset == fieldOffset && f.Size == 8).Take(2).ToArray();
        if (fields.Length != 1) return null;
        var field = fields[0];
        return field.Field.IsStatic && !field.Field.IsLiteral && !field.Field.IsThreadStatic &&
            ReferenceEquals(field.Field.DeclaringType, owner) &&
            MetadataFieldContextType(field.Field.Type, owner.GenericParameters, []) && MetadataFieldType(field.Type)
            ? field.Type : null;
    }

    private bool ReferenceInvokerPrivateCell(Node result)
    {
        return ReferenceInvokerOffset(result, out Node basis, out long cell) &&
            _fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(basis, sp) &&
            cell is >= -1048576 and <= -8 && (cell & 7) == 0;
    }
}
