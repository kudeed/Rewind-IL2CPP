using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class AddressFixture
{
    internal readonly Fixture F;
    internal readonly string Mode;
    internal readonly bool ReferenceReturn;
    internal readonly TypeDef Holder;
    internal readonly FieldDef Payload;
    internal readonly MethodDef Caller, Receiver, Argument;
    internal readonly Function Function;
    internal readonly Node TargetCall;

    internal AddressFixture(string mode = "byref", bool chain = false, bool referenceReturn = false)
    {
        Mode = mode; ReferenceReturn = referenceReturn; F = new Fixture(chain ? "chain" : "direct");
        var sigs = F.Model.Sigs;
        TypeSig i4 = sigs.Primitive(Il2CppTypeEnum.I4);
        Holder = new TypeDef { Index = 4, Assembly = F.Host.Assembly, Name = "Holder",
            Namespace = "NativeAddressReceiverRuntime", Flags = 1, Sizes = new RawTypeSizes(24, 0, 0, 0) };
        Holder.Sig = sigs.TypeDef(Holder);
        Payload = new FieldDef { Index = 0, DeclaringType = Holder, Name = "Value", Type = i4, Offset = 16, Attrs = 6 };
        Holder.Fields = [Payload];
        TypeSig input = mode switch { "byref" => sigs.ByRef(i4), "pointer" => sigs.Pointer(i4),
            "field" => Holder.Sig, "frame" => i4, _ => throw new ArgumentException(mode) };
        Caller = new MethodDef { Index = 7, DeclaringType = F.Host, Name = "Run", Address = 0x1000,
            Flags = 6 | MethodDef.Static, ReturnType = i4, Parameters =
            [new() { Position = 0, Name = "receiver", Type = input }, new() { Position = 1, Name = "value", Type = i4 }] };
        Receiver = new MethodDef { Index = 8, DeclaringType = F.ProbeOwner, Name = "Receiver", Address = 0x1440,
            Flags = 6 | MethodDef.Static, ReturnType = sigs.ByRef(i4),
            Parameters = [new() { Position = 0, Name = "receiver", Type = sigs.ByRef(i4) }] };
        Argument = new MethodDef { Index = 9, DeclaringType = F.ProbeOwner, Name = "Argument", Address = 0x1460,
            Flags = 6 | MethodDef.Static, ReturnType = i4,
            Parameters = [new() { Position = 0, Name = "value", Type = i4 }] };
        if (referenceReturn)
        {
            Caller.ReturnType = Holder.Sig; Caller.Parameters[1].Type = Holder.Sig;
            foreach (var method in new[] { F.Target, F.Leaf, F.Observe })
            { method.ReturnType = Holder.Sig; method.Parameters[0].Type = Holder.Sig; }
            F.Observe.Name = "ObserveHolder";
            F.Image.Write(0x1200, 0xaa0103e0); F.Image.Write(0x1300, 0xaa0103e0);
        }
        F.Host.Methods = [Caller];
        F.ProbeOwner.Methods = [F.Before, F.After, F.Observe, Receiver, Argument];
        F.Model.Types = [F.Host, F.Host, F.TargetOwner, F.ProbeOwner, Holder];
        F.Model.Methods = [F.Caller, F.Caller, F.Target, F.Leaf, F.Before, F.After, F.Observe, Caller, Receiver, Argument];
        F.Model.Fields = [Payload];
        foreach (var m in new[] { Caller, Receiver, Argument }) F.Model.MethodsByAddress[m.Address] = [m];
        F.Image.FunctionTable[0] = new FunctionRange(0x1000, 0x102c, 0);
        F.Image.Write(0x1000, 0xaa0003f3); F.Image.Write(0x1004, referenceReturn ? 0xaa0103f4u : 0x2a0103f4u);
        F.Image.Transfer(0x1008, F.Before.Address);
        F.Image.Write(0x100c, mode == "field" ? 0x91004260u : mode == "frame" ? 0xb81e03f3u : 0xaa1303e0u);
        F.Image.Write(0x1010, mode == "frame" ? 0xd10083e0u : 0xd503201fu);
        F.Image.Write(0x1014, referenceReturn ? 0xaa1403e1u : 0x2a1403e1u); F.Image.Transfer(0x1018, F.Target.Address);
        F.Image.Write(0x101c, referenceReturn ? 0xaa0003f3u : 0x2a0003f3u); F.Image.Transfer(0x1020, F.After.Address);
        F.Image.Write(0x1024, referenceReturn ? 0xaa1303e0u : 0x2a1303e0u); F.Image.Write(0x1028, 0xd65f03c0);

        var block = new Block { Id = 0, Start = 0x1000, End = 0x102c };
        Function = new Function { Address = 0x1000, End = 0x102c, Regs = RegisterModel.Arm64, Blocks = [block] };
        Node Param(int register)
        {
            Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register;
            Function.Params[register] = n; return n;
        }
        Node N(Op op, VT type, ulong pc, params Node[] inputs)
        {
            Node n = Function.NewNode(op, type, block, inputs); n.Addr = pc; block.Nodes.Add(n); return n;
        }
        Node Constant(long value, VT type = VT.I64)
        { Node n = Function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
        Node Call(MethodDef target, ulong pc, params Node[] inputs)
        {
            Node n = N(Op.Call, VT.None, pc, inputs);
            n.Aux = new CallInfo { Target = target.Address,
                Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            return n;
        }
        Node first = Param(0), value = Param(1);
        Call(F.Before, 0x1008, Constant(0));
        Node receiver = first;
        if (mode == "field") receiver = N(Op.Add, VT.I64, 0x100c, first, Constant(16));
        else if (mode == "frame")
        {
            Node stack = Param(Function.Regs.StackPointer);
            receiver = N(Op.Add, VT.I64, 0x100c, stack, Constant(-32));
            N(Op.Store, VT.None, 0x100c, receiver, first);
        }
        TargetCall = Call(F.Target, 0x1018, receiver, value, Constant(0));
        Node result = N(Op.Proj, VT.I64, 0x1018, TargetCall); result.Imm = CallResult.IntReturn;
        Call(F.After, 0x1020, Constant(0));
        N(Op.Return, VT.None, 0x1028, result);
    }

    internal HMethod Build() => new HirBuilder(F.Analysis, new LiftedMethod
    {
        Method = Caller, Function = Function, Abi = F.Analysis.Abi.For(Caller, [], []),
        Normalization = new NormalizeResult()
    }).Build();

    internal HCall Target(HMethod body) => Fixture.Calls(body).Single(c => ReferenceEquals(c.Method, F.Target));
}
