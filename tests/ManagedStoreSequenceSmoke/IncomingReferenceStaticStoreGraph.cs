using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;

// Complete normalized MIR, including the original catch + joined cleanup form.
// All managed statements, field accesses, local types and EH are produced by
// HirBuilder. No target HIR or emitted target IL is supplied by this fixture.
internal sealed class IncomingReferenceStaticStoreGraph
{
    internal readonly IncomingReferenceStaticStoreFixture F = new();
    internal readonly Function Function;
    internal readonly MethodDef Enter, Exit, Stage, Caught;
    internal readonly ModelType Monitor, Observer, Exception;
    internal readonly Node Store, Marker;
    internal const ulong ThrowAddress = 0x9100;
    private const int TakenOffset = -16;

    internal IncomingReferenceStaticStoreGraph()
    {
        Il2CppModel model = F.F.Data.Model;
        TypeSig empty = model.Sigs.Primitive(Il2CppTypeEnum.Void), obj = model.Sigs.Primitive(Il2CppTypeEnum.Object);
        TypeSig boolean = model.Sigs.Primitive(Il2CppTypeEnum.Boolean), i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        ModelType AddType(string ns, string name)
        {
            if (model.FindType(ns + "." + name) is { } existing) return existing;
            ModelType root = model.Types.Single(t => t.ReflectionName == "System.Object");
            var type = new ModelType { Index = model.Types.Length, Namespace = ns, Name = name,
                Assembly = root.Assembly, BaseType = root.Sig, Flags = 1 };
            type.Sig = model.Sigs.TypeDef(type); model.Types = [.. model.Types, type]; type.Assembly.Types.Add(type);
            var names = (Dictionary<string, ModelType>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!.GetValue(model)!;
            names.Add(type.ReflectionName, type); return type;
        }
        Monitor = AddType("System.Threading", "Monitor");
        Observer = AddType("IncomingReferenceStoreFixtures", "Recorder");
        Exception = AddType("System", "Exception");
        MethodDef AddMethod(ModelType owner, string name, ulong address, params TypeSig[] arguments)
        {
            var method = new MethodDef { Index = model.Methods.Length, Name = name, DeclaringType = owner,
                Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot, ReturnType = empty, Address = address,
                Parameters = arguments.Select((t, i) => new ParamDef { Position = i, Name = "p" + i, Type = t }).ToArray() };
            model.Methods = [.. model.Methods, method]; owner.Methods = [.. owner.Methods, method];
            model.MethodsByAddress[address] = [method]; return method;
        }
        Enter = AddMethod(Monitor, "Enter", 0x8100, obj, model.Sigs.ByRef(boolean));
        Exit = AddMethod(Monitor, "Exit", 0x8200, obj);
        Stage = AddMethod(Observer, "Stage", 0x8300, i4);
        Caught = AddMethod(Observer, "Caught", 0x8400, Exception.Sig);
        F.F.Analysis.Helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "proved mark-only")
            { ManagedStoreBarrierOnly = true, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        F.F.Analysis.Helpers.Add(ThrowAddress, new HelperInfo(HelperKind.Throw, 1, true, false, "throw original exception"));

        Function = new Function { Address = 0x1000, End = 0x1900, Regs = RegisterModel.Arm64 };
        Block Block(int scope)
        {
            int index = Function.Blocks.Count;
            var block = new Block { Id = index, Start = 0x1000UL + (ulong)index * 0x100, End = 0x1100UL + (ulong)index * 0x100, Scope = scope };
            Function.Blocks.Add(block); return block;
        }
        Block entry = Block(-1), body = Block(0), normal = Block(-1), cleanup = Block(-1), release = Block(-1),
            errorTest = Block(-1), done = Block(-1), rethrow = Block(-1), handler = Block(1);
        void Edge(Block from, params Block[] targets)
        { foreach (Block target in targets) { from.Succs.Add(target); target.Preds.Add(from); } }
        Edge(entry, handler, body); Edge(body, normal); Edge(normal, cleanup); Edge(handler, cleanup);
        Edge(cleanup, errorTest, release); Edge(release, errorTest); Edge(errorTest, rethrow, done);
        Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = handler.Start });

        Node Param(int register)
        {
            Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params.Add(register, n); return n;
        }
        Node value = Param(Function.Regs.IntArgs[0]), methodInfo = Param(Function.Regs.IntArgs[1]), sp = Param(Function.Regs.StackPointer);
        Node C(long value, VT type = VT.I64) { Node n = Function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
        Node N(Block block, Op op, VT type, params Node[] inputs)
        {
            Node n = Function.NewNode(op, type, block, inputs); n.Addr = block.Start + 4UL * (ulong)block.Nodes.Count;
            block.Nodes.Add(n); return n;
        }
        Node At(Block block, Node basis, int offset) => N(block, Op.Add, VT.I64, basis, C(offset));
        Node Storage(Block block)
        {
            Node n = methodInfo;
            foreach (int offset in new[] { 32, F.F.Analysis.Klass.RgctxData, 24, F.F.Analysis.Klass.StaticFields })
                n = N(block, Op.Load, VT.I64, At(block, n, offset));
            return n;
        }
        Node Call(Block block, MethodDef method, params Node[] arguments)
        {
            Node n = N(block, Op.Call, VT.None, [.. arguments, C(0)]);
            n.Aux = new CallInfo { Target = method.Address,
                Slots = Enumerable.Range(0, arguments.Length + 1).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            return n;
        }

        Node sync = N(entry, Op.Load, VT.I64, At(entry, Storage(entry), 24));
        N(entry, Op.Store, VT.None, At(entry, sp, TakenOffset), C(0, VT.I8));
        Call(entry, Stage, C(0, VT.I32));
        Node enter = N(entry, Op.Idiom, VT.I1); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
        N(entry, Op.Branch, VT.None, enter);

        Call(body, Enter, sync, At(body, sp, TakenOffset));
        Call(body, Stage, C(1, VT.I32));
        Store = N(body, Op.Store, VT.None, At(body, Storage(body), 16), value);
        Marker = N(body, Op.Call, VT.None, At(body, Storage(body), 16));
        Marker.Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Call(body, Stage, C(2, VT.I32)); N(body, Op.Jump, VT.None);
        N(normal, Op.Jump, VT.None);

        Node wrapper = N(handler, Op.Idiom, VT.I64); wrapper.Imm = (long)IdiomKind.CaughtWrapper; wrapper.Aux = 0;
        Node caught = N(handler, Op.Load, VT.I64, wrapper); Call(handler, Caught, caught); N(handler, Op.Jump, VT.None);
        Node error = Function.NewNode(Op.Phi, VT.I64, cleanup, C(0), caught); cleanup.Phis.Add(error);
        Node taken = N(cleanup, Op.Load, VT.I8, At(cleanup, sp, TakenOffset));
        Node none = N(cleanup, Op.CmpEq, VT.I1, N(cleanup, Op.ZExt, VT.I32, taken), C(0, VT.I32));
        N(cleanup, Op.Branch, VT.None, none);
        Call(release, Exit, sync); Call(release, Stage, C(3, VT.I32)); N(release, Op.Jump, VT.None);
        N(errorTest, Op.Branch, VT.None, N(errorTest, Op.CmpNe, VT.I1, error, C(0)));
        N(done, Op.Return, VT.None);
        Node throwing = N(rethrow, Op.Call, VT.None, error);
        throwing.Aux = new CallInfo { Target = ThrowAddress, NoReturn = true, Slots = [new(ArgSlotKind.IntReg, 0)] };
        N(rethrow, Op.Unreachable, VT.None);
    }

    internal HMethod Build()
    {
        var lifted = new LiftedMethod { Method = F.F.Caller, ClassArguments = [F.F.Data.Parameter],
            Abi = F.F.CallerAbi, Function = Function, Normalization = new NormalizeResult() };
        var previous = HirBuilder.OwnParameters; var layouts = F.F.Analysis.Layouts.ReferenceParameters;
        (HirBuilder.OwnParameters, F.F.Analysis.Layouts.ReferenceParameters) = ([F.F.Data.Generic], [F.F.Data.Generic]);
        try
        {
            var builder = new HirBuilder(F.F.Analysis, lifted); HMethod body = builder.Build();
            for (int round = 0; round < 4 && (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined); round++)
            {
                builder = new HirBuilder(F.F.Analysis, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
                body = builder.Build();
            }
            if (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined)
                throw new InvalidOperationException("complete lock graph did not settle");
            return body;
        }
        finally { (HirBuilder.OwnParameters, F.F.Analysis.Layouts.ReferenceParameters) = (previous, layouts); }
    }
}
