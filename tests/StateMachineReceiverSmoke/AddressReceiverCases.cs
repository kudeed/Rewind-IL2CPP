using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class AddressReceiverCases
{
    internal static void Run()
    {
        // Retain the established widening/downcast exclusions; this new gate
        // must not turn a base-typed object into an invalid-address finding.
        ReceiverCompatibilityCases.Run();
        var f = new ReceiverFixture(Shape.NoGuard);
        var builder = new HirBuilder(f.Analysis, new LiftedMethod
        {
            Method = f.Caller, Abi = f.Analysis.Abi.For(f.Caller, [], []),
            Function = f.Function, Normalization = new NormalizeResult()
        });
        MethodInfo require = typeof(HirBuilder).GetMethod("RequireCompatibleInstanceReceiver", ReceiverFixture.Private)!;
        var body = (HMethod)typeof(HirBuilder).GetField("_h", ReceiverFixture.Private)!.GetValue(builder)!;
        int retained = 0, refused = 0;
        void Case(string name, HExpr receiver, TypeSig expected, bool keep)
        {
            var method = new MethodDef { Index = 100, Name = "Use", DeclaringType = expected.Definition!,
                Flags = 6, ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void) };
            f.Call.Addr += 4;
            int before = body.Problems.Count;
            HExpr result = (HExpr)require.Invoke(builder, [f.Call, method, expected, receiver])!;
            if (keep)
            {
                Program.Check(ReferenceEquals(result, receiver) && body.Problems.Count == before,
                    name + ": preserve the existing receiver expression and its own contract");
                retained++;
            }
            else
            {
                Program.Check(result is HOpaque { Text: "unproven_receiver", Remark: false } gap &&
                    gap.Operands.Length == 1 && ReferenceEquals(gap.Operands[0], receiver) &&
                    body.Problems.Count == before + 1,
                    name + ": an address is not an implicitly loaded object or a cast");
                refused++;
            }
        }
        TypeSig reference = f.Model.Sigs.ByRef(f.Owner.Sig);
        Case("ordinary object", new HArg(0) { Type = f.Owner.Sig }, f.Owner.Sig, true);
        var objectLocal = new HVar { Index = 0, Name = "objectSnapshot", Type = f.Owner.Sig };
        Case("ordinary object local", new HLocal(objectLocal) { Type = objectLocal.Type }, f.Owner.Sig, true);
        Case("explicit native reference load", new HDeref(new HArg(0) { Type = reference }) { Type = f.Owner.Sig },
            f.Owner.Sig, true);
        var value = new TypeDef { Index = 20, Name = "ValueReceiver", Namespace = "AddressReceiverFixture",
            Assembly = f.Owner.Assembly, IsValueType = true, Flags = 1 | TypeDef.SequentialLayout };
        value.Sig = f.Model.Sigs.TypeDef(value);
        Case("value-type this byref", new HArg(-1) { Type = f.Model.Sigs.ByRef(value.Sig) }, value.Sig, true);
        Case("address of expected reference", new HArg(0) { Type = reference }, f.Owner.Sig, false);
        var local = new HVar { Index = 1, Name = "mergedAddress", Type = reference };
        Case("phi address of expected reference", new HLocal(local) { Type = local.Type }, f.Owner.Sig, false);
        Case("address of unrelated reference", new HArg(0) { Type = f.Model.Sigs.ByRef(f.StateMachine.Sig) },
            f.Owner.Sig, false);
        Case("native pointer to expected reference", new HArg(0) { Type = f.Model.Sigs.Pointer(f.Owner.Sig) },
            f.Owner.Sig, false);
        Case("native byte pointer", new HArg(0) { Type = f.Model.Sigs.Pointer(f.Model.Sigs.Primitive(Il2CppTypeEnum.U1)) },
            f.Owner.Sig, false);
        Program.Check(body.Blocks.Count == 0 && body.Locals.Count == 0,
            "pure argument/local guard checks add no evaluation or side effects");

        Pipeline(incomingAddress: false);
        Pipeline(incomingAddress: true);
        Console.WriteLine($"ADDRESS_RECEIVER_GUARD_PASS retained={retained} refused={refused} pipelines=2 original_hits_claimed=0");
    }

    private static void Pipeline(bool incomingAddress)
    {
        // The old NoGuard target killed x0 before use and is now correctly
        // covered by the unused-address proof. Keep this negative's NoGuard
        // caller graph, but make its native callee actually dereference x0.
        var f = new ReceiverFixture(Shape.NoGuard, readReceiver: true);
        var read = A64Decoder.Decode(f.Image.U32(ReceiverFixture.Target + 4), ReceiverFixture.Target + 4);
        Program.Check(read.Op == A64Op.Ldr && read.Rn == 0 &&
            !Arm64ReceiverProof.IsUnused(f.Image, ReceiverFixture.Target, ReceiverFixture.Target + 20),
            "address-negative callee reads native x0 before any kill and cannot grant an unused-receiver proof");
        Node address;
        if (incomingAddress)
        {
            f.Caller.Parameters = [new ParamDef { Position = 0, Name = "address", Type = f.Model.Sigs.ByRef(f.Owner.Sig) }];
            address = f.Function.NewNode(Op.Param, VT.I64, null); address.Imm = 1; f.Function.Params[1] = address;
        }
        else
        {
            Node offset = f.Function.NewNode(Op.Const, VT.I64, null); offset.Imm = f.OwnerField.Offset;
            address = f.Function.NewNode(Op.Add, VT.I64, f.Guard, f.Self, offset);
            address.Addr = f.Guard.Start + 0x20;
            f.Guard.Nodes.Insert(f.Guard.Nodes.IndexOf(f.Guard.Terminator!), address);
        }
        f.Call.In[0] = address;
        f.Normalize();
        Node original = f.Call.In[0];
        HMethod body = f.Build();
        List<HExpr> expressions = Program.Expressions(body);
        HCall[] target = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Callee)).ToArray();
        Program.Check(ReferenceEquals(f.Call.In[0], original) && target.Length == 1 &&
            target[0].ReceiverIndependentTarget == null &&
            target[0].This is HOpaque { Text: "unproven_receiver", Remark: false },
            "production pipeline retains the original call and refuses the non-object native receiver");
        Program.Check(body.Problems.Any(p => p.StartsWith("unproven instance receiver at ", StringComparison.Ordinal)),
            "address receiver failure is explicit before emission");
        Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Before)) == 1 &&
            expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.After)) == 1,
            "surrounding observable calls remain once and in their original HIR program");
        Program.Check(!expressions.OfType<HTypeExpr>().Any(t => t.Op == HTypeOp.CastClass),
            "neither a class cast nor an invented receiver hides the address");
    }
}
