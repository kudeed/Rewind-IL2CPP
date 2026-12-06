using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

internal static class AddressCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, runtime = 0, rejectedEmission = 0;
        foreach (string mode in new[] { "byref", "pointer", "frame" })
        {
            var f = new AddressFixture(mode);
            HMethod body = f.Build(); HCall call = f.Target(body);
            Program.Check(body.Problems.Count == 0, mode + " whole pipeline has no gap: " + string.Join("; ", body.Problems));
            Program.Check(call.This?.Type is ByRefSig or PointerSig && call.This is not HOpaque,
                mode + " original receiver address remains a real HIR use");
            Program.Check(call.UnusedAddressReceiver?.IsCurrent(call, f.F.Model) == true, mode + " exact fresh certificate");
            Program.Check(body.Notes.Any(n => n.Contains("receiver-independent retained ")), mode + " production hook reached");
            runtime += AddressRuntime.Verify(f, body); positive++;
        }
        var reference = new AddressFixture("byref", referenceReturn: true);
        var referenceBody = reference.Build();
        Program.Check(referenceBody.Problems.Count == 0 && reference.Target(referenceBody).UnusedAddressReceiver != null,
            "exact closed reference signature reaches production hook");
        runtime += AddressRuntime.Verify(reference, referenceBody); positive++;
        var transitive = new AddressFixture("byref", true);
        var chainBody = transitive.Build();
        Program.Check(chainBody.Problems.Count == 0 && transitive.Target(chainBody).UnusedAddressReceiver != null, "transitive exact native certificate");
        runtime += AddressRuntime.Verify(transitive, chainBody); positive++;
        var nested = new AddressFixture("byref");
        runtime += AddressRuntime.Verify(nested, nested.Build(), true); positive++;

        void Reject(string why, Action<AddressFixture> mutation, string mode = "byref")
        {
            var f = new AddressFixture(mode); mutation(f);
            HMethod h = f.Build();
            Program.Check(!Fixture.Calls(h).Any(c => c.UnusedAddressReceiver != null), why + " has no address permission");
            Program.Check(h.Problems.Count > 0, why + " remains an explicit recovery failure");
            negative++;
        }
        Reject("field ADD has no native null-sensitive access proof", _ => { }, "field");
        Reject("native receiver read", f => f.F.Image.Write(0x1200, 0xaa0003e2));
        Reject("native different target", f => f.F.Image.Transfer(0x1018, 0x1300));
        Reject("native indirect target", f => f.F.Image.Write(0x1018, 0xd63f0000));
        Reject("duplicate exact definition", f => f.F.Model.MethodsByAddress[f.F.Target.Address].Add(f.F.Leaf));
        Reject("target absent from original metadata", f => f.F.Model.Methods[f.F.Target.Index] = f.F.Leaf);
        Reject("owner absent from original metadata", f => f.F.Model.Types[f.F.TargetOwner.Index] = f.Holder);
        Reject("getter name is not proof", f => { f.F.Target.Name = "get_DisplayArchive"; f.F.Image.Write(0x1200, 0xaa0003e2); });
        string? previous = Environment.GetEnvironmentVariable("REWIND_NO_UNUSED_ADDRESS_RECEIVER");
        try
        {
            Environment.SetEnvironmentVariable("REWIND_NO_UNUSED_ADDRESS_RECEIVER", "1");
            Reject("explicit feature disable", _ => { });
        }
        finally { Environment.SetEnvironmentVariable("REWIND_NO_UNUSED_ADDRESS_RECEIVER", previous); }

        void Stale(string why, Action<AddressFixture, HCall> mutation, bool chain = false, bool referenceReturn = false)
        {
            var f = new AddressFixture("byref", chain, referenceReturn); HMethod body = f.Build(); HCall call = f.Target(body);
            Program.Check(call.UnusedAddressReceiver?.IsCurrent(call, f.F.Model) == true, why + " initially proved");
            mutation(f, call);
            Program.Check(call.UnusedAddressReceiver?.IsCurrent(call, f.F.Model) == false, why + " witness invalidated");
            rejectedEmission += AddressRuntime.Verify(f, body, mutate: _ => { }, rejected: "stale unused-address");
            negative++;
        }
        Stale("managed final target", (f, c) => c.Method = f.F.Leaf);
        Stale("target permission identity", (f, c) => c.ReceiverIndependentTarget = f.F.Leaf);
        Stale("native BL target changed", (f, _) => f.F.Image.Transfer(0x1018, 0x1300));
        Stale("native callee now reads receiver", (f, _) => f.F.Image.Write(0x1200, 0xaa0003e2));
        Stale("native callee changed even while unused", (f, _) => f.F.Image.Write(0x1200, 0x52800540));
        Stale("native transitive child changed", (f, _) => f.F.Image.Write(0x1300, 0xaa0003e2), true);
        Stale("native root range changed", (f, _) => f.F.Image.FunctionTable[1] =
            new Rewind.Binary.FunctionRange(0x1200, 0x1208, 0));
        Stale("metadata method token", (f, _) => f.F.Target.Token++);
        Stale("metadata method name", (f, _) => f.F.Target.Name = "RenamedTarget");
        Stale("metadata method flags", (f, _) => f.F.Target.Flags |= MethodDef.Virtual);
        Stale("metadata return type", (f, _) => f.F.Target.ReturnType = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.U4));
        Stale("metadata parameter type", (f, _) => f.F.Target.Parameters[0].Type = f.F.Model.Sigs.Primitive(Il2CppTypeEnum.U4));
        Stale("metadata parameter position", (f, _) => f.F.Target.Parameters[0].Position = 1);
        Stale("metadata declaring type", (f, _) => f.F.Target.DeclaringType = f.Holder);
        Stale("metadata owner token", (f, _) => f.F.TargetOwner.Token++);
        Stale("metadata assembly identity", (f, _) => f.F.TargetOwner.Assembly.Name = "ChangedAssembly");
        Stale("metadata assembly version", (f, _) => f.F.TargetOwner.Assembly.Version = new Version(2, 3, 4, 5));
        Stale("metadata assembly culture", (f, _) => f.F.TargetOwner.Assembly.Culture = "changed");
        Stale("named signature metadata", (f, _) => f.Holder.Name = "ChangedSignatureType", referenceReturn: true);
        Stale("metadata original index", (f, _) => f.F.Model.Methods[f.F.Target.Index] = f.F.Leaf);
        Stale("generic instantiation shares native address", (f, _) => f.F.Model.MethodInsts =
            [new MethodInst { Method = f.F.Target, Address = f.F.Target.Address }]);
        Stale("invocation becomes virtual", (_, c) => c.Virtual = true);
        Stale("field address cannot borrow an existing certificate", (f, c) => c.This =
            new HAddressOf(new HField { Field = f.Payload, Object = new HConst(null, f.Holder.Sig), Type = f.Payload.Type })
                { Type = f.F.Model.Sigs.ByRef(f.Payload.Type) });
        Stale("address-deref cancellation cannot hide a field address", (f, c) =>
        {
            var field = new HField { Field = f.Payload, Object = new HConst(null, f.Holder.Sig), Type = f.Payload.Type };
            var address = new HAddressOf(field) { Type = f.F.Model.Sigs.ByRef(f.Payload.Type) };
            c.This = new HAddressOf(new HDeref(address) { Type = f.Payload.Type }) { Type = address.Type };
        });
        Stale("invocation has alternative target", (f, c) => c.Alternatives.Add(f.F.Leaf));

        // The older context proof may follow an external LDR + B-back island.
        // This new certificate deliberately refuses that un-hashed code closure.
        var island = new AddressFixture();
        island.F.Image.Transfer(0x1200, 0x1480, true);
        island.F.Image.Transfer(0x1484, 0x1204, true);
        foreach (uint load in new[] { 0xf9400020u, 0xf9400040u }) // LDR x0,[x1] / [x2]
        {
            island.F.Image.Write(0x1480, load);
            Program.Check(Rewind.Analysis.Arm64.Arm64ReceiverProof.IsUnused(
                island.F.Analysis.Context, 0x1200, 0x120c),
                "context proof independently accepts the detached returning load island");
            HMethod islandBody = island.Build();
            Program.Check(island.Target(islandBody).UnusedAddressReceiver == null && islandBody.Problems.Count > 0,
                "new exact-byte certificate refuses context-only detached island, including changed island source");
            negative++;
        }

        var copied = new AddressFixture(); HMethod copiedBody = copied.Build(); HCall original = copied.Target(copiedBody);
        var hirCopy = typeof(HCall).Assembly.GetType("Rewind.Analysis.Hir.HirCopy")!
            .GetMethod("Of", BindingFlags.Public | BindingFlags.Static, null,
                [typeof(HExpr), typeof(Func<HExpr, HExpr?>)], null)!;
        var clone = (HCall)hirCopy.Invoke(null, [original, null])!;
        Program.Check(!ReferenceEquals(clone, original) && !ReferenceEquals(clone.This, original.This) &&
            ReferenceEquals(clone.UnusedAddressReceiver, original.UnusedAddressReceiver) &&
            clone.UnusedAddressReceiver!.IsCurrent(clone, copied.F.Model),
            "HIR expression clone retains original address and exact certificate");
        positive++;
        var constructorCopy = typeof(HCall).Assembly.GetType("Rewind.Analysis.Recover.ConstructorFolding")!
            .GetMethod("Copy", BindingFlags.NonPublic | BindingFlags.Static, null,
                [typeof(HExpr), typeof(Dictionary<HVar, HExpr>)], null)!;
        var constructorClone = (HCall)constructorCopy.Invoke(null, [original, new Dictionary<HVar, HExpr>()])!;
        Program.Check(!ReferenceEquals(constructorClone, original) &&
            ReferenceEquals(constructorClone.UnusedAddressReceiver, original.UnusedAddressReceiver) &&
            constructorClone.UnusedAddressReceiver!.IsCurrent(constructorClone, copied.F.Model),
            "constructor expression copy retains exact certificate");
        positive++;
        rejectedEmission += AddressRuntime.Verify(copied, copiedBody, mutate: c => c.UnusedAddressReceiver = null,
            rejected: "address receiver without exact");
        negative++;
        var enclosing = new AddressFixture();
        enclosing.F.TargetOwner.DeclaringType = enclosing.F.Host;
        HMethod enclosingBody = enclosing.Build(); HCall enclosingCall = enclosing.Target(enclosingBody);
        Program.Check(enclosingCall.UnusedAddressReceiver?.IsCurrent(enclosingCall, enclosing.F.Model) == true,
            "nested target metadata initially bound");
        enclosing.F.Host.Name = "ChangedOuterOwner";
        Program.Check(enclosingCall.UnusedAddressReceiver?.IsCurrent(enclosingCall, enclosing.F.Model) == false,
            "enclosing owner metadata is part of original identity");
        rejectedEmission += AddressRuntime.Verify(enclosing, enclosingBody, rejected: "stale unused-address");
        negative++;
        Console.WriteLine($"UNUSED_ADDRESS_RECEIVER_PASS positive={positive} negative={negative} runtime={runtime} rejected_emission={rejectedEmission} checks={Program.Checks}; original_game_hits_not_claimed");
    }
}
