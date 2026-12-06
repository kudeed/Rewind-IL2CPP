using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    internal static int Checks;
    internal static void Check(bool pass,string why){Checks++;if(!pass)throw new Exception(why);}
    static void Main(string[] args)
    {
        if (args.SequenceEqual(new[] { "--v17-address-receiver-only" })) { AddressCases.Run(); return; }
        if (args.Length != 0) throw new ArgumentException("unknown test selection");
        IndexThrowCases.Run();
        int positive=0,negative=0,runtime=0;
        foreach(var mode in new[]{("chain",false,false),("direct",false,false),("chain",true,false),("chain",false,true),("void",false,false)})
        {
            var f=new Fixture(mode.Item1,mode.Item2,mode.Item3);
            Check(f.Gate(),"exact native target gate "+mode);
            var body=f.Build();var call=Fixture.Calls(body).Single(c=>ReferenceEquals(c.Method,f.Target));
            Check(body.Problems.Count==0,"whole caller has no recovery gap: "+string.Join("; ",body.Problems));
            Check(call.This is HConst{Value:null} && ReferenceEquals(call.ReceiverIndependentTarget,f.Target),"retains original zero receiver with exact direct permission");
            if(f.Kind=="chain")
            {
                HMethod target=f.Build(f.Target);HCall leaf=Fixture.Calls(target).Single(c=>ReferenceEquals(c.Method,f.Leaf));
                Check(leaf.This is HArg{Index:-1} && ReferenceEquals(leaf.ReceiverIndependentTarget,f.Leaf),"transitive this receiver has its own exact native proof");
            }
            runtime+=WholeRuntime.Verify(f,body,false);positive++;
        }
        var identity=new Fixture();runtime+=WholeRuntime.Verify(identity,identity.Build(),true);
        void Reject(string name,Action<Fixture> mutate,Func<Fixture,bool>? probe=null)
        {
            var f=new Fixture();mutate(f);Check(!(probe??(x=>x.Gate()))(f),name);negative++;
        }
        Reject("native caller target mismatch",f=>f.Image.Transfer(0x1010,0x1204));
        Reject("native indirect transfer",f=>f.Image.Write(0x1010,0xd63f0000));
        Reject("wrong transfer kind",f=>f.Image.Transfer(0x1010,0x1200,true));
        Reject("direct callee reads incoming receiver",f=>f.Image.Write(0x1200,0xaa0003e2));
        Reject("transitive child reads receiver",f=>f.Image.Write(0x1300,0xaa0003e2));
        Reject("recursive native dependency",f=>f.Image.Transfer(0x1200,0x1200));
        Reject("unknown child call",f=>f.Image.Transfer(0x1200,0x1450));
        Reject("static target",f=>f.Target.Flags|=MethodDef.Static);
        Reject("virtual target",f=>f.Target.Flags|=MethodDef.Virtual);
        Reject("abstract target",f=>f.Target.Flags|=MethodDef.Abstract);
        Reject("constructor target",f=>f.Target.Name=".ctor");
        Reject("value owner",f=>f.TargetOwner.IsValueType=true);
        Reject("interface owner",f=>f.TargetOwner.Flags|=0x20);
        Reject("generic owner",f=>f.TargetOwner.GenericParameters=[new GenericParam{Index=0,Position=0,OwnerType=f.TargetOwner}]);
        Reject("generic method",f=>f.Target.GenericParameters=[new GenericParam{Index=0,Position=0,OwnerMethod=f.Target}]);
        Reject("class arguments",_=>{},f=>f.Gate(classArgs:[f.Model.Sigs.Primitive(Il2CppTypeEnum.I4)]));
        Reject("method arguments",_=>{},f=>f.Gate(methodArgs:[f.Model.Sigs.Primitive(Il2CppTypeEnum.I4)]));
        Reject("actual virtual dispatch",_=>{},f=>f.Gate(virtualCall:true));
        Reject("ambiguous dispatch list",_=>{},f=>f.Gate(alternatives:[f.Target]));
        Reject("receiver override",_=>{},f=>f.Gate(receiverOverride:f.Zero));
        Reject("shifted ABI",_=>{},f=>f.Gate(shift:1));
        Reject("ambiguous native definition",f=>f.Model.MethodsByAddress[f.Target.Address].Add(f.Leaf));
        Reject("different native definition",f=>f.Model.MethodsByAddress[f.Target.Address]=[f.Leaf]);
        Reject("missing native definition",f=>f.Model.MethodsByAddress.Remove(f.Target.Address));
        Reject("zero native address",f=>f.Target.Address=0);
        Reject("IR target mismatch",f=>((CallInfo)f.TargetCall.Aux!).Target=0x1204);
        Reject("IR indirect target",f=>((CallInfo)f.TargetCall.Aux!).Indirect=true);
        Reject("IR noreturn target",f=>((CallInfo)f.TargetCall.Aux!).NoReturn=true);
        Reject("duplicate ABI slot",f=>((CallInfo)f.TargetCall.Aux!).Slots[1]=((CallInfo)f.TargetCall.Aux!).Slots[0]);
        Reject("slot arity mismatch",f=>((CallInfo)f.TargetCall.Aux!).Slots.RemoveAt(0));
        Reject("dead call",f=>f.TargetCall.Dead=true);
        Reject("unrelated IR operation",f=>f.TargetCall.Op=Op.Load);
        Reject("wrong architecture",f=>f.Image.WrongArch());
        foreach(string variable in new[]{"REWIND_NO_NATIVE_NULL_RECEIVER","REWIND_NO_RECEIVER_PROOF","REWIND_NO_TRANSITIVE_RECEIVER"})
        {
            string? old=Environment.GetEnvironmentVariable(variable);
            try{Environment.SetEnvironmentVariable(variable,"1");Check(!new Fixture().Gate(),"opt out "+variable);negative++;}
            finally{Environment.SetEnvironmentVariable(variable,old);}
        }
        foreach(string change in new[]{"narrow-zero","nonleaf-zero","zero-aux","nonzero"})
        {
            var f=new Fixture();
            if(change=="narrow-zero")f.Zero.Type=VT.I32;
            if(change=="nonleaf-zero")f.Zero.In=[new Node{Op=Op.Const,Type=VT.I64}];
            if(change=="zero-aux")f.Zero.Aux=new object();
            if(change=="nonzero")f.Zero.Imm=1;
            var body=f.Build();
            Check(Fixture.Calls(body).All(c=>!ReferenceEquals(c.Method,f.Target)||c.ReceiverIndependentTarget==null),"null entry rejects "+change);negative++;
        }
        var dependent=new Fixture();dependent.Image.Write(0x1300,0xaa0003e2);
        HMethod rejected=dependent.Build();
        Check(rejected.Problems.Any(p=>p.Contains("an instance method called on an object the code did not keep")),"receiver-dependent child leaves original recovery problem");
        Check(Fixture.Calls(rejected).All(c=>!ReferenceEquals(c.Method,dependent.Target)||c.ReceiverIndependentTarget==null),"rejected native chain cannot grant direct permission");
        Console.WriteLine($"NATIVE_NULL_RECEIVER_PASS positive={positive} negative={negative} whole_runtime={runtime} checks={Checks}; original_game_hits_not_claimed");
    }
}
