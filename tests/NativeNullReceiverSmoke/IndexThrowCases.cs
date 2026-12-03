using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;

internal static class IndexThrowCases
{
    internal static void Run()
    {
        int positive=0,negative=0,runtime=0;
        foreach(var mode in new[]{(false,false),(true,false),(false,true)})
        {
            var f=new Fixture("index",mode.Item1,mode.Item2);
            Program.Check(f.Gate(),"exact index-throw native receiver permission");
            HMethod body=f.Build();
            HCall call=Fixture.Calls(body).Single(c=>ReferenceEquals(c.Method,f.Target));
            Program.Check(body.Problems.Count==0 && call.This is HConst{Value:null} &&
                ReferenceEquals(call.ReceiverIndependentTarget,f.Target),"original null and exact target retained");
            HMethod target=f.Build(f.Target);
            Program.Check(target.Problems.Count==0 && target.Blocks.SelectMany(b=>b.Statements).OfType<HThrow>()
                .Any(t=>t.Exception is HNewObject n&&ReferenceEquals(n.Constructor,f.IndexConstructor)),
                "original native helper becomes the original precise exception");
            runtime+=WholeRuntime.Verify(f,body,false);positive++;
        }
        var changedIdentity=new Fixture("index");
        runtime+=WholeRuntime.Verify(changedIdentity,changedIdentity.Build(),true);
        void Reject(string label,Action<Fixture> change)
        {
            var f=new Fixture("index");change(f);Program.Check(!f.Gate(),label);negative++;
        }
        HelperInfo Index()=>new(HelperKind.ThrowIndexOutOfRange,0,true,false,"exact index throw");
        Reject("integer argument still required",f=>f.Analysis.Helpers.Add(Fixture.IndexThrowAddress,Index() with{IntArgs=1}));
        Reject("floating argument still required",f=>f.Analysis.Helpers.Add(Fixture.IndexThrowAddress,Index() with{FloatArgs=1}));
        Reject("returning helper rejected",f=>f.Analysis.Helpers.Add(Fixture.IndexThrowAddress,Index() with{NoReturn=false}));
        Reject("used helper return contract rejected",f=>f.Analysis.Helpers.Add(Fixture.IndexThrowAddress,Index() with{ReturnsValue=true}));
        Reject("other argumentless throw kind not admitted",f=>f.Analysis.Helpers.Add(Fixture.IndexThrowAddress,Index() with{Kind=HelperKind.ThrowDivideByZero}));
        Reject("unidentified helper target rejected",f=>f.Image.Transfer(0x1200,Fixture.IndexThrowAddress+4));
        Reject("receiver observed before throw",f=>{f.Image.Write(0x1200,0xaa0003e2);f.Image.Transfer(0x1204,Fixture.IndexThrowAddress);});
        Reject("scalar return without receiver overwrite rejected",f=>f.Image.Write(0x1200,0xd65f03c0));
        var warmed=new Fixture("index");Program.Check(warmed.Gate(),"initial exact index helper accepted");
        warmed.Analysis.Helpers.Add(Fixture.IndexThrowAddress,Index() with{IntArgs=1});
        Program.Check(!warmed.Gate(),"changed helper arity invalidates current permission");negative++;
        Console.WriteLine($"INDEX_THROW_RECEIVER_PASS positive={positive} negative={negative} whole_runtime={runtime}; original_hits_not_claimed");
    }
}
