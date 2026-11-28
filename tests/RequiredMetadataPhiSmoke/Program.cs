using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
void Check(bool ok,string message){if(!ok)throw new InvalidDataException(message);}
var resolve=typeof(Normalizer).Assembly.GetType("Rewind.Analysis.Recover.UniformPhiDescriptor",true)!
 .GetMethod("Resolve",BindingFlags.NonPublic|BindingFlags.Static)!.MakeGenericMethod(typeof(string));
var first=new Node{Op=Op.Load,Type=VT.I64};var second=new Node{Op=Op.Load,Type=VT.I64};
var outer=new Node{Op=Op.Phi,Type=VT.I64};var inner=new Node{Op=Op.Phi,Type=VT.I64};
outer.In=[first,inner];inner.In=[outer,second];
Func<Node,string?> leaf=n=>n==first||n==second?"ExactStaticClass":null;
Func<string,string,bool> same=(a,b)=>a==b;
string? Resolve()=> (string?)resolve.Invoke(null,[outer,leaf,same]);
Check(Resolve()=="ExactStaticClass","Cyclic static pointer identity must not depend on phi declaration order");
leaf=n=>n==first?"OneClass":n==second?"OtherClass":null;
Check(Resolve()==null,"Different classes must not merge");
leaf=n=>n==first?"OneClass":null;Check(Resolve()==null,"Unknown leaf is not a static descriptor");
outer.In=[inner];inner.In=[outer];Check(Resolve()==null,"Unseeded identity component is not proof");
outer.In=[first,inner];inner.In=[second];second.Type=VT.I32;
leaf=n=>"SameClass";Check(Resolve()==null,"Mixed-width pointer cannot merge");
Console.WriteLine("METADATA_PHI_PASS cyclic-identity same-class unknown-leaf differing-class width");
