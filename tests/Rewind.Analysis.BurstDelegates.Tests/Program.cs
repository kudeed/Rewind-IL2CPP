using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class Program
{
    private static int assertions;
    private const BindingFlags All=BindingFlags.Static|BindingFlags.Public|BindingFlags.NonPublic;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static void Check(bool value,string why)
    { assertions++; if(!value) throw new InvalidOperationException(why); }
    private static bool Proves(Action<Scene>? change=null,Action<byte[]>? primary=null,Action<byte[]>? unity=null)
    { using var scene=new Scene(primary,unity); change?.Invoke(scene); return scene.Proves(); }
    private static string Diagnose(Scene scene)
    {
        bool core=(bool)Proof.GetMethod("DelegateClassContract",All)!.Invoke(null,[scene.Analysis,scene.Primary,scene.Delegate])!;
        bool slot=(bool)Proof.GetMethod("UnityManagedObjectSlot",All)!.Invoke(null,[scene.Analysis,scene.Unity,0x4100UL])!;
        var failures=new List<string>();
        foreach(var field in typeof(DelegateWords).GetFields(All))
        {
            var words=(BodyWords)field.GetValue(null)!;
            object pattern=Proof.GetField(field.Name,All)!.GetValue(null)!;
            foreach(var body in Scene.PrimaryBodies.Where(b=>ReferenceEquals(b.Shape,words)))
                if(Proof.GetMethod("Body",All)!.Invoke(null,[scene.Primary,(ulong)body.Address,pattern])==null) failures.Add("primary:"+field.Name);
            foreach(var body in Scene.UnityBodies.Where(b=>ReferenceEquals(b.Shape,words)))
                if(Proof.GetMethod("Body",All)!.Invoke(null,[scene.Unity,(ulong)body.Address,pattern])==null) failures.Add("unity:"+field.Name);
        }
        return $"class={core}, object-slot={slot}, rejected-bodies=[{string.Join(',',failures)}]";
    }
    private static void Main()
    {
        using(var scene=new Scene())
        {
            bool success=scene.Proves();
            Check(success,"Original delegate description reaches its exact reflected MethodInfo; "+(success?"verified":Diagnose(scene)));
            Check(scene.Proves(),"Repeated complete proof is stable");
        }
        Action<Scene>[] metadataMutations=[
            s=>s.Delegate.IsDelegate=false,
            s=>s.Delegate.Flags=0,
            s=>s.Delegate.BaseType=s.Basis.Sig,
            s=>s.Multi.BaseType=s.Object.Sig,
            s=>s.Basis.BaseType=null,
            s=>s.Object.BaseType=s.Delegate.Sig,
            s=>s.Multi.Namespace="Other",
            s=>s.Basis.Assembly=new AssemblyModel{Name="Fake"},
            s=>s.Reflected.Assembly=new AssemblyModel{Name="mscorlib"},
            s=>s.Result.Assembly=new AssemblyModel{Name="Other"},
            s=>s.Getter.Flags=MethodDef.Virtual,
            s=>s.Getter.Address=0,
            s=>s.BaseImpl.Flags=0,
            s=>s.MultiImpl.Slot++,
            s=>s.BaseImpl.Slot=MethodDef.InvalidSlot,
            s=>s.MultiImpl.ReturnType=s.Object.Sig,
            s=>s.Reflected.Name="MethodInfo",
            s=>s.Delegate.Methods=[s.Getter],
            s=>s.Multi.Methods=[s.MultiImpl,s.Getter],
            s=>s.Object.Methods=[s.BaseImpl],
            s=>s.Basis.Methods=[s.Getter,s.Getter,s.BaseImpl],
            s=>s.Delegate.VTable=[],
            s=>s.Delegate.VTable[s.MultiImpl.Slot]=((uint)UsageKind.MethodDef<<29)|2,
            s=>s.Analysis.Klass.VTable+=16,
            s=>s.Analysis.Klass.VTableEntrySize=8,
            s=>s.Analysis.Helpers.Add(0x2700,new(HelperKind.ObjectNew,1,false,true,"wrong")),
            s=>s.Analysis.Helpers.Add(0x2710,new(HelperKind.WriteBarrier,1,false,false,"wrong-arity")),
            s=>s.Analysis.Helpers.Add(0x2720,new(HelperKind.ThrowInvalidCast,2,true,false,"wrong-float"){FloatArgs=1}),
            s=>s.Primary.Exports.Remove("il2cpp_method_get_object"),
            s=>s.Primary.ImportStubs[0x2C00]="other",
            s=>s.Primary.SlotSymbols[0x3600]="other",
            s=>s.Primary.Exports.Remove("il2cpp_object_get_class"),
            s=>s.Primary.Exports.Remove("il2cpp_method_get_from_reflection"),
            s=>s.Unity.ImportStubs[0x2520]="other"
        ];
        for(int i=0;i<metadataMutations.Length;i++) Check(!Proves(metadataMutations[i]),$"Metadata/API identity mutation {i} rejected");
        Check(!Proves(primary:b=>U64(b,0x3508,0x3410)),"Both RuntimeMethodInfo usage operands must have the same identity");
        Check(!Proves(primary:b=>U64(b,0x3400,((uint)UsageKind.TypeInfo<<29)|(4U<<1)|1)),"Wrong reflection class token rejected");
        Check(!Proves(primary:b=>U64(b,0xA0,0)),"Metadata GOT without RELRO rejected");
        Check(!Proves(primary:b=>U32(b,0x2C08,Add(16,16,0x608))),"PLT ADD and LDR offsets must agree");
        Check(!Proves(unity:b=>RewindTestFixtures.NativeSymbolsFixture.Text(b,0x3280,"get_Other")),"Method lookup name is exact");
        Check(!Proves(unity:b=>U64(b,0x3800,0x4108)),"Object writes must use the barrier API, not a projection API");
        Check(!Proves(unity:b=>Scene.Pointer(b,0x2040,43,46,0x3808)),"All object-slot operations must bind the same slot");
        Check(!Proves(unity:b=>U64(b,0xA0,0)),"Invocation API pointers require immutable RELRO");
        for(int i=0;i<Scene.Apis.Length;i++)
        {
            int at=0x2200+i*32;
            Check(!Proves(unity:b=>Array.Clear(b,at,28)), $"Actual API publication required for {Scene.Apis[i]}");
        }
        foreach(var body in Scene.PrimaryBodies)
            for(int i=0;i<body.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;
                Check(!Proves(primary:b=>U32(b,at,0)), $"Every primary instruction required at {at:X}");
            }
        foreach(var body in Scene.UnityBodies)
            for(int i=0;i<body.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;
                Check(!Proves(unity:b=>U32(b,at,0)), $"Every Unity instruction required at {at:X}");
            }
        Console.WriteLine($"BURST_DELEGATES_PASS assertions={assertions}");
    }
}
