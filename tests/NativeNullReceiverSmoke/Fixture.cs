using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class Fixture
{
    internal const BindingFlags Private=BindingFlags.Instance|BindingFlags.NonPublic;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly CodeImage Image;
    internal readonly TypeDef Host,TargetOwner,ProbeOwner;
    internal readonly MethodDef Caller,Target,Leaf,Before,After,Observe;
    internal readonly HirBuilder CallerBuilder;
    internal readonly Node TargetCall,Zero;
    internal const ulong IndexThrowAddress=0x1500;
    internal readonly TypeDef? IndexException;
    internal readonly MethodDef? IndexConstructor;
    internal readonly string Kind;
    internal readonly bool Tail;
    private readonly Dictionary<MethodDef,Function> functions=[];
    internal Fixture(string kind="chain",bool instanceCaller=false,bool tail=false)
    {
        Kind=kind;Tail=tail;Image=new CodeImage(kind,tail);
        var metadata=(MetadataFile)typeof(MetadataFile).GetConstructor(Private,null,[typeof(byte[]),typeof(int),typeof(int)],null)!.Invoke([Array.Empty<byte>(),31,MetaVersion.V31_1]);
        var binary=(Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Private,null,[typeof(NativeImage),typeof(int)],null)!.Invoke([Image,MetaVersion.V31_1]);
        Model=new Il2CppModel(Image,metadata,binary);
        var assembly=new AssemblyModel{Name="NativeNullReceiverFixture",ImageName="NativeNullReceiverFixture.dll"};
        TypeDef Type(int index,string name)
        {
            var t=new TypeDef{Index=index,Name=name,Namespace="Fixture",Assembly=assembly,Flags=1};
            t.Sig=Model.Sigs.TypeDef(t);return t;
        }
        Host=Type(1,"Host");TargetOwner=Type(2,"Independent");ProbeOwner=Type(3,"Probe");
        TypeSig i4=Model.Sigs.Primitive(Il2CppTypeEnum.I4),v=Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        MethodDef Method(int index,string name,ulong address,TypeDef owner,bool isStatic,TypeSig returned,bool parameter)=>
            new(){Index=index,Name=name,Address=address,DeclaringType=owner,Flags=(ushort)(6|(isStatic?MethodDef.Static:0)),ReturnType=returned,Parameters=parameter?[new ParamDef{Position=0,Name="value",Type=i4}]:[]};
        Caller=Method(1,"Run",0x1000,Host,!instanceCaller,kind=="void"?v:i4,true);
        Target=Method(2,"Invoke",0x1200,TargetOwner,false,kind=="void"?v:i4,true);
        Leaf=Method(3,"Leaf",0x1300,TargetOwner,false,i4,true);
        Before=Method(4,"Before",0x1400,ProbeOwner,true,v,false);
        After=Method(5,"After",0x1410,ProbeOwner,true,v,false);
        Observe=Method(6,"Observe",0x1420,ProbeOwner,true,i4,true);
        Host.Methods=[Caller];TargetOwner.Methods=[Target,Leaf];ProbeOwner.Methods=[Before,After,Observe];
        foreach(var m in new[]{Caller,Target,Leaf,Before,After,Observe})Model.MethodsByAddress[m.Address]=[m];
        var helpers=new RuntimeHelpers();
        if(kind=="index")
        {
            var core=new AssemblyModel{Name="System.Private.CoreLib",ImageName="System.Private.CoreLib.dll"};
            IndexException=new TypeDef{Index=4,Name="IndexOutOfRangeException",Namespace="System",Assembly=core,Flags=1};
            IndexException.Sig=Model.Sigs.TypeDef(IndexException);
            IndexConstructor=new MethodDef{Index=7,Name=".ctor",DeclaringType=IndexException,Flags=6,ReturnType=v};
            IndexException.Methods=[IndexConstructor];
            ((Dictionary<string,TypeDef>)typeof(Il2CppModel).GetField("_typesByName",Private)!.GetValue(Model)!).Add("System.IndexOutOfRangeException",IndexException);
            helpers.Add(IndexThrowAddress,new HelperInfo(HelperKind.ThrowIndexOutOfRange,0,true,false,"exact index throw"));
        }
        Analysis=new ProgramAnalysis(Model,helpers);
        Function Make(MethodDef method,ulong end,out Block block)
        {
            block=new Block{Id=0,Start=method.Address,End=end};
            var f=new Function{Address=method.Address,End=end,Regs=RegisterModel.Arm64,Blocks=[block]};
            int count=method.Parameters.Length+(method.IsStatic?0:1);
            for(int n=0;n<count;n++){Node p=f.NewNode(Op.Param,VT.I64,null);p.Imm=n;f.Params[n]=p;}
            functions.Add(method,f);return f;
        }
        Node Add(Function f,Block b,Op op,VT type,ulong pc,params Node[] inputs)
        {Node n=f.NewNode(op,type,b,inputs);n.Addr=pc;b.Nodes.Add(n);return n;}
        Node Z(Function f){Node n=f.NewNode(Op.Const,VT.I64,null);n.Imm=0;return n;}
        Node Call(Function f,Block b,MethodDef m,ulong pc,bool terminal,params Node[] inputs)
        {
            Node n=Add(f,b,terminal?Op.TailCall:Op.Call,VT.None,pc,inputs);
            n.Aux=new CallInfo{Target=m.Address,Slots=Enumerable.Range(0,inputs.Length).Select(i=>new ArgSlot(ArgSlotKind.IntReg,i)).ToList()};return n;
        }
        Node Result(Function f,Block b,Node call){Node n=Add(f,b,Op.Proj,VT.I64,call.Addr,call);n.Imm=CallResult.IntReturn;return n;}
        var caller=Make(Caller,tail?0x1014UL:0x1024UL,out var cb);
        Call(caller,cb,Before,0x1004,false,Z(caller));Zero=Z(caller);
        TargetCall=Call(caller,cb,Target,0x1010,tail,Zero,caller.Params[instanceCaller?1:0],Z(caller));
        if(!tail)
        {
            Node? value=kind=="void"?null:Result(caller,cb,TargetCall);
            Call(caller,cb,After,0x1018,false,Z(caller));
            Add(caller,cb,Op.Return,VT.None,0x1020,value==null?[]:[value]);
        }
        var target=Make(Target,Image.TargetEnd,out var tb);
        if(kind=="index")
        {
            Node indexThrow=Add(target,tb,Op.Call,VT.None,0x1200);
            indexThrow.Aux=new CallInfo{Target=IndexThrowAddress,NoReturn=true,Slots=[]};
        }
        else if(kind=="void")Add(target,tb,Op.Return,VT.None,0x1200);
        else
        {
            Node call=kind=="chain"?Call(target,tb,Leaf,0x1200,false,target.Params[0],target.Params[1],Z(target)):Call(target,tb,Observe,0x1204,false,target.Params[1],Z(target));
            Add(target,tb,Op.Return,VT.None,Image.TargetEnd-4,Result(target,tb,call));
        }
        var leaf=Make(Leaf,0x130c,out var lb);
        Node observed=Call(leaf,lb,Observe,0x1304,false,leaf.Params[1],Z(leaf));
        Add(leaf,lb,Op.Return,VT.None,0x1308,Result(leaf,lb,observed));
        CallerBuilder=Builder(Caller);
    }
    internal HirBuilder Builder(MethodDef method)=>new(Analysis,new LiftedMethod{Method=method,Function=functions[method],Abi=Analysis.Abi.For(method,[],[]),Normalization=new NormalizeResult()});
    internal HMethod Build()=>CallerBuilder.Build();
    internal HMethod Build(MethodDef method)=>Builder(method).Build();
    internal bool Gate(TypeSig[]? classArgs=null,TypeSig[]? methodArgs=null,bool virtualCall=false,List<MethodDef>? alternatives=null,Node? receiverOverride=null,int shift=0)=>
        (bool)typeof(HirBuilder).GetMethod("CanBindExactUnusedReceiver",Private)!.Invoke(CallerBuilder,[TargetCall,Target,classArgs??[],methodArgs??[],virtualCall,alternatives,receiverOverride,shift])!;
    internal static HCall[] Calls(HMethod body)=>body.Blocks.SelectMany(b=>b.Statements).Select(s=>s switch{HEval{Expression:HCall c}=>c,HAssign{Value:HCall c}=>c,HReturn{Value:HCall c}=>c,_=>null}).OfType<HCall>().ToArray();
}
internal sealed class CodeImage:NativeImage
{
    public override ImageFormat Format=>ImageFormat.Elf;
    internal ulong TargetEnd;
    internal CodeImage(string kind,bool tail)
    {
        Arch=CpuArch.Arm64;Os=TargetOs.Android;PointerSize=8;MemoryBase=0x1000;Memory=new byte[0x600];
        Sections.Add(new ImageSection(".text",MemoryBase,(ulong)Memory.Length,SectionFlags.Read|SectionFlags.Execute));
        Write(0x1000,0x2a0003f3);Transfer(0x1004,0x1400);Write(0x1008,0x2a1303e1);Write(0x100c,0xaa1f03e0);
        Transfer(0x1010,0x1200,tail);Write(0x1014,0x2a0003f3);Transfer(0x1018,0x1410);Write(0x101c,0x2a1303e0);Write(0x1020,0xd65f03c0);
        if(kind=="index"){Transfer(0x1200,Fixture.IndexThrowAddress);Write(0x1204,0xd4200000);TargetEnd=0x1208;}
        else if(kind=="void"){Write(0x1200,0xd65f03c0);TargetEnd=0x1204;}
        else if(kind=="chain"){Transfer(0x1200,0x1300);Write(0x1204,0xd65f03c0);TargetEnd=0x1208;}
        else{Write(0x1200,0x2a0103e0);Transfer(0x1204,0x1420);Write(0x1208,0xd65f03c0);TargetEnd=0x120c;}
        Write(0x1300,0x2a0103e0);Transfer(0x1304,0x1420);Write(0x1308,0xd65f03c0);
        FunctionTable.Add(new FunctionRange(0x1000,tail?0x1014UL:0x1024UL,0));
        FunctionTable.Add(new FunctionRange(0x1200,TargetEnd,0));FunctionTable.Add(new FunctionRange(0x1300,0x130c,0));
    }
    internal void Write(ulong pc,uint word)=>BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(pc-MemoryBase)),word);
    internal void Transfer(ulong pc,ulong target,bool tail=false)=>Write(pc,(tail?0x14000000u:0x94000000u)|((uint)((long)target-(long)pc)/4&0x03ffffff));
    internal void WrongArch()=>Arch=CpuArch.X64;
}
