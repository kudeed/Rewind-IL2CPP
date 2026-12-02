using System.Reflection;
using Mono.Cecil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ManagedConstantScopeCases
{
    internal static void Run()
    {
        int checks = 0, runtimeCases = 0;
        void Check(bool ok, string why) { if (!ok) throw new InvalidDataException(why); checks++; }
        var a = new AssemblyModel { Name = "KnownZero" };
        var b = new AssemblyModel { Name = "Service" };
        Check(AssemblyScope.Names(a, a) && AssemblyScope.Reaches(a, a), "self remains nameable");
        Check(!AssemblyScope.Names(a, b) && !AssemblyScope.Reaches(a, b), "known zero references exclude plugins");
        var direct = new AssemblyModel { Name = "Direct" }; direct.References.Add(b);
        Check(AssemblyScope.Names(direct, b) && AssemblyScope.Reaches(direct, b), "explicit direct reference is accepted");
        foreach (var spec in new (uint[] Words, long? Value)[]
        {
            ([0x52800020,0xD65F03C0],1), ([0xD503245F,0x52800080,0xD65F03C0],4),
            ([0x12800000,0xD65F03C0],uint.MaxValue), ([0x92800000,0xD65F03C0],-1),
            ([0xD2A00020,0xD65F03C0],65536), ([0xD503233F,0x52800020,0xD65F03C0],null),
            ([0x52800021,0xD65F03C0],null), ([0x52800020,0xD65F0000],null),
            ([0xD503245F,0x94000000],null), ([0x52800020,0xD503201F,0xD65F03C0],null),
            ([0xD503245F,0x52800020,0xD65F03C0,0xD65F03C0],null)
        })
        {
            var image = new ConstantImage(); image.Function(0x2000, spec.Words);
            Check(new Arm64LeafConstants(image, [0x2000]).At(0x2000) == spec.Value, "complete native shape " + string.Join(",", spec.Words));
        }
        foreach (string defect in new[] { "alias", "cycle", "interior", "writable", "missing", "chained" })
        {
            var image = new ConstantImage(); image.Function(0x2000, [0xD503245F,0x52800020,0xD65F03C0]);
            image.Function(0x2100, [0xD503245F, Branch(0x2104, 0x2000)]);
            if (defect == "cycle") image.Word(0x2104, Branch(0x2104, 0x2100));
            if (defect == "writable") image.Sections.Add(new ImageSection("alias", 0x2001, 1, SectionFlags.Read | SectionFlags.Write));
            if (defect == "missing") image.FunctionTable.RemoveAll(f => f.Start == 0x2000);
            if (defect == "chained") image.FunctionTable.Add(new FunctionRange(0x2000,0x200c,0,true));
            Check(new Arm64LeafConstants(image, defect == "interior" ? [0x2000,0x2004,0x2100] : [0x2000,0x2100]).At(0x2100) ==
                (defect == "alias" ? 1L : null), "proof boundary " + defect);
        }
        foreach (string mode in new[] { "constant", "tail-bool", "producer", "duplicate-producer", "throwing-producer",
            "array-length", "field", "aggregate-load", "speculative", "secondary-x1", "secondary-fp", "effectful-target" })
        {
            var fixture = new ConstantFixture(mode);
            HMethod h = fixture.Build();
            bool reject = mode.StartsWith("secondary-", StringComparison.Ordinal) || mode == "effectful-target";
            Check((h.Problems.Count != 0) == reject, mode + " explicit proof outcome: " + string.Join("; ",h.Problems));
            string dump = string.Join("\n",h.Blocks.SelectMany(x => x.Statements).Select(x => x.ToString()));
            if (reject)
            {
                Check(h.UnidentifiedNativeCalls.Count == 1, mode + " retains native observation");
                continue;
            }
            Check(h.Notes.Any(x => x.Contains("managed identity not inferred",StringComparison.Ordinal)), mode + " native semantic proof");
            using var emitted = new ConstantEmission(fixture,h);
            object? input = mode == "array-length" ? new int[3] : mode is "field" or "aggregate-load" ? new ManagedConstantBox { Value=7 } : null;
            ManagedConstantEffects.Count=0; ManagedConstantEffects.Throw = mode == "throwing-producer";
            try
            {
                object? value = emitted.Invoke(input);
                Check(mode != "throwing-producer", "producer exception was lost");
                Check(mode == "tail-bool" ? value is true : Convert.ToInt64(value) == 1, mode + " CLR result");
            }
            catch (TargetInvocationException e) when (mode == "throwing-producer" && e.InnerException is InvalidOperationException)
            { Check(true,"original producer exception preserved"); }
            int expectedEffects = mode is "producer" or "duplicate-producer" or "throwing-producer" or "array-length" or "field" or "aggregate-load" ? 1 : 0;
            Check(ManagedConstantEffects.Count==expectedEffects, mode + " producer executes exactly once");
            runtimeCases++;
            if (mode is "array-length" or "field" or "aggregate-load")
            {
                ManagedConstantEffects.Count=0;
                try { emitted.Invoke(null); throw new InvalidDataException("null argument read was erased: "+mode); }
                catch (TargetInvocationException e) when (e.InnerException is NullReferenceException)
                { Check(ManagedConstantEffects.Count==0, mode+" original read throws before the later producer"); runtimeCases++; }
            }
        }
        foreach (string mode in new[] { "diamond", "diamond-speculative", "loop" })
        {
            var fixture = new ConstantFixture(mode);
            HMethod h = fixture.Build();
            Check(h.Problems.Count == 0, mode + " control-flow proof: " + string.Join("; ", h.Problems));
            using var emitted = new ConstantEmission(fixture, h);
            foreach (int control in mode == "loop" ? new[] { 0,1,2 } : new[] { 0,1 })
            foreach (bool nullInput in new[] { false,true })
            {
                ManagedConstantEffects.Throw=false; ManagedConstantEffects.Count=0;
                bool throws = nullInput && (mode == "loop" ? control > 0 : mode == "diamond" && control != 0);
                try
                {
                    object? value = emitted.Invoke(nullInput ? null : new int[3], control);
                    Check(!throws && Convert.ToInt64(value) == 1, mode + " selected path result");
                    Check(ManagedConstantEffects.Count == (mode == "loop" ? control : 1), mode + " selected path effects");
                }
                catch (TargetInvocationException e) when (throws && e.InnerException is NullReferenceException)
                { Check(ManagedConstantEffects.Count == 0, mode + " read throws before later effects"); }
                runtimeCases++;
            }
        }
        ManagedConstantEffects.Throw=false;
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new { pass=true,checks,runtimeCases,
            scope="Complete ARM64 constant proofs, known-zero metadata scope, actual HirBuilder and BodyEmitter CLR execution; no game acceptance" }));
    }
    internal static uint Branch(ulong at,ulong to)=>0x14000000U|((uint)((long)(to-at)>>2)&0x03ffffffU);
    internal sealed class ConstantImage : NativeImage
    {
        public override ImageFormat Format=>ImageFormat.Elf;
        internal ConstantImage() { Arch=CpuArch.Arm64;Os=TargetOs.Android;PointerSize=8;MemoryBase=0;Memory=new byte[0x10000]; }
        internal void Word(ulong at,uint word)=>System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)at,4),word);
        internal void Function(ulong at,uint[] words)
        {
            for(int i=0;i<words.Length;i++)Word(at+(ulong)i*4,words[i]);
            FunctionTable.Add(new FunctionRange(at,at+(ulong)words.Length*4,0));
            Sections.Add(new ImageSection("code",at,(ulong)words.Length*4,SectionFlags.Read|SectionFlags.Execute));
        }
    }
    internal sealed class ConstantFixture
    {
        internal readonly Il2CppModel Model;
        internal readonly ProgramAnalysis Analysis;
        internal readonly MethodDef Caller,Producer;
        internal readonly TypeDef Effects,Box,Pair;
        internal readonly FieldDef BoxField,PairField;
        internal readonly FieldDef[] PairFields;
        internal readonly Function Function=new(){Regs=RegisterModel.Arm64,Address=0x1000,End=0x1100};
        private readonly Block _block=new(){Id=0,Start=0x1000,End=0x1100};
        internal ConstantFixture(string mode)
        {
            var image=new ConstantImage();
            image.Function(0x1000,[Branch(0x1000,0x2000)]);
            image.Function(0x2000,mode=="effectful-target" ? [0x52800020,0xB9000020,0xD65F03C0] : [0xD503245F,0x52800020,0xD65F03C0]);
            image.Function(0x3000,[0x90000021,0xB9400020,0x11000400,0xB9000020,0xD65F03C0]);
            Model=FnFixture.EmptyModel(image);
            var callerAssembly=new AssemblyModel{Name="ConstantCaller"};
            var sdkAssembly=new AssemblyModel{Name="UnreachableService"};
            var effectAssembly=new AssemblyModel{Name=typeof(ManagedConstantEffects).Assembly.GetName().Name!};
            int typeIndex=0;
            TypeDef Type(string name,AssemblyModel assembly)
            {
                var t=new TypeDef{Index=typeIndex++,Name=name,Assembly=assembly};t.Sig=Model.Sigs.TypeDef(t);assembly.Types.Add(t);return t;
            }
            var host=Type("Host",callerAssembly);var sdk=Type("Service",sdkAssembly);
            Effects=Type(nameof(ManagedConstantEffects),effectAssembly);Box=Type(nameof(ManagedConstantBox),effectAssembly);
            callerAssembly.References.Add(effectAssembly);
            Box.Sizes=new RawTypeSizes(40,40,0,0);
            Pair=Type(nameof(ManagedConstantPair),effectAssembly); Pair.IsValueType=true; Pair.Sizes=new RawTypeSizes(32,16,0,0);
            PairFields=new[] {"A","B","C","D"}.Select((name,i)=>new FieldDef{Index=i+2,Name=name,DeclaringType=Pair,Type=Model.Sigs.Primitive(Il2CppTypeEnum.I4),Offset=16+4*i,Attrs=6}).ToArray();
            Pair.Fields=PairFields;
            PairField=new FieldDef{Index=1,Name="Pair",DeclaringType=Box,Type=Pair.Sig,Offset=24,Attrs=6};
            BoxField=new FieldDef{Name="Value",DeclaringType=Box,Type=Model.Sigs.Primitive(Il2CppTypeEnum.I4),Offset=16,Attrs=6};
            Box.Fields=[BoxField,PairField];
            bool controlFlow=mode.StartsWith("diamond",StringComparison.Ordinal)||mode=="loop";
            TypeSig input=mode=="array-length"||controlFlow ? Model.Sigs.SzArray(Model.Sigs.Primitive(Il2CppTypeEnum.I4)) : Box.Sig;
            Caller=new MethodDef{Name="Probe",DeclaringType=host,Flags=MethodDef.Static|6,Address=0x1000,
                ReturnType=Model.Sigs.Primitive(mode=="tail-bool" ? Il2CppTypeEnum.Boolean : Il2CppTypeEnum.I4),
                Parameters=controlFlow ? [new ParamDef{Position=0,Name="input",Type=input},new ParamDef{Position=1,Name="control",Type=Model.Sigs.Primitive(Il2CppTypeEnum.I4)}] :
                    mode is "array-length" or "field" or "aggregate-load" ? [new ParamDef{Position=0,Name="input",Type=input}] : []};
            var callee=new MethodDef{Index=1,Name="get_HighPriority",DeclaringType=sdk,Flags=6,Address=0x2000,ReturnType=Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)};
            Producer=new MethodDef{Index=2,Name="Next",DeclaringType=Effects,Flags=MethodDef.Static|6,Address=0x3000,ReturnType=Model.Sigs.Primitive(Il2CppTypeEnum.I4)};
            host.Methods=[Caller];sdk.Methods=[callee];Effects.Methods=[Producer];
            Model.Types=[host,sdk,Effects,Box,Pair];Model.Assemblies=[callerAssembly,sdkAssembly,effectAssembly];Model.Methods=[Caller,callee,Producer];Model.Fields=[BoxField,PairField,..PairFields];
            foreach(var m in Model.Methods)Model.MethodsByAddress.Add(m.Address,[m]);
            Analysis=new ProgramAnalysis(Model,new Helpers());
            Function.Blocks.Add(_block);
            if(controlFlow){BuildFlow(mode);return;}
            Node Add(Op op,VT type,params Node[] inputs)
            {var n=Function.NewNode(op,type,_block,inputs);n.Addr=0x1000+(ulong)_block.Nodes.Count*4;_block.Nodes.Add(n);return n;}
            Node Const(long value){var n=Add(Op.Const,VT.I64);n.Imm=value;return n;}
            Node Call(ulong at,bool tail,params Node[] inputs)
            {var n=Add(tail ? Op.TailCall : Op.Call,VT.None,inputs);n.Aux=new CallInfo{Target=at,Slots=Enumerable.Range(0,inputs.Length).Select(i=>new ArgSlot(ArgSlotKind.IntReg,i)).ToList()};return n;}
            Node? argument=null;
            if(mode is "array-length" or "field" or "aggregate-load")
            {
                var param=Function.NewNode(Op.Param,VT.I64,null);param.Imm=0;Function.Params[0]=param;
                argument=Add(Op.Load,mode=="aggregate-load" ? VT.I64 : VT.I32,Add(Op.Add,VT.I64,param,Const(mode is "array-length" or "aggregate-load" ? 0x18 : 16)));
            }
            if(mode is "producer" or "duplicate-producer" or "throwing-producer" or "array-length" or "field" or "aggregate-load")
            {
                Node producer=Call(0x3000,false);
                Node result=Add(Op.Proj,VT.I64,producer);result.Imm=CallResult.IntReturn;
                argument??=result;
            }
            Node? speculative=null;
            if(mode=="speculative")argument=speculative=Add(Op.Load,VT.I64,Const(0));
            Node call=Call(0x2000,mode=="tail-bool",argument==null ? [] : mode=="duplicate-producer" ? [argument,argument] : [argument]);
            if(speculative!=null)((CallInfo)call.Aux!).SpeculativeStackInputs=new(){[speculative]=(0,speculative.In[0])};
            if(mode!="tail-bool")
            {
                Node result=Add(Op.Proj,mode=="secondary-fp" ? VT.I32 : VT.I64,call);
                result.Imm=mode=="secondary-x1" ? CallResult.IntReturn2 : mode=="secondary-fp" ? CallResult.FloatLane0 : CallResult.IntReturn;
                Add(Op.Return,VT.None,result);
            }
        }
        private void BuildFlow(string mode)
        {
            Node At(Block block,Op op,VT type,params Node[] inputs)
            {var n=Function.NewNode(op,type,block,inputs);n.Addr=block.Start+(ulong)block.Nodes.Count*4;block.Nodes.Add(n);return n;}
            Node Constant(Block block,int value){var n=At(block,Op.Const,VT.I32);n.Imm=value;return n;}
            Node Parameter(int index,VT type)
            {var n=Function.NewNode(Op.Param,type,null);n.Imm=index;Function.Params[index]=n;return n;}
            Node array=Parameter(0,VT.I64),control=Parameter(1,VT.I32);
            Node zero=Constant(_block,0);
            Block NewBlock(int id)=>new(){Id=id,Start=0x1000+(ulong)id*0x20,End=0x1020+(ulong)id*0x20};
            void Edge(Block from,params Block[] to)
            {from.Succs.AddRange(to);foreach(var b in to)b.Preds.Add(from);}
            void Effect(Block block)=>At(block,Op.Call,VT.None).Aux=new CallInfo{Target=0x3000};
            Node AllocateCall(Block block,Node argument)
            {var n=At(block,Op.Call,VT.None,argument);n.Aux=new CallInfo{Target=0x2000,Slots=[new ArgSlot(ArgSlotKind.IntReg,0)]};return n;}
            void ReturnCall(Block block,Node call)
            {var n=At(block,Op.Proj,VT.I64,call);n.Imm=CallResult.IntReturn;At(block,Op.Return,VT.None,n);}
            if(mode=="loop")
            {
                Block header=NewBlock(1),body=NewBlock(2),exit=NewBlock(3);
                Function.Blocks.AddRange([header,body,exit]);At(_block,Op.Jump,VT.None);Edge(_block,header);
                Node index=Function.NewNode(Op.Phi,VT.I32,header,zero,zero);header.Phis.Add(index);
                Node carry=Function.NewNode(Op.Phi,VT.I32,header,zero,zero);header.Phis.Add(carry);
                Node condition=At(header,Op.CmpLtS,VT.I1,index,control);At(header,Op.Branch,VT.None,condition);Edge(header,body,exit);
                Node address=At(body,Op.Add,VT.I64,array,Constant(body,0x18));
                Node load=At(body,Op.Load,VT.I32,address);
                Node sum=At(body,Op.Add,VT.I32,load,Constant(body,2));
                Effect(body);Node next=At(body,Op.Add,VT.I32,index,Constant(body,1));
                At(body,Op.Jump,VT.None);Edge(body,header);index.In[1]=next;carry.In[1]=sum;
                ReturnCall(exit,AllocateCall(exit,carry));
            }
            else
            {
                Block left=NewBlock(1),right=NewBlock(2),join=NewBlock(3);
                Function.Blocks.AddRange([left,right,join]);
                Node condition=At(_block,Op.CmpNe,VT.I1,control,zero);At(_block,Op.Branch,VT.None,condition);Edge(_block,left,right);
                Node address;
                if(mode=="diamond-speculative")
                {
                    Node sp=Function.NewNode(Op.Param,VT.I64,null);sp.Imm=Function.Regs.StackPointer;Function.Params[Function.Regs.StackPointer]=sp;
                    address=At(left,Op.Add,VT.I64,sp,Constant(left,0));
                }
                else address=At(left,Op.Add,VT.I64,array,Constant(left,0x18));
                Node load=At(left,Op.Load,VT.I32,address);Node sum=At(left,Op.Add,VT.I32,load,Constant(left,2));
                At(left,Op.Jump,VT.None);Edge(left,join);
                Node other=Constant(right,7);At(right,Op.Jump,VT.None);Edge(right,join);
                Node phi=Function.NewNode(Op.Phi,VT.I32,join,sum,other);join.Phis.Add(phi);
                Effect(join);Node call=AllocateCall(join,phi);
                if(mode=="diamond-speculative")((CallInfo)call.Aux!).SpeculativeStackInputs=new(){[load]=(0,address)};
                ReturnCall(join,call);
            }
        }
        internal HMethod Build()=>new HirBuilder(Analysis,new LiftedMethod{Method=Caller,Abi=Analysis.Abi.For(Caller,[],[]),Function=Function,Normalization=new NormalizeResult()}).Build();
    }
    internal sealed class ConstantEmission : IDisposable
    {
        private readonly AssemblyDefinition _assembly;
        private readonly ModuleDefinition _core=ModuleDefinition.ReadModule(typeof(object).Assembly.Location);
        private readonly ModuleDefinition _source=ModuleDefinition.ReadModule(typeof(ManagedConstantEffects).Assembly.Location);
        private readonly MethodInfo _method;
        internal ConstantEmission(ConstantFixture fixture,HMethod h)
        {
            string name="Constant_"+Guid.NewGuid().ToString("N");
            _assembly=AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name,new Version(1,0)),name,ModuleKind.Dll);
            var module=_assembly.MainModule;
            var host=new TypeDefinition("","Host",Mono.Cecil.TypeAttributes.Public|Mono.Cecil.TypeAttributes.Abstract|Mono.Cecil.TypeAttributes.Sealed,module.TypeSystem.Object);
            module.Types.Add(host);
            var method=new MethodDefinition("Probe",Mono.Cecil.MethodAttributes.Public|Mono.Cecil.MethodAttributes.Static,
                fixture.Caller.ReturnType is PrimitiveSig{Element:Il2CppTypeEnum.Boolean} ? module.TypeSystem.Boolean : module.TypeSystem.Int32);
            host.Methods.Add(method);
            if(fixture.Caller.Parameters.Length!=0)method.Parameters.Add(new ParameterDefinition("input",Mono.Cecil.ParameterAttributes.None,
                fixture.Caller.Parameters[0].Type is SzArraySig ? new ArrayType(module.TypeSystem.Int32) : module.ImportReference(typeof(ManagedConstantBox))));
            if(fixture.Caller.Parameters.Length==2)method.Parameters.Add(new ParameterDefinition("control",Mono.Cecil.ParameterAttributes.None,module.TypeSystem.Int32));
            var emitter=new AssemblyEmitter(fixture.Model);
            var types=(Dictionary<TypeDef,TypeDefinition>)typeof(AssemblyEmitter).GetField("_types",Program.Private)!.GetValue(emitter)!;
            var methods=(Dictionary<MethodDef,MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods",Program.Private)!.GetValue(emitter)!;
            var fields=(Dictionary<FieldDef,FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields",Program.Private)!.GetValue(emitter)!;
            var names=(Dictionary<string,TypeDef>)typeof(Il2CppModel).GetField("_typesByName",Program.Private)!.GetValue(fixture.Model)!;
            var coreAssembly=new AssemblyModel{Name=_core.Assembly.Name.Name};
            TypeDef Core(string fullName)
            {
                var actual=_core.Types.Single(t=>t.FullName==fullName);
                var t=new TypeDef{Index=1000+names.Count,Name=actual.Name,Namespace=actual.Namespace,Assembly=coreAssembly};t.Sig=fixture.Model.Sigs.TypeDef(t);
                names.Add(fullName,t);types.Add(t,actual);return t;
            }
            Core("System.Object");var exception=Core("System.NotSupportedException");
            var ctor=new MethodDef{Name=".ctor",DeclaringType=exception,ReturnType=fixture.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters=[new ParamDef{Type=fixture.Model.Sigs.Primitive(Il2CppTypeEnum.String)}]};
            exception.Methods=[ctor];methods.Add(ctor,types[exception].Methods.Single(m=>m.Name==".ctor"&&m.Parameters.Count==1&&m.Parameters[0].ParameterType.FullName=="System.String"));
            types.Add(fixture.Effects,_source.Types.Single(t=>t.FullName==nameof(ManagedConstantEffects)));
            types.Add(fixture.Box,_source.Types.Single(t=>t.FullName==nameof(ManagedConstantBox)));
            methods.Add(fixture.Producer,types[fixture.Effects].Methods.Single(m=>m.Name=="Next"));
            fields.Add(fixture.BoxField,types[fixture.Box].Fields.Single(f=>f.Name=="Value"));
            fields.Add(fixture.PairField,types[fixture.Box].Fields.Single(f=>f.Name=="Pair"));
            types.Add(fixture.Pair,_source.Types.Single(t=>t.FullName==nameof(ManagedConstantPair)));
            foreach(var field in fixture.PairFields)fields.Add(field,types[fixture.Pair].Fields.Single(f=>f.Name==field.Name));
            methods.Add(fixture.Caller,method);
            string? error=new BodyEmitter(emitter,fixture.Model).Emit(fixture.Caller,h);
            if(error!=null)throw new InvalidDataException("Constant fixture emission: "+error);
            using var stream=new MemoryStream();_assembly.Write(stream);
            _method=System.Reflection.Assembly.Load(stream.ToArray()).GetType("Host",true)!.GetMethod("Probe")!;
        }
        internal object? Invoke(object? input,int control=0)=>_method.Invoke(null,_method.GetParameters().Length switch {0=>[],1=>[input],2=>[input,control],_=>throw new InvalidDataException("Unexpected fixture parameters")});
        public void Dispose(){_assembly.Dispose();_core.Dispose();_source.Dispose();}
    }
}
public struct ManagedConstantPair { public int A,B,C,D; }
public sealed class ManagedConstantBox { public int Value; public ManagedConstantPair Pair; }
public static class ManagedConstantEffects
{
    public static int Count;
    public static bool Throw;
    public static int Next(){Count++;if(Throw)throw new InvalidOperationException("original producer");return 9;}
}
