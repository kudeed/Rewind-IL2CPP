using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

[assembly: InternalsVisibleTo("TypedInterfaceDispatchSmoke")]

namespace Rewind.Analysis.Recover;

/// <summary>
/// A completed typed register-only invocation proves that these exact lifter-created
/// stack loads are not arguments. Consume that proof before frame rewrites invalidate
/// their original address identities. No native load, store or call is removed.
/// </summary>
internal sealed class TypedInterfaceStackSnapshot
{
    private sealed record Shape(Node Node, Op Operation, VT ValueType, long Imm, ulong Address,
        object? Aux, Block? Block, Node[] InputArray, Node[] Inputs)
    {
        internal static Shape Of(Node n) => new(n,n.Op,n.Type,n.Imm,n.Addr,n.Aux,n.Block,n.In,[..n.In]);
        internal bool Unchanged(Function fn) => !Node.Dead && Node.Op==Operation && Node.Type==ValueType &&
            Node.Imm==Imm && Node.Addr==Address && ReferenceEquals(Node.Aux,Aux) &&
            ReferenceEquals(Node.Block,Block) && ReferenceEquals(Node.In,InputArray) &&
            Node.In.SequenceEqual(Inputs) &&
            (Block==null ? Node.Op is Op.Param or Op.Const or Op.Undef :
                fn.Blocks.Contains(Block) && (Block.Nodes.Contains(Node)||Block.Phis.Contains(Node)));
    }
    private sealed record Captured(Node Load,int Slot,Node Address,Shape Shape,Shape[] AddressSlice);
    private readonly Function _function;
    private readonly ulong _functionAddress, _functionEnd;
    private readonly Node _call;
    private readonly Block _block;
    private readonly CallInfo _info;
    private readonly Shape _callShape;
    private readonly Shape[] _inputShapes;
    private readonly List<ArgSlot> _slotList;
    private readonly ArgSlot[] _slots;
    private readonly Dictionary<Node,(int Slot,Node Address)> _origins;
    private readonly KeyValuePair<Node,(int Slot,Node Address)>[] _originSnapshot;
    private readonly Captured[] _loads;
    private readonly Func<Node,bool> _stillUnused;
    private readonly MethodDef _method;
    private readonly TypeDef _owner;
    private readonly ulong _methodAddress;
    private readonly uint _methodToken;
    private readonly string _methodReturnKey, _ownerKey;
    private readonly TypeSig[] _methodParameterTypes;
    private readonly string[] _methodParameterKeys;
    private readonly MethodAbi _abi;
    private readonly ClosedInterfaceDispatchContract? _binding;
    private readonly List<AbiParam> _parameterList;
    private readonly AbiParam[] _parameters;
    private readonly TypeSig _returnType;
    private readonly ReturnKind _return;
    private readonly int _returnSize;

    private TypedInterfaceStackSnapshot(Function fn,Node call,MethodDef method,MethodAbi abi,Captured[] loads,Func<Node,bool> stillUnused,ClosedInterfaceDispatchContract? binding)
    {
        _function=fn;_functionAddress=fn.Address;_functionEnd=fn.End;_call=call;_block=call.Block!;
        _info=(CallInfo)call.Aux!;_callShape=Shape.Of(call);_inputShapes=call.In.Select(Shape.Of).ToArray();
        _slotList=_info.Slots;_slots=[.._info.Slots];_origins=_info.SpeculativeStackInputs!;
        _originSnapshot=_origins.ToArray();_loads=loads;_stillUnused=stillUnused;_method=method;_owner=method.DeclaringType;
        _methodAddress=method.Address;_methodToken=method.Token;_methodReturnKey=method.ReturnType.Key;
        _ownerKey=_owner.Sig.Key;_methodParameterTypes=method.Parameters.Select(p=>p.Type).ToArray();
        _methodParameterKeys=_methodParameterTypes.Select(t=>t.Key).ToArray();
        _abi=abi;_binding=binding;_parameterList=abi.Params;_parameters=[..abi.Params];
        _returnType=abi.ReturnType;_return=abi.Return;_returnSize=abi.ReturnSize;
    }

    // provenUnusedLoads is supplied only after BuildCall succeeds and the original
    // UntakenSpeculativeStackInput guard still proves absence of semantic/materialized use.
    // Selection guesses, stale provenance and promoted values are not inputs to this API.
    internal static TypedInterfaceStackSnapshot? CaptureSuccessfulInvocation(
        Function function,Node call,MethodDef method,MethodAbi abi,IReadOnlyCollection<Node> provenUnusedLoads,Func<Node,bool> stillUnused,ClosedInterfaceDispatchContract? binding=null)
    {
        if(stillUnused==null || !ReferenceEquals(function.Regs,RegisterModel.Arm64) ||
            !TypedInterfaceFloatingSnapshot.RegisterParameterScalarReturnAbi(method,abi,binding) ||
            !PhysicalSnapshot(call) || call.Block is not {} block || !function.Blocks.Contains(block) ||
            !block.Nodes.Contains(call) || call.Addr<function.Address || call.Addr>=function.End ||
            provenUnusedLoads.Count is <1 or >4 || provenUnusedLoads.Distinct().Count()!=provenUnusedLoads.Count)
            return null;
        var info=(CallInfo)call.Aux!;
        if(info.SpeculativeStackInputs is not {} origins) return null;
        var uses=DeadCode.Uses(function);
        var captured=new List<Captured>();
        foreach(Node load in provenUnusedLoads)
        {
            if(!stillUnused(load) || !origins.TryGetValue(load,out var origin) ||
                !ExactLoad(function,call,load,origin,uses) ||
                PureStackAddress(function,origin.Address) is not {} slice) return null;
            captured.Add(new(load,origin.Slot,origin.Address,Shape.Of(load),slice));
        }
        return new(function,call,method,abi,[..captured],stillUnused,binding);
    }

    // Reuse the original lifter provenance and pure-address proof in the complete
    // interface-search fold. That caller has already proved every retained ABI input;
    // this read-only entry does not broaden this class's independent ABI/Trim contract.
    internal static bool IsOriginalUnusedLoad(Function function, Node call, Node load,
        Dictionary<Node, List<Node>> uses)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || !PhysicalSnapshot(call) ||
            call.Block is not { } block || !function.Blocks.Contains(block) || !block.Nodes.Contains(call) ||
            call.Addr < function.Address || call.Addr >= function.End ||
            call.Aux is not CallInfo { SpeculativeStackInputs: { } origins } ||
            !origins.TryGetValue(load, out var origin)) return false;
        return ExactLoad(function, call, load, origin, uses) && PureStackAddress(function, origin.Address) != null;
    }

    // The original A64 target/x0-x8 prefix remains exact. The existing FP pass may
    // have removed a subset of its low lanes; stack captures may already be partially pruned.
    private static bool PhysicalSnapshot(Node call)
    {
        if(call is not {Dead:false,Op:Op.Call,Type:VT.None,Addr:>0,Block:not null} ||
            call.Aux is not CallInfo {Target:0,Indirect:true,NoReturn:false,Intrinsic:null} info ||
            call.In.Length is <11 or >30 || info.Slots.Count!=call.In.Length) return false;
        int previousFloat=-1,previousStack=-1;bool stack=false;
        for(int i=0;i<call.In.Length;i++)
        {
            Node n=call.In[i];ArgSlot slot=info.Slots[i];
            if(n.Dead) return false;
            if(i<10)
            {
                ArgSlot expected=i==0?new(ArgSlotKind.Target,0):new(ArgSlotKind.IntReg,i-1);
                if(slot!=expected || n.Type!=VT.I64) return false;
            }
            else if(slot.Kind==ArgSlotKind.FloatReg)
            {
                if(stack || slot.Index is <0 or >=32 || slot.Index%4>1 ||
                    slot.Index<=previousFloat || n.Type!=VT.I32) return false;
                previousFloat=slot.Index;
            }
            else if(slot.Kind==ArgSlotKind.Stack)
            {
                if(slot.Index is <0 or >=4 || slot.Index<=previousStack || n.Type!=VT.I64) return false;
                stack=true;previousStack=slot.Index;
            }
            else return false;
        }
        return stack;
    }

    private static bool ExactLoad(Function fn,Node call,Node load,(int Slot,Node Address) origin,
        Dictionary<Node,List<Node>> uses)
    {
        if(origin.Slot is <0 or >=4 ||
            load is not {Dead:false,Op:Op.Load,Type:VT.I64,Aux:null,In.Length:1} ||
            !ReferenceEquals(load.Block,call.Block) || load.Addr!=call.Addr ||
            !ReferenceEquals(load.In[0],origin.Address) || origin.Address.Dead ||
            call.Block is not {} block || !fn.Blocks.Contains(block) ||
            block.Nodes.IndexOf(load)<0 || block.Nodes.IndexOf(load)>=block.Nodes.IndexOf(call) ||
            !uses.TryGetValue(load,out var users) || users.Count!=1 || !ReferenceEquals(users[0],call))
            return false;
        var info=(CallInfo)call.Aux!;
        int matched=0;
        for(int i=0;i<info.Slots.Count;i++)
        {
            if(info.Slots[i]!=new ArgSlot(ArgSlotKind.Stack,origin.Slot)) continue;
            if(!ReferenceEquals(call.In[i],load)) return false;
            matched++;
        }
        return matched==1;
    }

    // Only SP plus literal offsets is eligible. In particular a true Load, Call,
    // Store, projection, phi or unknown value in the address slice cannot disappear.
    // We never erase these ancestors directly; shared SP arithmetic remains available.
    private static Shape[]? PureStackAddress(Function fn,Node address)
    {
        if(!fn.Params.TryGetValue(fn.Regs.StackPointer,out Node? sp)) return null;
        var seen=new HashSet<Node>();var result=new List<Shape>();
        bool Add(Node n)
        {
            if(!seen.Add(n)) return false;
            if(seen.Count>32 || n.Dead || n.Type!=VT.I64 || n.Aux!=null || n.IsEffect) return false;
            Shape shape=Shape.Of(n);
            if(!shape.Unchanged(fn)) return false;
            result.Add(shape);
            if(ReferenceEquals(n,sp))
                return n.Op==Op.Param && n.In.Length==0 && n.Imm==fn.Regs.StackPointer;
            if(n.Op is not (Op.Add or Op.Sub) || n.In.Length!=2 ||
                n.In[1] is not {Dead:false,Op:Op.Const,Type:VT.I64,Aux:null,In.Length:0} offset)
                return false;
            if(!seen.Add(offset) || seen.Count>32) return false;
            Shape literal=Shape.Of(offset);
            if(!literal.Unchanged(fn)) return false;
            result.Add(literal);
            return Add(n.In[0]);
        }
        return Add(address)?[..result]:null;
    }

    private bool Unchanged(Function function,Dictionary<Node,List<Node>> uses)
    {
        if(!ReferenceEquals(function,_function) || function.Address!=_functionAddress || function.End!=_functionEnd ||
            !ReferenceEquals(function.Regs,RegisterModel.Arm64) || !_callShape.Unchanged(function) ||
            !PhysicalSnapshot(_call) || !ReferenceEquals(_call.Block,_block) ||
            !ReferenceEquals(_call.Aux,_info) || !_inputShapes.All(p=>p.Unchanged(function)) ||
            !ReferenceEquals(_info.Slots,_slotList) || !_info.Slots.SequenceEqual(_slots) ||
            !ReferenceEquals(_info.SpeculativeStackInputs,_origins) || _origins.Count!=_originSnapshot.Length ||
            !_originSnapshot.All(p=>_origins.TryGetValue(p.Key,out var value)&&value==p.Value) ||
            !ReferenceEquals(_method.DeclaringType,_owner) || _owner.Sig.Key!=_ownerKey ||
            _method.Address!=_methodAddress || _method.Token!=_methodToken || _method.ReturnType.Key!=_methodReturnKey ||
            _method.Parameters.Length!=_methodParameterTypes.Length ||
            !_method.Parameters.Select(p=>p.Type).SequenceEqual(_methodParameterTypes) ||
            !_method.Parameters.Select(p=>p.Type.Key).SequenceEqual(_methodParameterKeys) ||
            !TypedInterfaceFloatingSnapshot.RegisterParameterScalarReturnAbi(_method,_abi,_binding) ||
            !ReferenceEquals(_abi.Params,_parameterList) || !_abi.Params.SequenceEqual(_parameters) ||
            !ReferenceEquals(_abi.ReturnType,_returnType) || _abi.Return!=_return || _abi.ReturnSize!=_returnSize)
            return false;
        foreach(Captured item in _loads)
            if(!_stillUnused(item.Load) || !item.Shape.Unchanged(function) || !item.AddressSlice.All(p=>p.Unchanged(function)) ||
                !ExactLoad(function,_call,item.Load,(item.Slot,item.Address),uses) ||
                PureStackAddress(function,item.Address)==null) return false;
        return true;
    }

    /// <returns>Removed unused synthetic stack inputs. No real load, call or store is removed.</returns>
    internal static int Trim(Function function,IEnumerable<TypedInterfaceStackSnapshot> captures)
    {
        if(!ReferenceEquals(function.Regs,RegisterModel.Arm64)) return 0;
        int removed=0;
        var uses=DeadCode.Uses(function);
        foreach(TypedInterfaceStackSnapshot proof in captures)
        {
            if(!proof.Unchanged(function,uses)) continue;
            var cut=proof._loads.Select(p=>p.Load).ToHashSet();
            var keep=proof._call.In.Select((n,i)=>(n,i)).Where(p=>!cut.Contains(p.n)).ToArray();
            var next=new CallInfo {
                Target=proof._info.Target,Indirect=proof._info.Indirect,NoReturn=proof._info.NoReturn,
                Intrinsic=proof._info.Intrinsic,Slots=keep.Select(p=>proof._slots[p.i]).ToList(),
                SpeculativeStackInputs=proof._origins.Where(p=>!cut.Contains(p.Key)).ToDictionary(p=>p.Key,p=>p.Value)
            };
            var exceptionProjection=ExceptionScalarState.CallInfoProjection.Prepare(
                function,proof._call,keep.Select(p=>p.n).ToArray(),next.Slots);
            if(exceptionProjection==null||!exceptionProjection.TryApply(next)) continue;
            foreach(Captured item in proof._loads)
            {
                // This is the sole exception for an effect-marked Load: the intact
                // lifter witness, successful typed ABI and sole user prove it synthetic.
                // Its pure address slice is deliberately left for ordinary DCE.
                item.Load.Dead=true;proof._block.Nodes.Remove(item.Load);
            }
            removed+=proof._loads.Length;
        }
        return removed;
    }
}
