using Rewind.Binary;
using Rewind.Analysis.Abi;

namespace Rewind.Analysis.Arm64;

/// <summary>Proves incoming x0 independence through bounded, exact direct callee entries. Unknown ranges and recursion reject.</summary>
public static class Arm64DirectReceiverProof
{
    public static bool IsUnused(ProgramAnalysis program,ulong start,ulong end,bool allowArglessThrow=false)
    {
        (ulong Start,ulong End)? Resolve(ulong target)
        {
            var model=program.Model;
            if(!model.MethodsByAddress.TryGetValue(target,out var methods)||methods.Count!=1||
               model.InstsByAddress.ContainsKey(target)||methods[0].Address!=target||
               methods[0].IsGenericDefinition||methods[0].DeclaringType.IsGenericDefinition||
               program.RangeOf(target) is not {} range)return null;
            return (range.Start,range.End);
        }
        bool nonGeneralReturn = false;
        if (program.Model.MethodsByAddress.TryGetValue(start, out var roots) && roots.Count == 1 &&
            !program.Model.InstsByAddress.ContainsKey(start) && roots[0].Address == start &&
            !roots[0].IsGenericDefinition && !roots[0].DeclaringType.IsGenericDefinition)
            nonGeneralReturn = NonGeneralReturn(program.Abi.For(roots[0], [], []));
        return Through(program.Model.Image,start,end,Resolve,allowArglessThrow?
            target=>program.Helpers.KindAt(target)==Rewind.Analysis.Runtime.HelperKind.ThrowNullReference:null, nonGeneralReturn);
    }

    public static bool NonGeneralReturn(MethodAbi abi) => abi.Known &&
        abi.Return is ReturnKind.Void or ReturnKind.Float or ReturnKind.Double or ReturnKind.FloatAggregate;

    public static bool Through(NativeImage image,ulong start,ulong end,
        Func<ulong,(ulong Start,ulong End)?> resolve,Func<ulong,bool>? arglessThrow=null, bool nonGeneralReturn=false)
    {
        var cache=new Dictionary<(ulong Start,ulong End),bool>();var active=new HashSet<ulong>();int entries=0;
        bool Visit(ulong at,ulong limit,int depth)
        {
            if(depth>8||active.Contains(at))return false;
            if(cache.TryGetValue((at,limit),out bool known))return known;
            if(++entries>32)return false;
            active.Add(at);
            bool result=Arm64ReceiverProof.IsUnused(image,at,limit,arglessThrow:arglessThrow,callKillsIncoming:target=>
                resolve(target) is {} callee&&callee.Start==target&&Visit(callee.Start,callee.End,depth+1),
                allowVoidReturn: depth == 0 && nonGeneralReturn);
            active.Remove(at);cache[(at,limit)]=result;return result;
        }
        return Visit(start,end,0);
    }
}
