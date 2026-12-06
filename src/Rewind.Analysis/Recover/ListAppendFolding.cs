using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>Restore the public List&lt;T&gt;.Add call from the exact inlined
/// version/update/capacity/resize diamond. Both paths must converge or return.
/// Never leave an inaccessible BCL private field in this matched pattern.</summary>
internal static class ListAppendFolding
{
    internal static bool TryFold(HMethod method, SigFactory sigs, HBlock block, NativeImage? image=null)
    {
        if (block.Statements.Count < 4) return false;
        var ss = block.Statements;
        if (!ListAppendRegionProof.Capacity(ss[^1], out HBranch branch,
                out HArrayLength len, out HLocal compareCount, out HBlock slow, out HBlock fast) ||
            !ListAppendRegionProof.SameScope(method, block, fast, slow))
            return false;
        // Optional integer local calculations scheduled between count and
        // capacity test. They neither access memory nor throw, and must not
        // use or overwrite any of the private implementation temporaries.
        int start = -1;
        for (int i = ss.Count - 2; i >= Math.Max(0, ss.Count - 8); i--)
            if (ss[i] is HAssign { Value: HField { Field.Name: "_items" } })
            { start = i; break; }
        if (start < 0 || start + 2 >= ss.Count) return false;
        // The old count may be a public Count read scheduled before _items.
        // Keep that read (and its local) when later code still observes it.
        int countAt = start + 2;
        bool retainedCount = start > 0 &&
            ss[start - 1] is HAssign { Target: HLocal priorCount, Value: HCall } &&
            ReferenceEquals(priorCount.Variable, compareCount.Variable);
        if (retainedCount) countAt = start - 1;
        if (ss[start] is not HAssign { Target: HLocal array,
                Value: HField { Object: HLocal list, Field.Name: "_items" } items } ||
            list.Variable.Type is not GenericInstSig g || g.Definition.FullName != "System.Collections.Generic.List" ||
            g.Definition.Assembly.Name is not ("mscorlib" or "System.Private.CoreLib") ||
            g.Arguments.Length != 1 || g.Arguments[0].ContainsGenericParameter ||
            (g.Arguments[0].IsValueType && g.Arguments[0] is not PrimitiveSig {Element:Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4} &&
                (image==null||image.Arch!=CpuArch.Arm64||Environment.GetEnvironmentVariable("REWIND_NO_VECTOR_LIST_APPEND")!=null||
                 VectorListValue.Dimension(g.Arguments[0],2*image.PointerSize)==0)) ||
            array.Variable.AddressTaken || list.Variable.AddressTaken ||
            array.Variable.Type is not SzArraySig arr || arr.ElementType.Key != g.Arguments[0].Key ||
            ss[start+1] is not HAssign {Target:HField version,Value:HBinary {Op:HBinaryOp.Add,Left:HField previous,Right:HConst one}} ||
            ss[countAt] is not HAssign {Target:HLocal count,Value:var readCount} ||
            count.Variable.AddressTaken)
            return false;
        bool Local(HExpr? e,HVar v)=>e is HLocal l&&ReferenceEquals(l.Variable,v);
        bool Field(HField field,string name)=>field.Field.Name==name && !field.Field.IsStatic &&
            ReferenceEquals(field.Field.DeclaringType,g.Definition)&&Local(field.Object,list.Variable);
        bool One(HConst c)=>c.Value is int x&&x==1 || c.Value is long y&&y==1;
        if (!Field(items,"_items") || !Field(version,"_version") || !Field(previous,"_version") ||
            !ReferenceEquals(version.Field,previous.Field) || !One(one) ||
            !Local(len.Array,array.Variable)||!ReferenceEquals(compareCount.Variable,count.Variable))return false;
        bool CountRead(HExpr e)=> e is HField f&&Field(f,"_size") ||
            e is HCall c&&c.Method.Name=="get_Count"&&ReferenceEquals(c.Method.DeclaringType,g.Definition)&&
            Local(c.This,list.Variable)&&c.Arguments.Length==0;
        if(!CountRead(readCount))return false;
        if (retainedCount && (readCount is not HCall getter || getter.Method.IsStatic ||
            getter.Method.IsVirtual || getter.Method.IsAbstract || getter.Method.IsGenericDefinition ||
            getter.Method.Parameters.Length != 0 || (getter.Method.Flags & MethodDef.AccessMask) != 6 ||
            getter.Method.ReturnType is not PrimitiveSig { Element: Il2CppTypeEnum.I4 } ||
            getter.MethodArguments.Length != 0 || getter.Alternatives.Count != 0 ||
            getter.Constrained != null || getter.ReceiverIndependentTarget != null ||
            getter.DeclaringType?.Key != g.Key || getter.Type?.Key != count.Variable.Type.Key ||
            getter.Method.ReturnType.Key != count.Variable.Type.Key ||
            !g.Definition.Methods.Contains(getter.Method))) return false;
        // A phi/merge local can lack its expression annotation after HIR
        // cleanup. Its declared HVar type is authoritative; conflicting
        // annotations are not accepted.
        TypeSig? EffectiveType(HExpr e)=>e is HLocal l
            ? (e.Type == null || e.Type.Key==l.Variable.Type.Key ? l.Variable.Type : null)
            : e.Type;
        bool Integer(TypeSig? t)=>t is PrimitiveSig {Element:Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4};
        bool Vector(TypeSig? t)=>image!=null&&image.Arch==CpuArch.Arm64&&
            VectorListValue.Dimension(t,2*image.PointerSize)!=0;
        bool vectorElement=Vector(g.Arguments[0]);
        bool Float(TypeSig? t)=>t is PrimitiveSig{Element:Il2CppTypeEnum.R4};
        bool Independent(HVar v)=>!v.AddressTaken&&!ReferenceEquals(v,array.Variable)&&
            !ReferenceEquals(v,count.Variable)&&!ReferenceEquals(v,list.Variable);
        // A vector kept in a typed local may retain the old stack object's
        // AddressTaken bit after the ABI reads were recovered as value
        // operations. Only relax that bit for a direct vector copy, if all
        // remaining uses are proven value uses (not a byref/address escape).
        var copyProofs=new Dictionary<HVar,bool>();
        bool CopyLocal(HVar v)
        {
            if(Independent(v))return true;
            if(!vectorElement||!Vector(v.Type)||v==array.Variable||v==count.Variable||v==list.Variable||
                Environment.GetEnvironmentVariable("REWIND_NO_VECTOR_VALUE_COPY")!=null)return false;
            if(!copyProofs.TryGetValue(v,out bool safe))
            {
                safe=VectorListValue.ValueOnlyLocal(method,sigs,v);
                copyProofs[v]=safe;
            }
            return safe;
        }
        bool PlainVector(HExpr e,int depth=0)
        {
            if(!vectorElement||depth>16)return false;
            TypeSig? t=EffectiveType(e);
            if(!Vector(t)&&!Float(t))return false;
            return e switch
            {
                HArg {Index:>=0}=>true,
                HLocal l=>CopyLocal(l.Variable),
                HConst {Value:float}=>Float(t),
                HField {Object:HLocal l} f=>Float(t)&&Independent(l.Variable)&&Vector(l.Variable.Type)&&
                    ReferenceEquals(f.Field.DeclaringType,l.Variable.Type.Definition)&&!f.Field.IsStatic&&
                    (f.Field.Attrs&FieldDef.AccessMask)==6&&f.Field.Type.Key==t!.Key,
                HBinary {Op:HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or HBinaryOp.Div} b=>
                    Float(t)&&Float(EffectiveType(b.Left))&&Float(EffectiveType(b.Right))&&
                    PlainVector(b.Left,depth+1)&&PlainVector(b.Right,depth+1),
                HNewObject n=>Vector(t)&&VectorListValue.ConstructorShape(image!,n.Constructor,t)&&
                    n.Arguments.Length==n.Constructor.Parameters.Length&&
                    n.Arguments.All(a=>Float(EffectiveType(a))&&PlainVector(a,depth+1)),
                _=>false
            };
        }
        bool SameVector(HExpr a,HExpr b,int depth=0)
        {
            if(depth>16||EffectiveType(a)?.Key!=EffectiveType(b)?.Key||a.GetType()!=b.GetType())return false;
            return (a,b) switch
            {
                (HConst {Value:float x},HConst {Value:float y})=>BitConverter.SingleToUInt32Bits(x)==BitConverter.SingleToUInt32Bits(y),
                (HBinary x,HBinary y)=>x.Op==y.Op&&SameVector(x.Left,y.Left,depth+1)&&SameVector(x.Right,y.Right,depth+1),
                (HNewObject x,HNewObject y)=>ReferenceEquals(x.Constructor,y.Constructor)&&x.Arguments.Length==y.Arguments.Length&&
                    PlainVector(x)&&PlainVector(y)&&x.Arguments.Zip(y.Arguments).All(z=>SameVector(z.First,z.Second,depth+1)),
                _=>HirCleanup.Same(a,b)
            };
        }
        bool SameItem(HExpr a,HExpr b)=>vectorElement?SameVector(a,b):HirCleanup.Same(a,b);

        bool Plain(HExpr e)=>Integer(EffectiveType(e)) && (e switch
        {
            HConst {Value:int or long}=>true,
            HArg {Index:>=0}=>true,
            HLocal l=>!l.Variable.AddressTaken &&
                !ReferenceEquals(l.Variable,array.Variable)&&!ReferenceEquals(l.Variable,count.Variable)&&!ReferenceEquals(l.Variable,list.Variable),
            HBinary {Op:HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor} b=>Plain(b.Left)&&Plain(b.Right),
            _=>false
        });
        int computationStart = retainedCount ? start + 2 : start + 3;
        var computations=ss.Skip(computationStart).Take(ss.Count-computationStart-1).ToArray();
        if(computations.Length>4||computations.Any(s=>s is not HAssign {Target:HLocal dest,Value:var value} ||
            !Independent(dest.Variable)||
            !((Integer(dest.Variable.Type)&&Plain(value))||
                ((Vector(dest.Variable.Type)||Float(dest.Variable.Type))&&
                 EffectiveType(value)?.Key==dest.Variable.Type.Key&&PlainVector(value)))))return false;
        if (block.Scope != -1 && computations.Length != 0) return false;
        if(slow==fast||slow==block||fast==block||slow==method.Blocks[0]||fast==method.Blocks[0]||
            !method.Blocks.Contains(slow)||!method.Blocks.Contains(fast))return false;
        if(fast.Statements is not [HAssign {Target:HField size,Value:HBinary {Op:HBinaryOp.Add,Left:HLocal sz,Right:HConst increment}},
                HAssign {Target:HElement dest,Value:var item},var fastEnd] ||
            !Field(size,"_size")||!ReferenceEquals(sz.Variable,count.Variable)||!One(increment)||
            !Local(dest.Array,array.Variable)||!Local(dest.Index,count.Variable)||
            slow.Statements is not [HEval {Expression:HCall resize},var slowEnd] ||
            resize.Method.Name!="AddWithResize"||!ReferenceEquals(resize.Method.DeclaringType,g.Definition)||
            resize.Method.IsStatic||!Local(resize.This,list.Variable)||resize.Arguments.Length!=1||
            !SameItem(item,resize.Arguments[0])||
            (!(item is HArg or HLocal or HConst)&&!PlainVector(item))||
            (vectorElement&&(!PlainVector(item)||!PlainVector(resize.Arguments[0])))||EffectiveType(item)?.Key!=g.Arguments[0].Key||
            (vectorElement&&EffectiveType(resize.Arguments[0])?.Key!=g.Arguments[0].Key)||
            ConstructorFolding.Mentions(item,array.Variable)||ConstructorFolding.Mentions(item,count.Variable))
            return false;
        if (!ListAppendRegionProof.Continuation(method, block, fast, slow,
                fastEnd, slowEnd, branch.Address, out HStmt continuation)) return false;
        // No other edge or use of the private-array/count temps is allowed.
        foreach(var b in method.Blocks)
        foreach(var s in b.Statements)
        {
            if(ReferenceEquals(b,block)&&ReferenceEquals(s,branch))continue;
            if(s is HJump j&&(j.Target==slow||j.Target==fast)||
               s is HBranch br&&(br.WhenTrue==slow||br.WhenFalse==slow||br.WhenTrue==fast||br.WhenFalse==fast)||
               s is HSwitch sw&&(sw.Default==slow||sw.Default==fast||sw.Targets.Contains(slow)||sw.Targets.Contains(fast)))return false;
            if(b==slow||b==fast||b==block&&ss.IndexOf(s)>=start)continue;
            if(ConstructorFolding.Mentions(s,array.Variable)||
                !retainedCount&&ConstructorFolding.Mentions(s,count.Variable))return false;
        }
        var add=g.Definition.Methods.Where(m=>m.Name=="Add"&&!m.IsStatic&&m.GenericParameters.Length==0&&m.ReturnType.IsVoid&&m.Parameters.Length==1&&
            sigs.Substitute(m.Parameters[0].Type,g.Arguments,[]).Key==g.Arguments[0].Key).ToArray();
        if(add.Length!=1)return false;
        ss.RemoveRange(start,ss.Count-start);
        ss.AddRange(computations);
        ss.Add(new HEval(new HCall{Method=add[0],DeclaringType=g,This=list,Arguments=[item],Type=add[0].ReturnType}){Address=branch.Address});
        ss.Add(continuation);
        method.Blocks.Remove(fast);method.Blocks.Remove(slow);
        method.Locals.Remove(array.Variable);
        if (!retainedCount) method.Locals.Remove(count.Variable);
        method.Notes.Add($"public List.Add restored from complete inlined capacity diamond at 0x{branch.Address:X}");
        return true;
    }
    public static void Run(HMethod method,SigFactory sigs,NativeImage image)
    {
        if(Environment.GetEnvironmentVariable("REWIND_NO_LIST_APPEND_FOLDING")!=null)return;
        foreach(var b in method.Blocks.ToArray())
            if(method.Blocks.Contains(b))TryFold(method,sigs,b,image);
    }
}
