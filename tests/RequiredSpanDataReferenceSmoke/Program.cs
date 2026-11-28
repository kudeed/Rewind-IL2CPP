using System.Collections;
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

if (args.Length != 2) throw new ArgumentException("Expected original native SO and metadata schema");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Original Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "span-data-reference"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
var float3 = model.FindType("Unity.Mathematics.float3")?.Sig ?? throw new InvalidDataException("Original float3 metadata absent");
var byReference = model.FindType("System.ByReference`1") ?? throw new InvalidDataException("Original ByReference metadata absent");
TypeSig[] elements = [float3, model.Sigs.Primitive(Il2CppTypeEnum.I4)];
HirBuilder Setup()
{
    var method = new MethodDef { Name = "InlinedSpanReference", DeclaringType = model.FindType("System.Object")!, Flags = MethodDef.Static, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; fn.Blocks.Add(block);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    typeof(HirBuilder).GetField("_block", hidden)!.SetValue(builder, block);
    typeof(HirBuilder).GetField("_cur", hidden)!.SetValue(builder, new HBlock { Id = 0 });
    return builder;
}
HExpr? Reference(HirBuilder builder, HExpr original) => (HExpr?)typeof(HirBuilder).GetMethod("SpanDataReference", hidden)!.Invoke(builder, [original]);
int cases = 0;
foreach (string name in new[] { "System.Span`1", "System.ReadOnlySpan`1" })
foreach (TypeSig element in elements)
{
    var definition = model.FindType(name) ?? throw new InvalidDataException("Original Span metadata absent");
    var spanType = model.Sigs.GenericInst(definition, [element]);
    var referenceType = model.Sigs.GenericInst(byReference, [element]);
    var pointerSlot = analysis.Layouts.Of(spanType).Fields.Single(f => f.Field.Name == "_pointer");
    var valueSlot = analysis.Layouts.Of(referenceType).Fields.Single(f => f.Field.Name == "_value");
    var span = new HLocal(new HVar { Name = "originalSpanIncludingEmpty", Type = spanType }) { Type = spanType };
    var pointer = new HField { Object = span, Field = pointerSlot.Field, DeclaringType = spanType, Type = referenceType };
    var integerView = new HField { Object = pointer, Field = valueSlot.Field, DeclaringType = referenceType, Type = valueSlot.Type };
    foreach (HExpr shape in new HExpr[] { pointer, integerView })
    {
        var builder = Setup();
        HExpr? restored = Reference(builder, shape);
        Check(restored is HCall { Method.Name: "GetReference", This: null, Arguments.Length: 1, MethodArguments.Length: 1, Type: ByRefSig }, "Exact Span pointer chain did not become the public managed-reference contract");
        var call = (HCall)restored!;
        Check(ReferenceEquals(call.Arguments[0], span) && call.MethodArguments[0].Key == element.Key && call.Type!.ElementType!.Key == element.Key &&
            call.Method.DeclaringType.ReflectionName == "System.Runtime.InteropServices.MemoryMarshal", "Original Span owner or closed element identity changed");
        Check(model.Sigs.Substitute(call.Method.Parameters[0].Type, [], [element]).Key == spanType.Key, "Span/ReadOnlySpan overload was guessed");
        cases++;
    }
    // Exercise the real original-load path, including FieldPlace stopping at
    // the complete one-word _pointer wrapper before scalarization.
    var actual = Setup();
    var address = new Node { Op = Op.Param, Type = VT.I64, Imm = 99 };
    var meanings = (IDictionary)typeof(HirBuilder).GetField("_sem", hidden)!.GetValue(actual)!;
    meanings.Add(address, Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SRef", true)!, [span, spanType])!);
    var load = new Node { Op = Op.Load, Type = VT.I64, In = [address] };
    object semantic = (typeof(HirBuilder).GetMethod("LoadSem", hidden) ?? throw new MissingMethodException("Exact original LoadSem(Node) entry missing")).Invoke(actual, [load])!;
    HExpr read = (HExpr)semantic.GetType().GetField("Expr")!.GetValue(semantic)!;
    Check(read is HCall { Method.Name: "GetReference", Type: ByRefSig }, "Original pointer load still scalarizes to nint/long before address decomposition");
    meanings.Add(load, semantic);
    if (element.Key == float3.Key)
    {
        for (int lane = 0; lane < 3; lane++)
        {
            var index = new Node { Op = Op.Param, Type = VT.I64, Imm = 100 + lane };
            var scalarIndex = new HLocal(new HVar { Name = "nativeDynamicIndex" + lane, Type = model.Sigs.Primitive(Il2CppTypeEnum.I8) }) { Type = model.Sigs.Primitive(Il2CppTypeEnum.I8) };
            meanings.Add(index, Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, [scalarIndex])!);
            var stride = new Node { Op = Op.Mul, Type = VT.I64, In = [index, new Node { Op = Op.Const, Type = VT.I64, Imm = 12 }] };
            var offset = new Node { Op = Op.Add, Type = VT.I64, In = [load, stride] };
            offset = new Node { Op = Op.Add, Type = VT.I64, In = [offset, new Node { Op = Op.Const, Type = VT.I64, Imm = lane * 4 }] };
            object place = typeof(HirBuilder).GetMethod("ResolvePlace", hidden)!.Invoke(actual, [offset, 4])!;
            Check(place.GetType().Name == "PLocation", "Original float3 Span byte stride is still untyped/several-index");
            var field = place.GetType().GetProperty("Location")!.GetValue(place) as HField;
            Check(field != null && field.Field.Name == new[] { "x", "y", "z" }[lane] && field.Type is PrimitiveSig { Element: Il2CppTypeEnum.R4 }, "Original Span float3 lane or numeric type changed");
            cases++;
        }
    }
    // No Span[0] or GetPinnableReference is introduced: their behavior for an
    // empty Span differs from retaining the original first-element location.
    var fake = new FieldDef { Name = "_pointer", DeclaringType = definition, Type = pointerSlot.Field.Type };
    Check(Reference(Setup(), new HField { Object = span, Field = fake, DeclaringType = spanType, Type = referenceType }) == null, "A matching field name bypassed original field identity");
    Check(Reference(Setup(), new HConst(123L, model.Sigs.Primitive(Il2CppTypeEnum.I))) == null, "Arbitrary nint was guessed to be a Span address");
    var mismatch = model.Sigs.GenericInst(byReference, [model.Sigs.Primitive(Il2CppTypeEnum.U8)]);
    Check(Reference(Setup(), new HField { Object = span, Field = pointerSlot.Field, DeclaringType = spanType, Type = mismatch }) == null, "Different Span and ByReference elements were conflated");
    var copied = new HLocal(new HVar { Name = "unprovenCopiedPointer", Type = referenceType }) { Type = referenceType };
    Check(Reference(Setup(), copied) == null, "An unproven isolated wrapper borrowed a missing Span owner");
}
Console.WriteLine("SPAN_DATA_REFERENCE_PASS actual-original-load public-contract exact-overloads float3-byte-strides owner-identity empty-span-location negative16 cases=" + cases);
