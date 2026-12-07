using System.Buffers.Binary;
using System.Security.Cryptography;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class IncomingObjectAggregateStoreCases
{
    // Complete saved N11 original instruction bodies. Their metadata also matters:
    // BundleAssetHandle<T> has m_Asset:T and m_Lease:BundleReleaseLease, both
    // references when T is GameObject. See ManagedAggregateZeroSmoke/native-case.json
    // for the independently saved TypeDef 0200007E / FieldDefs 0400026A, 0400026B.
    // The old reference/long model remains a separate valid shape, not an original
    // metadata fixture; it missed the two-reference refusal in the real methods.
    // Assembly-CSharp:0x060008C2 / 13789, 0x228AEA0..0x228AEB0
    private const string SetterBytes = "010C01F8E1031FAA020400F9138AF217";
    private const string SetterSha = "b1601c2eb36bdad372469221e58e21e5116057e97d3f9a954aff31b9e8a5cfbe";
    // Assembly-CSharp:0x060008C4 / 13791, 0x228AEEC..0x228AF24
    private const string ConstructorBytes =
        "FE57BEA9F44F01A9F40301AAE1031FAAF30302AAF50300AAE0546994B40E01F8B30600F9" +
        "F44F41A9E00315AAE1031FAAFE57C2A8F689F217";
    private const string ConstructorSha = "f597f427cd4a1dcbd358d8e80cdc10b0132c5cf2203a6eef4fd06425cec6ab2a";
    private const ulong Setter = 0x228AEA0, Constructor = 0x228AEEC;
    private const ulong Barrier = 0x1F2D6F8, ObjectConstructor = 0x3CE0284;
    private const string Note = "object aggregate store barrier (original incoming integer pair,";
    private static int _checks, _positive, _negative;

    internal static void Run()
    {
        _checks = _positive = _negative = 0;
        Check(Convert.ToHexString(SHA256.HashData(Convert.FromHexString(SetterBytes))).Equals(
            SetterSha, StringComparison.OrdinalIgnoreCase), "original setter byte pin");
        Check(Convert.ToHexString(SHA256.HashData(Convert.FromHexString(ConstructorBytes))).Equals(
            ConstructorSha, StringComparison.OrdinalIgnoreCase), "original constructor byte pin");
        Accept(new Fixture(twoReferences: true), "original setter with closed asset/lease reference fields");
        Accept(new Fixture(constructor: true, twoReferences: true),
            "original constructor with closed asset/lease fields, saved x19/x20 lanes and base call");
        Accept(new Fixture(twoReferences: true, reverse: true), "two references in reversed native store order");
        Accept(new Fixture(twoReferences: true, markHigh: true), "whole two-reference assignment covers high-leaf mark");
        Accept(new Fixture(), "separate reference/scalar setter control");
        Accept(new Fixture(constructor: true), "separate reference/scalar constructor control");
        Accept(new Fixture(reverse: true), "reference/scalar words in reversed store order");
        Accept(new Fixture(referenceHigh: true), "separate scalar/reference shape with exact high-leaf mark");
        Reject(new Fixture(twoReferences: true, wrongLane: true), "second reference cannot come from another entry register");
        Reject(new Fixture(twoReferences: true, omitHighWord: true), "low reference store cannot cover an absent high reference store");
        Reject(new Fixture(twoReferences: true, markOutside: true), "adjacent scalar field cannot stand for either reference leaf");
        Reject(new Fixture(twoReferences: true, mismatchedClosedArgument: true), "different closed argument type cannot bind the original field");
        Reject(new Fixture(wrongMark: true), "scalar mark address cannot witness reference write");
        Reject(new Fixture(wrongLane: true), "different entry register cannot replace high argument word");
        Reject(new Fixture(gap: true), "intervening unwitnessed store cannot be crossed");
        Reject(new Fixture(proved: false), "ordinary helper cannot authorize GC mark elision");
        Reject(new Fixture(nonVoid: true), "tail mark cannot erase non-void native return");
        var wrongParameter = new Fixture();
        wrongParameter.Function.Params[2].Imm = 3;
        Reject(wrongParameter, "original parameter register identity is required");
        var wrongCaller = new Fixture();
        wrongCaller.Data.Caller.Address += 4;
        Reject(wrongCaller, "caller identity cannot be moved from original native start");
        Console.WriteLine($"INCOMING_OBJECT_AGGREGATE_STORE_PASS positive={_positive} negative={_negative} checks={_checks}");
    }

    private static void Check(bool value, string message, Fixture? fixture = null,
        HMethod? body = null, string? shown = null)
    {
        if (!value)
        {
            if (fixture != null && body != null) DescribeFailure(fixture, body, shown, message);
            throw new InvalidOperationException("incoming object aggregate: " + message);
        }
        _checks++;
    }

    private static void DescribeFailure(Fixture fixture, HMethod body, string? shown, string message)
    {
        string Describe(HExpr expression, int depth = 0)
        {
            string type = expression.Type?.Key ?? "<null>";
            if (depth >= 6) return $"{expression.GetType().Name}:{type}";
            return expression switch
            {
                HArg argument => $"arg({argument.Index}):{type}",
                HField field => $"field(index={field.Field.Index},token=0x{field.Field.Token:X8}," +
                    $"name={field.Field.Name},type={type},declaring={field.DeclaringType?.Key ?? "<null>"}," +
                    $"object={(field.Object == null ? "<null>" : Describe(field.Object, depth + 1))})",
                HConv conversion => $"conv({conversion.Kind}):{type}<-{Describe(conversion.Operand, depth + 1)}",
                _ => $"{expression.GetType().Name}:{type}",
            };
        }
        Console.Error.WriteLine("INCOMING_OBJECT_AGGREGATE_FAILURE " + message);
        Console.Error.WriteLine($"caller={fixture.Data.Caller.Name}@0x{fixture.Data.Caller.Address:X} " +
            $"payload={fixture.Payload.Key} target={fixture.Field.Name}/{fixture.Field.Index}/0x{fixture.Field.Token:X8}");
        foreach (FieldDef field in fixture.Data.Token.Fields)
            Console.Error.WriteLine($"declared leaf={field.Name} index={field.Index} token=0x{field.Token:X8} " +
                $"attrs=0x{field.Attrs:X4} raw_type={field.Type.Key}");
        foreach (HAssign assignment in body.Blocks.SelectMany(block => block.Statements).OfType<HAssign>())
            Console.Error.WriteLine($"assignment@0x{assignment.Address:X}: " +
                Describe(assignment.Target) + " <- " + Describe(assignment.Value));
        Console.Error.WriteLine("problems: " + string.Join("; ", body.Problems));
        Console.Error.WriteLine("notes: " + string.Join("; ", body.Notes));
        Console.Error.WriteLine(shown ?? HirPrinter.Canonical(body));
    }

    private static void Accept(Fixture fixture, string label)
    {
        HMethod body = fixture.Build();
        string shown = HirPrinter.Canonical(body);
        void Require(bool value, string message) => Check(value, message, fixture, body, shown);
        Require(body.Problems.Count == 0, label + ": " + string.Join("; ", body.Problems));
        Require(body.Notes.Any(n => n.StartsWith(Note, StringComparison.Ordinal)), label + ": caller proof selected");
        Require(!shown.Contains("__WriteBarrier", StringComparison.Ordinal), label + ": no residual mark");
        Require(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
            HasField(a.Target, fixture.Field)), label + ": managed target assignment is retained");
        if (fixture.TwoReferences)
            Require(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                a.Target is HField field && ReferenceEquals(field.Field, fixture.Field) &&
                a.Target.Type == fixture.Payload && a.Value is HArg { Index: 0 } argument && argument.Type == fixture.Payload),
                label + ": complete typed incoming assignment retains both distinct reference fields");
        if (fixture.Constructor)
        {
            var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
            int store = Array.FindIndex(statements, s => s is HAssign a && HasField(a.Target, fixture.Field));
            int baseCall = Array.FindIndex(statements, s => s is HEval { Expression: HCall call } &&
                call.Method.Name == ".ctor" && call.Method.Address == ObjectConstructor);
            Require(baseCall >= 0 && store > baseCall, label + ": original base constructor remains before the field assignment");
        }
        Require(body.Blocks.SelectMany(b => b.Statements).OfType<HReturn>().Any(), label + ": original void tail return");
        _positive++;
    }

    private static void Reject(Fixture fixture, string label)
    {
        HMethod body = fixture.Build();
        string shown = HirPrinter.Canonical(body);
        void Require(bool value, string message) => Check(value, message, fixture, body, shown);
        Require(!body.Notes.Any(n => n.StartsWith(Note, StringComparison.Ordinal)), label + ": exact rule refuses");
        Require(shown.Contains("__WriteBarrier", StringComparison.Ordinal) ||
            body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            label + ": unresolved helper is retained");
        _negative++;
    }

    private static bool HasField(HExpr expression, FieldDef field)
    {
        for (int depth = 0; depth < 12 && expression is HField current; depth++)
        {
            if (ReferenceEquals(current.Field, field)) return true;
            if (current.Object == null) break;
            expression = current.Object;
        }
        return false;
    }

    private sealed class Fixture
    {
        internal readonly SingleReferenceMetadata Data;
        internal readonly ProgramAnalysis Analysis;
        internal readonly Function Function;
        internal readonly FieldDef Field;
        internal readonly bool Constructor, TwoReferences;
        internal readonly TypeSig Payload;

        internal Fixture(bool constructor = false, bool reverse = false, bool referenceHigh = false,
            bool wrongMark = false, bool wrongLane = false, bool gap = false, bool proved = true, bool nonVoid = false,
            bool twoReferences = false, bool omitHighWord = false, bool markOutside = false,
            bool mismatchedClosedArgument = false, bool markHigh = false)
        {
            Constructor = constructor; TwoReferences = twoReferences;
            ulong start = constructor ? IncomingObjectAggregateStoreCases.Constructor : Setter;
            byte[] bytes = Convert.FromHexString(constructor ? ConstructorBytes : SetterBytes);
            if (!constructor && (reverse || referenceHigh || wrongMark || wrongLane || gap || omitHighWord || markOutside || markHigh))
            {
                var words = new List<uint>();
                if (reverse) words.Add(0xF9000C02u); // str x2,[x0,#24], before updating x0
                words.Add(0xF8010C01u);              // str x1,[x0,#16]!
                words.Add(0xAA1F03E1u);
                if (!reverse) words.Add(omitHighWord ? 0xD503201Fu : wrongLane ? 0xF9000403u : 0xF9000402u);
                if (gap) words.Add(0xF900081Fu);     // unrelated scalar store at this+32
                if (markOutside) words.Add(0x91004000u); // address of this.Other, outside the aggregate
                else if (referenceHigh || wrongMark || markHigh) words.Add(0x91002000u);
                ulong branch = start + (ulong)words.Count * 4;
                words.Add(0x14000000u | (uint)(((long)Barrier - (long)branch) >> 2) & 0x03ffffffu);
                bytes = new byte[words.Count * 4];
                for (int i = 0; i < words.Count; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), words[i]);
            }
            var image = new Image(bytes, start);
            Data = new SingleReferenceMetadata(image);
            var generic = new GenericParam { Index = 80, Name = "T", Position = 0, OwnerType = Data.Token };
            Data.Token.GenericParameters = [generic];
            FieldDef reference = Data.Token.Fields[0];
            reference.Type = Data.Model.Sigs.GenericParam(generic);
            reference.Offset = -1;
            TypeSig argument = Data.Object, secondType = Data.Long;
            if (twoReferences)
            {
                var assets = new AssemblyModel { Name = "SolitarySpark.AssetBundle" };
                var engine = new AssemblyModel { Name = "UnityEngine.CoreModule" };
                TypeDef ReferenceType(string name, string ns, AssemblyModel assembly, int index, uint token)
                {
                    var definition = new TypeDef { Name = name, Namespace = ns, Assembly = assembly,
                        Index = index, Token = token, Flags = 1, BaseType = Data.Model.FindType("System.Object")!.Sig };
                    definition.Sig = Data.Model.Sigs.TypeDef(definition);
                    return definition;
                }
                var asset = ReferenceType("GameObject", "UnityEngine", engine, Data.Model.Types.Length, 0);
                var lease = ReferenceType("BundleReleaseLease", "SolitarySpark.AssetBundle", assets,
                    Data.Model.Types.Length + 1, 0x02000088);
                Data.Model.Types = [.. Data.Model.Types, asset, lease];
                Data.Model.Assemblies = [.. Data.Model.Assemblies, assets, engine];
                Data.Token.Name = "BundleAssetHandle`1"; Data.Token.Namespace = "SolitarySpark.AssetBundle";
                Data.Token.Assembly = assets; Data.Token.Token = 0x0200007E; Data.Token.Flags = 1048841;
                reference.Name = "m_Asset"; reference.Token = 0x0400026A; reference.Attrs = 33;
                argument = asset.Sig; secondType = lease.Sig;
            }
            var second = new FieldDef { Index = 81, Name = twoReferences ? "m_Lease" : "Generation",
                Token = twoReferences ? 0x0400026Bu : 0u, DeclaringType = Data.Token,
                Type = secondType, Offset = -1, Attrs = twoReferences ? (ushort)33 : (ushort)6 };
            Data.Token.Fields = referenceHigh ? [second, reference] : [reference, second];
            TypeSig payload = Payload = Data.Model.Sigs.GenericInst(Data.Token, [argument]);
            Field = new FieldDef { Index = 82, Name = "Handle", DeclaringType = Data.Host,
                Type = payload, Offset = 16, Attrs = 6 };
            var tail = new FieldDef { Index = 83, Name = "Other", DeclaringType = Data.Host,
                Type = Data.Long, Offset = 32, Attrs = 6 };
            Data.Host.Fields = [Field, tail];
            Data.Model.Fields = [.. Data.Host.Fields, .. Data.Token.Fields, .. Data.Wrapper.Fields, .. Data.State.Fields];
            Data.Caller.Address = start;
            Data.Caller.Name = constructor ? ".ctor" : "set_Handle";
            Data.Caller.ReturnType = nonVoid ? Data.Long : Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            TypeSig parameterType = mismatchedClosedArgument ? Data.Model.Sigs.GenericInst(Data.Token, [Data.Object]) : payload;
            Data.Caller.Parameters = [new ParamDef { Position = 0, Name = "value", Type = parameterType }];
            Data.Model.MethodsByAddress.Add(start, [Data.Caller]);
            if (constructor)
            {
                TypeDef root = Data.Model.FindType("System.Object")!;
                var ctor = new MethodDef { Index = 1, Name = ".ctor", DeclaringType = root, Flags = 6,
                    Address = ObjectConstructor, ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [] };
                root.Methods = [ctor];
                Data.Model.Methods = [Data.Caller, ctor];
                Data.Model.MethodsByAddress.Add(ObjectConstructor, [ctor]);
            }
            var helpers = new Helpers();
            helpers.Add(Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing exact mark-only contract")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
            Analysis = new ProgramAnalysis(Data.Model, helpers);
            var lifter = new A64Lifter(new Context(image));
            Function = lifter.Lift(start);
            Check(lifter.UnsupportedCounts.Count == 0 && Function.Problems.Count == 0,
                "complete original fixture lifts: " + string.Join("; ", Function.Problems));
            ParkedAddresses.Canonicalize(Function);
            DeadCode.Run(Function);
        }

        internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod {
            Method = Data.Caller, Abi = Analysis.Abi.For(Data.Caller, [], []),
            Function = Function, Normalization = new NormalizeResult(),
        }).Build();
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image(byte[] bytes, ulong start)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = start; Memory = bytes;
            Sections.Add(new ImageSection(".text", start, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
        }
    }

    private sealed class Context(NativeImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) =>
            address == image.MemoryStart || address == Barrier || address == ObjectConstructor;
        public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => target == Barrier
            ? new CallShape { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4],
                IsDouble = new bool[4], Returns = CallReturn.Void, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) }
            : target == ObjectConstructor
            ? new CallShape { Count = 2, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)],
                IsFloat = new bool[4], IsDouble = new bool[4], Returns = CallReturn.Void }
            : null;
        public CallReturn ReturnOf(ulong target) => CallReturn.Void;
    }
}
