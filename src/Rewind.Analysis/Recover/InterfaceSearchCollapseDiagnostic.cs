using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text.Json;
using System.Threading;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

// Optional, passive first-gate observation. Collectors receive a serialized value,
// never a Function, Node, ABI, mutable collection, or callback into a proof.
internal static class InterfaceSearchCollapseDiagnostic
{
    internal static Action<string>? DiagnosticSink { get; set; }
    internal static Func<ulong, ulong, bool>? DiagnosticSelection { get; set; }
    private static int _diagnosticFailures;
    internal static int DiagnosticFailures => Volatile.Read(ref _diagnosticFailures);

    // Value-only provenance: no HIR/MIR object is exposed to a selector or sink.
    internal readonly record struct CopiedReceiverSite(int SourceId, ulong SourcePc,
        int ReloadId, ulong ReloadPc, int? HirBlock, int? HirScope, ulong? HirPc,
        string? StatementKind, string? ExpressionKind, string? OpaqueKind);

    // References are carried only inside Record and never escape to the selector/sink.
    // A selected snapshot describes existing values; it does not inflate or validate them.
    internal readonly record struct CopiedFieldTypeSite(int SourceId, ulong SourcePc,
        int ReloadId, ulong ReloadPc, string Clause, HLocal Source, HLocal Reload,
        HField? SourceField, HField? ReloadField, bool? SourceInflation, TypeSig? SourceInflated,
        bool? ReloadInflation, TypeSig? ReloadInflated)
    {
        // Existing model rows are consulted only after selection, never by a proof.
        internal FieldDef[]? ModelFields { get; init; }
    }

    internal static void Record(Function function, Node call, string phase, string gate,
        RetainedInterfaceSearchProof.Match? search = null, MethodAbi? abi = null, Node? witness = null,
        TypedInterfaceIntegerSnapshot.Epoch? epoch = null, CopiedReceiverSite? copiedReceiver = null,
        CopiedFieldTypeSite? copiedFieldTypes = null,
        RetainedInterfaceSearchObservation? searchObservation = null)
    {
        Action<string>? sink = DiagnosticSink;
        Func<ulong, ulong, bool>? selection = DiagnosticSelection;
        if (sink == null || selection == null) return;
        try
        {
            // Selection precedes every graph walk and snapshot allocation. It receives
            // only numeric identities and may not affect a recovery decision by throwing.
            if (!selection(function.Address, call.Addr)) return;
            if (searchObservation is { } refusedSearch)
            {
                // Search failures have their own small payload. The former snapshot also
                // serialized every join phi plus 64 graph nodes and exceeded the collector's
                // per-record limit on real callers. The core survives independent compaction.
                object core = refusedSearch.CompactCore();
                object searchDetail = refusedSearch.Describe();
                string semantic = "retained-search-core-v1:" + Convert.ToHexString(SHA256.HashData(
                    System.Text.Encoding.UTF8.GetBytes(JsonSerializer.Serialize(searchDetail)))).ToLowerInvariant();
                CallInfo? info = call.Aux as CallInfo;
                sink(JsonSerializer.Serialize(new {
                    schema = "rewind.interface-search-collapse.first-gate.v1",
                    function = Hex(function.Address), call_pc = Hex(call.Addr), phase,
                    gate = refusedSearch.CompactGate, call = RetainedInterfaceSearchObservation.NodeFact(call),
                    call_info = info == null ? null : new {
                        target = Hex(info.Target), info.Indirect, info.NoReturn,
                        slot_count = info.Slots.Count, input_count = call.In.Length,
                        slots = info.Slots.Take(4).Select(s => new { kind = s.Kind.ToString(), s.Index }).ToArray(),
                        inputs = call.In.Take(4).Select(n => new { n.Id }).ToArray(),
                        truncated = info.Slots.Count > 4 || call.In.Length > 4
                    },
                    search = (object?)null, abi = (object?)null,
                    search_refusal = searchDetail,
                    detail = new { source_semantic = semantic, retained_search_core = core }
                }));
                return;
            }
            string snapshot = JsonSerializer.Serialize(new
            {
                schema = "rewind.interface-search-collapse.first-gate.v1",
                function = Hex(function.Address),
                call_pc = Hex(call.Addr),
                phase,
                // Both actual phi-arm refusals survive a compact-only collector row.
                gate,
                search_refusal = (object?)null,
                call = Describe(call),
                call_info = CallInputs(call),
                abi = DescribeAbi(abi),
                search = DescribeSearch(search),
                join_phis = call.Block is { } join
                    ? join.Phis.Where(n => !n.Dead).Select(Describe).ToArray()
                    : Array.Empty<object?>(),
                witness = Describe(witness),
                witness_users = Users(function, witness),
                epoch = epoch?.DescribeChanges(function),
                copied_receiver = copiedReceiver is { } copied ? new
                {
                    source_id = copied.SourceId,
                    source_pc = Hex(copied.SourcePc),
                    reload_id = copied.ReloadId,
                    reload_pc = Hex(copied.ReloadPc),
                    hir_block = copied.HirBlock,
                    hir_scope = copied.HirScope,
                    hir_pc = copied.HirPc is { } pc ? Hex(pc) : null,
                    statement_kind = copied.StatementKind,
                    expression_kind = copied.ExpressionKind,
                    opaque_kind = copied.OpaqueKind
                } : null,
                // This leaf previously had no detail/source_semantic. Other records retain null.
                // The old stable key ignores detail; the existing semantic projection sees
                // a changed first clause without adding a callback/site. The compact field
                // contract also exposes same-clause definition/stored-key changes. A key
                // digest does not freeze the mutable TypeSig graph described separately below.
                detail = copiedFieldTypes is { } failed ? (object)new
                {
                    source_semantic = "copied-field-type:" + failed.Clause,
                    copied_field_context = DescribeCompactFieldContext(failed)
                } : null,
                copied_field_types = copiedFieldTypes is { } fieldTypes ? DescribeFieldTypes(fieldTypes) : null
            });
            sink(snapshot);
        }
        catch
        {
            // A selector, serialization, or collector failure must not change the
            // original guard result, remove an effect, or abort the current recovery.
            Interlocked.Increment(ref _diagnosticFailures);
        }
    }

    private static string Hex(ulong address) => $"0x{address:X}";
    private static int Identity(object? value) => value == null ? 0 : RuntimeHelpers.GetHashCode(value);

    // Versioned compact contract: [1, same FieldDef reference or null, source, reload].
    // Each side is [load PC, field index, field token, raw owner index,
    // [base64url SHA256 of the complete stored key's UTF16LE code units, key length],
    // equals the model row or null]. An unavailable field keeps its known load PC
    // and has five null columns. Other null columns mean their input was unavailable.
    // No key prefix is used as identity. This is not a digest/proof of the TypeSig graph.
    // Short tuple labels keep the entire worst-case contract inside the default 512 bytes.
    private static object DescribeCompactFieldContext(CopiedFieldTypeSite site)
    {
        static object? Key(TypeSig? type)
        {
            if (type == null) return null;
            string key = type.Key;
            using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
            Span<byte> buffer = stackalloc byte[512];
            for (int at = 0; at < key.Length;)
            {
                int count = Math.Min(256, key.Length - at);
                for (int i = 0; i < count; i++)
                {
                    char c = key[at + i];
                    buffer[2 * i] = (byte)c;
                    buffer[2 * i + 1] = (byte)(c >> 8);
                }
                hash.AppendData(buffer[..(2 * count)]);
                at += count;
            }
            string encoded = Convert.ToBase64String(hash.GetHashAndReset())
                .TrimEnd('=').Replace('+', '-').Replace('/', '_');
            return new object[] { encoded, key.Length };
        }
        object Field(HField? field, ulong pc) => field == null ? new object?[] { pc, null, null, null, null, null } : new object?[]
        {
            pc, field.Field.Index, field.Field.Token, field.Field.DeclaringType?.Index, Key(field.DeclaringType),
            site.ModelFields is { } rows ? (bool?)(field.Field.Index >= 0 && field.Field.Index < rows.Length &&
                ReferenceEquals(rows[field.Field.Index], field.Field)) : null
        };
        return new object?[]
        {
            1, site.SourceField != null && site.ReloadField != null
                ? (bool?)ReferenceEquals(site.SourceField.Field, site.ReloadField.Field) : null,
            Field(site.SourceField, site.SourcePc), Field(site.ReloadField, site.ReloadPc)
        };
    }

    private static object DescribeFieldTypes(CopiedFieldTypeSite site)
    {
        const int typeLimit = 32, argumentLimit = 8, textLimit = 256;
        var types = new List<TypeSig>();
        var ids = new Dictionary<TypeSig, int>(ReferenceEqualityComparer.Instance);
        bool typeLimitReached = false, textLimited = false, argumentsLimited = false;
        object? Text(string? text)
        {
            if (text == null) return null;
            int length = Math.Min(text.Length, textLimit);
            if (length < text.Length && length > 0 && char.IsHighSurrogate(text[length - 1])) length--;
            bool truncated = length < text.Length;
            textLimited |= truncated;
            return new { value = text[..length], input_characters = text.Length, truncated };
        }
        int? TypeId(TypeSig? type)
        {
            if (type == null) return null;
            if (ids.TryGetValue(type, out int known)) return known;
            if (types.Count == typeLimit) { typeLimitReached = true; return null; }
            int id = types.Count; ids.Add(type, id); types.Add(type); return id;
        }
        object? Definition(TypeDef? definition) => definition == null ? null : new
        {
            identity = Identity(definition), definition.Index, token = Hex(definition.Token),
            name = Text(definition.Name), @namespace = Text(definition.Namespace),
            assembly_identity = Identity(definition.Assembly), assembly_name = Text(definition.Assembly?.Name),
            generic_parameter_count = definition.GenericParameters.Length
        };
        object Local(HLocal value) => new
        {
            expression_identity = Identity(value), variable_identity = Identity(value.Variable),
            value.Variable.Index, name = Text(value.Variable.Name), value.Variable.AddressTaken,
            expression_type = TypeId(value.Type), variable_type = TypeId(value.Variable.Type)
        };
        object? Field(HField? field) => field == null ? null : new
        {
            expression_identity = Identity(field), field_identity = Identity(field.Field),
            field.Field.Index, token = Hex(field.Field.Token), name = Text(field.Field.Name),
            field.Field.Offset, owner = Definition(field.Field.DeclaringType),
            raw_type = TypeId(field.Field.Type), expression_type = TypeId(field.Type),
            declaring_type = TypeId(field.DeclaringType), object_type = TypeId(field.Object?.Type),
            object_identity = Identity(field.Object), object_kind = field.Object?.GetType().Name,
            object_local_identity = field.Object is HLocal local ? (int?)Identity(local.Variable) : null
        };
        object source = Local(site.Source), reload = Local(site.Reload);
        object? sourceField = Field(site.SourceField), reloadField = Field(site.ReloadField);
        int? sourceInflated = TypeId(site.SourceInflated), reloadInflated = TypeId(site.ReloadInflated);
        var rows = new List<object>();
        // Identity interning also bounds cycles. Do not call DisplayName,
        // ContainsGenericParameter, a model resolver, or any proof from this walk.
        for (int i = 0; i < types.Count; i++)
        {
            TypeSig type = types[i];
            TypeDef? definition = type switch
            {
                PrimitiveSig p => p.Definition, TypeDefSig d => d.Definition,
                GenericInstSig g => g.Definition, _ => null
            };
            int?[] arguments = type is GenericInstSig generic
                ? generic.Arguments.Take(argumentLimit).Select(TypeId).ToArray() : [];
            int argumentCount = type is GenericInstSig instance ? instance.Arguments.Length : 0;
            argumentsLimited |= argumentCount > argumentLimit;
            TypeSig? element = type switch
            {
                ByRefSig x => x.ElementType, PointerSig x => x.ElementType,
                SzArraySig x => x.ElementType, ArraySig x => x.ElementType, _ => null
            };
            rows.Add(new
            {
                type_id = i, identity = Identity(type), kind = type.GetType().Name,
                key = Text(type.Key), definition = Definition(definition),
                primitive_element = type is PrimitiveSig primitive ? primitive.Element.ToString() : null,
                argument_count = argumentCount, arguments, element_type = TypeId(element),
                generic_parameter = type is GenericParamSig parameter ? new
                {
                    identity = Identity(parameter.Parameter), parameter.Parameter.Index,
                    parameter.Parameter.Position, parameter.Parameter.IsMethodParameter,
                    owner_type_identity = Identity(parameter.Parameter.OwnerType),
                    owner_type_index = parameter.Parameter.OwnerType?.Index,
                    owner_method_identity = Identity(parameter.Parameter.OwnerMethod)
                } : null
            });
        }
        return new
        {
            schema = "rewind.copied-interface-field-types.v1", first_unmet = site.Clause,
            source_id = site.SourceId, source_pc = Hex(site.SourcePc),
            reload_id = site.ReloadId, reload_pc = Hex(site.ReloadPc), source, reload,
            source_field = sourceField, reload_field = reloadField,
            source_inflation = site.SourceInflation, reload_inflation = site.ReloadInflation,
            source_inflated_type = sourceInflated, reload_inflated_type = reloadInflated,
            inflation_null_means = "not-reached", types = rows,
            limits = new { types = typeLimit, arguments = argumentLimit, text_characters = textLimit },
            type_limit_reached = typeLimitReached, arguments_limited = argumentsLimited, text_limited = textLimited,
            type_identity_scope = "same serialized observation only",
            no_additional_proof_evaluation = true
        };
    }

    private static object? Describe(Node? node) => node == null ? null : new
    {
        node.Id,
        pc = Hex(node.Addr),
        op = node.Op.ToString(),
        type = node.Type.ToString(),
        node.Dead,
        immediate = node.Imm,
        block = node.Block?.Id,
        scope = node.Block?.Scope,
        auxiliary_kind = node.Aux?.GetType().Name,
        inputs = node.In.Select(input => new
        {
            input.Id,
            pc = Hex(input.Addr),
            op = input.Op.ToString(),
            type = input.Type.ToString(),
            input.Dead,
            immediate = input.Imm,
            block = input.Block?.Id,
            input_ids = input.In.Select(n => n.Id).ToArray()
        }).ToArray()
    };

    private static object? DescribeBlock(Block? block) => block == null ? null : new
    {
        block.Id,
        block.Scope,
        start = Hex(block.Start),
        end = Hex(block.End),
        predecessors = block.Preds.Select(b => b.Id).ToArray(),
        successors = block.Succs.Select(b => b.Id).ToArray()
    };

    private static object? DescribeSearch(RetainedInterfaceSearchProof.Match? search) => search == null ? null : new
    {
        search.Slot,
        receiver = search.Receiver.Id,
        interface_node = search.Interface.Id,
        entry = search.Entry.Id,
        lookup = Describe(search.Lookup),
        pointer = search.FunctionPointer.Id,
        klass = search.Klass.Id,
        count = search.CountLoad.Id,
        table = search.Table.Id,
        key = search.Key.Id,
        offset = search.Offset.Id,
        start = DescribeBlock(search.Start),
        preheader = DescribeBlock(search.Preheader),
        header = DescribeBlock(search.Header),
        latch = DescribeBlock(search.Latch),
        fast = DescribeBlock(search.Fast),
        slow = DescribeBlock(search.Lookup.Block)
    };

    private static object? DescribeAbi(MethodAbi? abi) => abi == null ? null : new
    {
        identity = Identity(abi),
        abi.Known,
        abi.UsesFullySharedRuntime,
        abi.UsesFullySharedReturnBuffer,
        has_return_buffer = abi.ReturnBuffer != null,
        return_kind = abi.Return.ToString(),
        return_type_identity = Identity(abi.ReturnType),
        abi.ReturnSize,
        abi.ReturnCount,
        parameters = abi.Params.Select(parameter => new
        {
            role = parameter.Role.ToString(),
            pass = parameter.Pass.ToString(),
            parameter.Position,
            parameter.Count,
            type_identity = Identity(parameter.Type)
        }).ToArray()
    };

    private static object? CallInputs(Node call) => call.Aux is not CallInfo info ? null : new
    {
        identity = Identity(info),
        target = Hex(info.Target),
        info.Indirect,
        info.NoReturn,
        slots = info.Slots.Select(slot => new { kind = slot.Kind.ToString(), slot.Index }).ToArray(),
        inputs = call.In.Select(Describe).ToArray(),
        origin_identity = Identity(info.SpeculativeStackInputs),
        origins = info.SpeculativeStackInputs?.OrderBy(p => p.Value.Slot).ThenBy(p => p.Key.Id)
            .Select(p => new { load = Describe(p.Key), slot = p.Value.Slot, address = Describe(p.Value.Address) }).ToArray()
    };

    private static object? Users(Function function, Node? witness)
    {
        if (witness == null) return null;
        Node[] users = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
            .Where(n => !n.Dead && n.In.Any(input => ReferenceEquals(input, witness))).ToArray();
        return new
        {
            total = users.Length,
            truncated = users.Length > 128,
            nodes = users.Take(128).Select(Describe).ToArray()
        };
    }
}
