# Frame address reads

This suite starts from production MIR/HirBuilder and emits the recovered body with BodyEmitter for CLR execution. It does not load a game model or call Recover.

A phi used exclusively by same-width loads remains a managed byref only when every input denotes an exact scalar/reference field of known frame storage or a proved TypeInfo -> static_fields path. At least one location must be in the frame. Edge copies carry addresses; the load stays at its original instruction, so intervening mutation must be observed.

A single-use CSEL followed by an effect-free load may select between a typed frame location and a proved string-literal metadata cell. Only the selected value is evaluated at the original load. Raw integer addresses, null pointer arms, writes through merged addresses and ambiguous layouts remain unresolved.

Metadata path loads and address definitions must dominate their uses in the same exception scope. Pure detached MIR constants and symbolic TypeInfo leaves are handled explicitly: IrBuilder.Const and normalized SlotValue can have no block. A SlotValue still needs the exact metadata-role proof; arbitrary integers do not become metadata.

## Coverage

- Frame/frame and static/frame inputs; mutation after the merge, including complete static struct mutation.
- Reversed predecessor order and two frame offsets; attached and production-style detached constants.
- Original call count/order, exception identity, and null/empty/ordinary out-local string values.
- Refusal of partial/cross-field reads, overlapping fields, mixed types, incompatible EH scope, null/raw addresses, escaping addresses, merged stores, mixed widths and a non-dominating metadata root.

Static candidate associations: saved v16 r10 evidence for Assembly-CSharp 0x0600119E, 0x0600129E and 0x060007CE. The third also has independent unresolved vector operations. These are not whole-method pass claims. Write-address phi 0x06001009 and misaligned NativeArray stores 0x06001849 remain outside this proof.

## Run

From a frozen checkout under the shared validation lock:

    /opt/dotnet10/dotnet run --project tests/FrameAddressReadSmoke/FrameAddressReadSmoke.csproj -c Release

Final marker: FRAME_ADDRESS_READ_PASS. The fixture reports original_hits_claimed=0. Source preparation does not execute it.
