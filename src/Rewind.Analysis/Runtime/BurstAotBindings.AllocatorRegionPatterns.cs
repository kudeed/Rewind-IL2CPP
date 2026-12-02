namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private static readonly AllocatorTemplate UnityTrackerReserve = new(new(
        [
            0xD10203FFu, 0xF9002BFEu, 0xA90657F6u, 0xA9074FF4u, 0xAA0003F4u, 0x52981008u, 0xAA0103F5u, 0x910163E0u,
            0x8B080281u, 0xAA0203F3u, 0x97E3EE16u, 0xF9400680u, 0x6F00E400u, 0x910083E5u, 0x2A1F03E3u, 0x2A1F03E4u,
            0x8B0002A8u, 0xCB0003E9u, 0xD1000508u, 0x8A090115u, 0x52A20008u, 0xAD0183E0u, 0x9AC00AA1u, 0x3D800BE0u,
            0x9AC00902u, 0x910023E8u, 0x9414EF0Du, 0xF94007F6u, 0xB4000156u, 0x52980E08u, 0xAA1503E0u, 0x8B080281u,
            0x942541C4u, 0x92407E63u, 0xAA1403E0u, 0xAA1603E1u, 0xAA1503E2u, 0x97FFFFC0u, 0x910163E0u, 0x97E3EE1Cu,
            0xAA1603E0u, 0xA9474FF4u, 0xA94657F6u, 0xF9402BFEu, 0x910203FFu, 0xD65F03C0u
        ], [10, 26, 32, 37, 39], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerRelease = new(new(
        [
            0xD10243FFu, 0xA9065FFEu, 0xA90757F6u, 0xA9084FF4u, 0xAA0003F5u, 0x52981008u, 0xAA0103F4u, 0x910163E0u,
            0x8B0802A1u, 0xAA0203F3u, 0x97E3EDE8u, 0xF94006B6u, 0x6F00E400u, 0xAA1503E0u, 0xAA1403E1u, 0xAA1F03E3u,
            0x8B160268u, 0xCB1603E9u, 0xD1000508u, 0x8A090113u, 0xAD0183E0u, 0xAA1303E2u, 0x9AD60A77u, 0x3D800BE0u,
            0x97FFFF9Fu, 0x910023E0u, 0x910083E1u, 0xA900DBF4u, 0xF9000FF7u, 0x9414EFEBu, 0x52980E08u, 0xCB1303E0u,
            0x8B0802A1u, 0x94254195u, 0x910163E0u, 0x97E3EDF2u, 0xA9484FF4u, 0xA94757F6u, 0xA9465FFEu, 0x910243FFu,
            0xD65F03C0u
        ], [10, 24, 29, 33, 35], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerDecommit = new(new(
        [
            0xD10183FFu, 0xA90457FEu, 0xA9054FF4u, 0xAA0003F5u, 0x52981008u, 0xAA0103F4u, 0x9100E3E0u, 0x8B0802A1u,
            0xAA0203F3u, 0x97E3ED99u, 0xF94006A1u, 0x6F00E400u, 0x910003E4u, 0xAA1403E0u, 0x2A1F03E3u, 0x8B010268u,
            0xCB0103E9u, 0xD1000508u, 0x8A090113u, 0xAD0083E0u, 0x9AC10A62u, 0x3D8003E0u, 0x9414F0ABu, 0x52980F08u,
            0xCB1303E0u, 0x8B0802A1u, 0x9425414Cu, 0x9100E3E0u, 0x97E3EDA9u, 0xAA1303E0u, 0xA9454FF4u, 0xA94457FEu,
            0x910183FFu, 0xD65F03C0u
        ], [9, 22, 26, 28], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerLookup = new(new(
        [
            0xD35CFC28u, 0x530C6D08u, 0x8B284C08u, 0xF9403109u, 0x92646C28u, 0xB4000389u, 0xD35C9C2Au, 0xB86A7929u,
            0x53187D2Au, 0x7103FD5Fu, 0x54000241u, 0xD35CDC29u, 0xB25C6FEBu, 0xF2A2000Bu, 0x5103FD2Cu, 0x8B0B010Du,
            0x130C7D88u, 0x8B284C08u, 0xF9403109u, 0xAA0D03E8u, 0xB40001A9u, 0x12002D8Au, 0x5103FD8Cu, 0x8B0B010Du,
            0xB86A5929u, 0x53187D2Au, 0x7103FD5Fu, 0x54FFFEA0u, 0x2A0A03EAu, 0x7200293Fu, 0xCB0A7108u, 0x9A8803E0u,
            0xD65F03C0u, 0x2A1F03EAu, 0x17FFFFFAu
        ], [], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerOwner = new(new(
        [
            0xD368FC28u, 0x8B282C08u, 0xF9403108u, 0xB4000088u, 0xD35C9C29u, 0xB8697900u, 0xD65F03C0u, 0x2A1F03E0u,
            0xD65F03C0u
        ], [], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerWrappedReserve = new(new(
        [
            0x926A2448u, 0xF9400809u, 0x7940300Au, 0xB3752848u, 0xF940012Bu, 0xAA0903E0u, 0xB3402948u, 0xF9400163u,
            0xAA0803E2u, 0xD61F0060u
        ], [], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerWrappedRelease = new(new(
        [
            0xF9400800u, 0xF9400008u, 0xF9400503u, 0xD61F0060u
        ], [], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerWrappedCommit = new(new(
        [
            0xF9400800u, 0xF9400008u, 0xF9400903u, 0xD61F0060u
        ], [], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerWrappedDecommit = new(new(
        [
            0xF9400800u, 0xF9400008u, 0xF9400D03u, 0xD61F0060u
        ], [], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerWrappedLookup = new(new(
        [
            0xF9400800u, 0xF9400008u, 0xF9401102u, 0xD61F0040u
        ], [], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerWrappedOwner = new(new(
        [
            0xF81F0FFEu, 0xF9400800u, 0xF9400008u, 0xF9401508u, 0xD63F0100u, 0x330B5400u, 0xF84107FEu, 0xD65F03C0u
        ], [], [], []),
        []);

    private static readonly AllocatorTemplate UnityTrackerSetEntry = new(new(
        [
            0xF81D0FFEu, 0xA90157F6u, 0xA9024FF4u, 0x130C7C28u, 0x2A0103F3u, 0xAA0203F4u, 0x8B284C15u, 0xF8460EA8u,
            0xB4000108u, 0xF94002A8u, 0x12002E69u, 0xA94157F6u, 0xB8295914u, 0xA9424FF4u, 0xF84307FEu, 0xD65F03C0u,
            0x52880000u, 0x942552FFu, 0xAA0003F6u, 0xB40000A0u, 0xB0004D61u, 0x52880000u, 0xF945A021u, 0x94254211u,
            0xAA1603E0u, 0x2A1F03E1u, 0x52880002u, 0x942552B9u, 0xAA1F03E0u, 0xAA1603E1u, 0xAA1503E2u, 0x94254125u,
            0xF100001Fu, 0x54FFFD00u, 0xAA1603E0u, 0x942552F5u, 0xB0004D61u, 0x9287FFE0u, 0xF945A021u, 0x94254201u,
            0x17FFFFE1u
        ], [17, 23, 27, 31, 35, 39], [20, 36], [22, 38]),
        [new(20, 22, 8, 0x0UL, true, true), new(36, 38, 8, 0x0UL, true, true)]);

    private static readonly AllocatorTemplate UnityTrackerSetRange = new(new(
        [
            0xA9BD5FFEu, 0xA90157F6u, 0xA9024FF4u, 0x9240DC28u, 0xD35CDC33u, 0x8B020108u, 0xD35CFD15u, 0x6B15027Fu,
            0x540001E2u, 0xAA0003F4u, 0x12005C76u, 0x52A02017u, 0x2A1603E2u, 0xAA1403E0u, 0x2A1303E1u, 0x97FFFFC8u,
            0x53187EC8u, 0x0B1702C9u, 0x11000673u, 0x7103F91Fu, 0x1A8982D6u, 0x6B1302BFu, 0x54FFFEC1u, 0xA9424FF4u,
            0xA94157F6u, 0xA8C35FFEu, 0xD65F03C0u
        ], [15], [], []),
        []);

    private static readonly AllocatorTemplate UnityAllocatorCas64 = new(new(
        [
            0xD503245Fu, 0x90000E90u, 0x396DC210u, 0x34000070u, 0xC8E07C41u, 0xD65F03C0u, 0xAA0003F0u, 0xC85FFC40u,
            0xEB10001Fu, 0x54000061u, 0xC8117C41u, 0x35FFFF91u, 0xD65F03C0u
        ], [], [1], [2]),
        [new(1, 2, 1, 0x0UL, true, false)]);

    private static readonly AllocatorTemplate UnityAllocatorAddAcquireRelease = new(new(
        [
            0xD503245Fu, 0x90000E90u, 0x396DC210u, 0x34000070u, 0xF8E00020u, 0xD65F03C0u, 0xAA0003F0u, 0xC85FFC20u,
            0x8B100011u, 0xC80FFC31u, 0x35FFFFAFu, 0xD65F03C0u
        ], [], [1], [2]),
        [new(1, 2, 1, 0x0UL, true, false)]);

}
