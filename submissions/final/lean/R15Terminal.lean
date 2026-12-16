-- Adapted from ArthurOstapenko #229 CompactBVerify.L2Recover.
-- H19 replaces only the row format and cut base here. The fixed tables are retained.
import Subfield32Domain
set_option autoImplicit false
namespace Lvm6.CompactB.H19

def payloadBytes : Nat := 59061
def shortFrontBytes : Nat := 14749
def pzBC := shortFrontBytes + payloadBytes
def cutsBC : List Nat := [0,114,228,342,456,542,656,770,884,1026]
def sizesBC := cutsBC.map fun d => pzBC - d
theorem sizes : sizesBC = [73810,73696,73582,73468,73354,73268,73154,73040,72926,72784] ∧
    sizesBC.Nodup ∧ sizesBC.all (fun n ↦ decide (shortFrontBytes ≤ n ∧ n < 246040)) = true := by
  decide +kernel

namespace L2Recover
@[inline] def fkReduce (lo hi : UInt64) : UInt64 :=
  let d := hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  lo ^^^ d ^^^ (d <<< 1) ^^^ (d <<< 3) ^^^ (d <<< 4)

@[inline] def bmul64 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0x1111111111111111
  let x1 := x &&& 0x2222222222222222
  let x2 := x &&& 0x4444444444444444
  let x3 := x &&& 0x8888888888888888
  let y0 := y &&& 0x1111111111111111
  let y1 := y &&& 0x2222222222222222
  let y2 := y &&& 0x4444444444444444
  let y3 := y &&& 0x8888888888888888
  (((x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)) &&& 0x1111111111111111) |||
    (((x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)) &&& 0x2222222222222222) |||
    (((x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)) &&& 0x4444444444444444) |||
    (((x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)) &&& 0x8888888888888888)

@[inline] def rev64 (x : UInt64) : UInt64 :=
  let x := ((x &&& 0x5555555555555555) <<< 1) ||| ((x >>> 1) &&& 0x5555555555555555)
  let x := ((x &&& 0x3333333333333333) <<< 2) ||| ((x >>> 2) &&& 0x3333333333333333)
  let x := ((x &&& 0x0F0F0F0F0F0F0F0F) <<< 4) ||| ((x >>> 4) &&& 0x0F0F0F0F0F0F0F0F)
  let x := ((x &&& 0x00FF00FF00FF00FF) <<< 8) ||| ((x >>> 8) &&& 0x00FF00FF00FF00FF)
  let x := ((x &&& 0x0000FFFF0000FFFF) <<< 16) ||| ((x >>> 16) &&& 0x0000FFFF0000FFFF)
  (x <<< 32) ||| (x >>> 32)

@[inline] def spread64 (x : UInt64) : UInt64 :=
  let x := x &&& 0x00000000FFFFFFFF
  let x := (x ||| (x <<< 16)) &&& 0x0000FFFF0000FFFF
  let x := (x ||| (x <<< 8)) &&& 0x00FF00FF00FF00FF
  let x := (x ||| (x <<< 4)) &&& 0x0F0F0F0F0F0F0F0F
  let x := (x ||| (x <<< 2)) &&& 0x3333333333333333
  (x ||| (x <<< 1)) &&& 0x5555555555555555

@[inline] def fkSq (a : UInt64) : UInt64 :=
  fkReduce (spread64 a) (spread64 (a >>> 32))

@[inline] def fkMulK (a b rb : UInt64) : UInt64 :=
  fkReduce (bmul64 a b) (rev64 (bmul64 (rev64 a) rb) >>> 1)

@[inline] def fkMul (a b : UInt64) : UInt64 :=
  fkMulK a b (rev64 b)


def novelFoldK (w rw cs : Array UInt64) : Nat → Nat → Nat → UInt64
  | 0, _, base => cs.getD base 0
  | bits + 1, half, base =>
    -- The two bottom levels always fold four consecutive coefficients.
    if bits == 1 && half == 2 then
      let w0 := w.getD 0 0
      let r0 := rw.getD 0 0
      let a := cs.getD base 0 ^^^ fkMulK (cs.getD (base + 1) 0) w0 r0
      let b := cs.getD (base + 2) 0 ^^^ fkMulK (cs.getD (base + 3) 0) w0 r0
      a ^^^ fkMulK b (w.getD 1 0) (rw.getD 1 0)
    else
    let lo := novelFoldK w rw cs bits (half >>> 1) base
    let hi := novelFoldK w rw cs bits (half >>> 1) (base + half)
    lo ^^^ fkMulK hi (w.getD bits 0) (rw.getD bits 0)


@[inline] def u128Bytes (re im : UInt64) : ByteArray :=
  ⟨#[re.toUInt8, (re >>> 8).toUInt8, (re >>> 16).toUInt8, (re >>> 24).toUInt8,
     (re >>> 32).toUInt8, (re >>> 40).toUInt8, (re >>> 48).toUInt8, (re >>> 56).toUInt8,
     im.toUInt8, (im >>> 8).toUInt8, (im >>> 16).toUInt8, (im >>> 24).toUInt8,
     (im >>> 32).toUInt8, (im >>> 40).toUInt8, (im >>> 48).toUInt8, (im >>> 56).toUInt8]⟩


def spongeStates : Array UInt64 := #[
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x8030500001e0840c, 0x38ca983082300106, 0x08b0340041c14101,
    0x2002783081a00483, 0x10488c0040d14100, 0x00049840d3042220, 0x11932210b0700202,
    0x40038e20070020f0, 0x31953040d0600010, 0x60030c30241400c2, 0x0000a50434031950,
    0x003e0038090a8080, 0xc400828e0c100043, 0x0022263021081812, 0xc41c018a18108081,
    0x01840c580e382590, 0x3e08505001060000, 0x040c0061063a6584, 0x39801c4809030010,
    0x0a08402100074184, 0x80859c8008192199, 0xc700080080e020e2, 0x008584804017321c,
    0x4100180008e801a1, 0x06000c00c0063266, 0x43e30b96ff110a58, 0xd642c7df22b4173c,
    0xbfd660dfe2e0051d, 0xa303b734f55677e6, 0x37c05e405b01af0c, 0x0b5033314f45c5cb,
    0x44f0fbf5606f647a, 0x34fe5a6214181ed1, 0xb42abc5de738ddd5, 0x7a8e099fe258e5d8,
    0x2d6cbeb27c4bc219, 0xa58159b967a3ad93, 0xa4036d7eaf457157, 0x5f252e8e367f3dc8,
    0x5e8f6ad5d330526e, 0x4fcb128386812f6e, 0x02c154103bd90dd0, 0x375463e874af271c,
    0x1cee752edb4b48f6, 0x36e67b423707dcb0, 0xf36ba8b04378f57a, 0xcfcd9cecd3ade3d5,
    0x7fc73c7b61494b4c, 0xb913d9d348a8e89a, 0x1edca3008e4023a2, 0x309632a97ced9ce8,
    0x96cce37672278288, 0xb8b4102d555463a0, 0x781cb76c1b390af6, 0x5efe9079fbd06374,
    0x8c004295c6f66cea, 0x7063b2fd56e7e2e5, 0x5c202896127a3201, 0xde117f77f405d44b,
    0x93350e8d9591bc9e, 0x4735c6634ea08aa2, 0x479dabb00fd1751d, 0xd06cfd3ab48c6998,
    0xe4c33c7972e95e5c, 0x525049f077812bc0, 0x31a6e97ccae2238d, 0x43976056b7e1952d,
    0x4a71a7f66478dd99, 0x2adef1f0f476bc2f, 0xe9231008af083f0c, 0xf19d1873be49dca9,
    0xf7cc92e1c5618e18, 0x3aba6fb87aad63aa, 0x73f3b6a47154402f, 0x4577f0cb2ccb722a,
    0x4089b1d2ef5d3a26, 0x8409f6c9be239ecb, 0x12657d5a4568ead5, 0x4d9f3e32387e66d3,
    0x3be7f6680bb1c847, 0x61ed7fb0ce6ca6af, 0x3671348a3fbd6487, 0x81e9f633f01dcf03,
    0xab5eefa38e5546d9, 0x8298d4e430062494, 0x3229e84a8e1704c2, 0x56f221867a1b3140,
    0xdb7043cf08757bb2, 0x52de6de69935b888, 0x98a1c2d38194eda1, 0x9af85d4549fb53c7,
    0x667e09de6b59e740, 0xc08877b3d1a7a9f3, 0x5da108d19209739f, 0xe0e096ffe4ff71ea,
    0x77badafbfd43d602, 0x50a13329b93c785f, 0xf8ae145adffbe076, 0x366d5164bb8f0bb5,
    0x438298aa08f16a54, 0x06ee364e771b6bcf, 0xe658feaa402f4bd5, 0xd9c51e50969aab69,
    0x9473996fe1bb4ceb, 0xf51cb0626da6f085, 0xd2ea3cac414eb63b, 0xf55fd4ddbf081e7d,
    0xf666c3286f380b1d, 0xc9e47ebe6f50efb2, 0xd19df82730ea16b5, 0x03fb7294d1438d9b,
    0x40b5bb60943d81fe, 0x65dee655c35a4195, 0x53e3c5f2892e6bdb, 0x908c33b016575e0b,
    0xf135e2a8960f74e2, 0x4c225dea370a687d, 0x46230e694915f13e, 0x11c0069f4d346280,
    0x50b4ad11e821c365, 0xa027d4e0e1cd84da, 0x29ff28d8da171496, 0xe5800698cb3ae5b5,
    0x637658693c47003f, 0x8cbcfd35e82d3301, 0xfbdf32a8511a215a, 0x077cc8c29c4070d1,
    0xa1d7456dd43b2098, 0x628b689b07200e95, 0x67a8fa7ccafb6fcc, 0x4bc8b925db11fc4e,
    0x795330566efd965c, 0x12e5367ba3ec4777, 0x6256066085a1c509, 0x9a956cbbb31fa973,
    0x91282d2c07d3c3ea, 0x55c1963ad365f063, 0x471ab241a976b335, 0x8099b9e1f6f6e869,
    0x321a2cfbb72874a4, 0xf35acbbfb66c85ca, 0x56b6b30b89e00255, 0x84b0356a433bf9a8,
    0x853d1f0e8d821215, 0x508c1b026dafdc95, 0x7345ae61eb7c80a2, 0x87ccc9784dd9d4bf,
    0x3a624359f6a8b2b5, 0x6da5463417ce143f, 0xc801eff982630994, 0xcb967722d7e71945,
    0x8e72c3b2db12a66f, 0xeff0aac9862e6863, 0xcbcfe6fa8917f50f, 0xf0388aed43035577,
    0x76c4ebd02adac11a, 0x88f1abd844d153fd, 0x093ca1652def39a7, 0xafbd5eafaa200412,
    0x3cb75a7d2f1410e1, 0x5bbcb96cfede2e86, 0xedb9f9068bf73fef, 0xf29ee305774f5d41,
    0xdf8594cb00c06448, 0xb22a75014d2fbb08, 0x96cf2f872c22d061, 0x50bcac8b9823c48c,
    0xced2c9104a8bc9a6, 0x1064930f71891b9d, 0x6a81ca651589b15e, 0xa256c27254a4eaa6,
    0xf79babacba12d714, 0xa980d201aecc693b, 0xcb631a23adca9452, 0xdbdb6ee4e7362dc1,
    0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee, 0xbd1547306f80494d,
    0x8b284e056253d057, 0xff97a42d7f8e6fd4, 0x90fee5a0a44647c4, 0x8c5bda0cd6192e76,
    0xad30a6f71b19059c, 0x30935ab7d08ffc64, 0xeb5aa93f2317d635, 0xa9a6e6260d712103,
    0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x01f22f1a11a5569f, 0x05e5635a21d9ae61,
    0x64befef28cc970f2, 0x613670957bc46611, 0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8,
    0x940c7922ae3a2614, 0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b]

def basisScales : Array UInt64 := #[
    0x0000000000000001, 0x5d57376e5f9a7d08, 0x5de204c693f45760, 0xee05d455856c58a6,
    0x42ce19e1636efc4a, 0x11b3831d0c9aed88, 0xaf271db45482960b, 0x55fcb900a94fe5a9,
    0xae0c95525252101b, 0x1a3bda5f75a4ee57, 0xb5c026ccd0422d15, 0xab6632fbb7446fb7,
    0xa5a36b0182356246, 0x4413a99cc68e2acc, 0xbb2a1a4d98c872d1, 0xa4bb84c71450f159,
    0xa334a26eaf7ac449]

def basisInverses : Array UInt64 := #[
    0x0000000000000001, 0x07580a2c50a25052, 0x5eac2bf32a6ea8e0, 0xa9d44ed1d10b7866,
    0xf7aefc57c539606c, 0xad765a18545d7390, 0xf437d2cbb76142e1, 0xaf48f66b9bfcc71a,
    0xb3180035ec2fd383, 0x1d05bb136560e9ec, 0x5019f423c99cc54d, 0x1795356c6a60f06d,
    0xe682b3658967e9a6, 0xbc786ed5ab1de09b, 0x5ef7fc2259193da5, 0x06db7582569c9f9d,
    0xef60539bf483b2d3]

def spongeFirst : Array UInt64 := Array.ofFn fun idx : Fin 128 =>
  spongeStates.getD (8 * (idx.val % 16) + idx.val / 16) 0

def spongeMiddle : Array UInt64 := Array.ofFn fun idx : Fin 64 =>
  spongeStates.getD (128 + 8 * (idx.val % 8) + idx.val / 8) 0

def spongeLast : Array UInt64 := Array.ofFn fun idx : Fin 32 =>
  spongeStates.getD (192 + 8 * (idx.val % 4) + idx.val / 4) 0



/-- Five narrow codes occupy four bytes each (slots 35, 34, 33, 31, 29 at wire offsets 48, 52, 56, 68, 80). -/
def narrow (raw : ByteArray) (j : Nat) : ByteArray :=
  let word := (List.range 4).foldl (fun v i => v + (raw.get! (j+i)).toNat * 256^i) 0
  (u128Bytes (Lvm6.Subfield32.encode word).toUInt64 0).extract 0 8

def expandRows (raw : ByteArray) : ByteArray :=
  raw.extract 0 48 ++ narrow raw 48 ++ narrow raw 52 ++ narrow raw 56 ++
    raw.extract 60 68 ++ narrow raw 68 ++ raw.extract 72 80 ++ narrow raw 80 ++ raw.extract 84 raw.size

def copies (word : UInt64) := u128Bytes word word ++ (u128Bytes word 0).extract 0 8

def restore (r : ByteArray) (first middle last : UInt64) : ByteArray :=
  ByteArray.mk (Array.replicate 32 0) ++ r.extract 0 120 ++ (u128Bytes last 0).extract 0 8 ++
    r.extract 120 144 ++ copies middle ++ r.extract 144 184 ++ copies first ++
    r.extract 184 224 ++ copies first ++ r.extract 224 256

def recoverSponge (pos : Nat) (raw : ByteArray) : ByteArray :=
  let (_, weights) := (List.range 17).foldl (fun (value, weights) bit =>
    (fkMul value (value ^^^ basisScales.getD bit 0), weights.push (fkMul value (basisInverses.getD bit 0))))
    ((Lvm6.Subfield32.encode pos).toUInt64, #[])
  let raw := expandRows raw
  let scale := (List.range 10).foldl (fun product bit => fkMul product (1 ^^^ weights.getD bit 0)) 1
  let high := weights.extract 10 17
  let rev := high.map rev64
  let first := fkMul scale (novelFoldK high rev spongeFirst 7 64 0)
  -- Both remaining coefficient tables repeat across high bit 3.
  -- In the novel basis each repeated pair contributes (1 + w₃) times one copy.
  let shared := fkMul scale (1 ^^^ high.getD 3 0)
  let mid := high.extract 0 3 ++ high.extract 4 7
  let rmid := rev.extract 0 3 ++ rev.extract 4 7
  let middle := fkMul shared (novelFoldK mid rmid spongeMiddle 6 32 0)
  let last := fkMul (fkMul shared (1 ^^^ high.getD 0 0))
    (novelFoldK (mid.extract 1 6) (rmid.extract 1 6) spongeLast 5 16 0)

  restore raw first middle last

theorem size_bytes (a b : UInt64) : (u128Bytes a b).size = 16 := rfl

theorem size_narrow (raw : ByteArray) (i : Nat) : (narrow raw i).size = 8 := by
  simp [narrow, ByteArray.size_extract, size_bytes]

theorem size_expandRows (r : ByteArray) (h : r.size = 236) : (expandRows r).size = 256 := by
  simp [expandRows, size_narrow, h, ByteArray.size_extract]

theorem size_restore (r : ByteArray) (a b c : UInt64) (h : r.size = 256) :
    (restore r a b c).size = 368 := by
  simp [restore, copies, size_bytes, h, ByteArray.size_extract, show (ByteArray.mk (Array.replicate 32 0)).size = 32 from rfl]

theorem size_recoverSponge (pos : Nat) (raw : ByteArray) (h : raw.size = 236) :
    (recoverSponge pos raw).size = 368 := by
  unfold recoverSponge
  exact size_restore _ _ _ _ (size_expandRows raw h)

end L2Recover
#print axioms sizes
#print axioms L2Recover.size_recoverSponge
#print axioms Lvm6.Subfield32.coordinates_exact
end Lvm6.CompactB.H19
