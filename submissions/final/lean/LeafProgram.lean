import LvmQLinkBridge
import Lvm6VMulB
import ProjectedReadCols
import LvmCompile

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace Lvm6.Leaf
open RecursionFast Lvm.X Lvm.FS

/-- The same register program defines the interpretation of every log entry and
the verifier check. The machine compiler uses registers 64 through 135. -/
inductive Cmd where
  | lit (d : Nat) (k : UInt64)
  | bit (d a : Nat) (b k : UInt64)
  | scale (d a : Nat) (k : UInt64)
  | mask (d a : Nat) (k : UInt64)
  | mul (d a b : Nat)
  | mac (d a b : Nat)

def positionBasis : Array UInt64 := #[0x1, 0xb8c446ceee050a0a, 0xe59371a0b19f7702, 0x5c79d7311f0ac950, 0x58ac9a23d208ac45, 0x507db9592f84844d, 0xad24c1983a866600, 0x5e15840fbae936c3, 0xfcc2ab3699fc7c7d, 0x199a05ca03006052, 0xaf54807df1cabd91, 0x5eb72afd85025c89, 0xae2f2da36409dd9a, 0xfb20ee9b22f7def3, 0xe9584eecc4a45719, 0x1e04433d5888d53b, 0x4136253abfe763cc, 0xa00c96c8f614b0f7, 0x1dd8ddac15ac67a8, 0x405b386955231e9e, 0xfe07faf285508130, 0xbf4d53553e22d10, 0xec0bb6c37bfb4031]
def inverseFold : Array UInt64 := #[0x1, 0xa9913b44a9913b46, 0xa7e56c5ca7e56c58, 0x53c8d36353c8d36b, 0xebd8eec5ebd8eed5, 0xe5e4443fe5e4441f, 0x12bb80cb12bb808b, 0xfe1fc5eafe1fc56a, 0xa2dd1802a2dd1902, 0xada37896ada37a96, 0x51b83deb51b839eb, 0x1ca55a961ca55296, 0xb162f3e3b162e3e3, 0xffc07bf1ffc05bf1, 0xf608774df608374d, 0x9e1ef0f09e16f0f, 0xeba9f5f3eba8f5f3, 0xb6b6a7e3b6b4a7e3, 0xeda6a193eda2a193, 0x550d9dd0558d9dd, 0xf8de953ef8ce953e, 0xaffcc992afdcc992, 0xe7f6f5f9e7b6f5f9, 0x4916b5af4996b5af, 0xf7f2aa2af6f2aa2a, 0x4ecd3c244ccd3c24, 0x15cb2ef711cb2ef7, 0x110afc2b190afc2b, 0xf8d14a73e8d14a73, 0x4138605e6138605e, 0xae0e9286ee0e9286, 0x47b5d901c7b5d901]
def scales : Array UInt64 := #[0x1, 0x5d57376e5f9a7d08, 0x5de204c693f45760, 0xee05d455856c58a6, 0x42ce19e1636efc4a, 0x11b3831d0c9aed88, 0xaf271db45482960b, 0x55fcb900a94fe5a9, 0xae0c95525252101b, 0x1a3bda5f75a4ee57, 0xb5c026ccd0422d15, 0xab6632fbb7446fb7, 0xa5a36b0182356246, 0x4413a99cc68e2acc, 0xbb2a1a4d98c872d1, 0xa4bb84c71450f159, 0xa334a26eaf7ac449]
def inverses : Array UInt64 := #[0x1, 0x7580a2c50a25052, 0x5eac2bf32a6ea8e0, 0xa9d44ed1d10b7866, 0xf7aefc57c539606c, 0xad765a18545d7390, 0xf437d2cbb76142e1, 0xaf48f66b9bfcc71a, 0xb3180035ec2fd383, 0x1d05bb136560e9ec, 0x5019f423c99cc54d, 0x1795356c6a60f06d, 0xe682b3658967e9a6, 0xbc786ed5ab1de09b, 0x5ef7fc2259193da5, 0x6db7582569c9f9d, 0xef60539bf483b2d3]

def linear (d a off : Nat) (xs : Array UInt64) : List Cmd :=
  .lit d 0 :: (List.range xs.size).map fun i => Cmd.bit d a (i+off).toUInt64 (xs.getD i 0)

def foldTree (xs : Array UInt64) : List Nat → Nat → Nat → List Cmd
  | [], d, i => [.lit d (xs.getD i 0)]
  | w :: ws, d, i => foldTree xs ws d i ++ foldTree xs ws (d+1) (i + 2^ws.length) ++ [.mac d (d+1) w]

def makeWeights := (List.range 17).flatMap fun i =>
  [Cmd.scale (30+i) 55 (inverses.getD i 0), .mask 56 55 (scales.getD i 0), .mul 55 55 56]

def makeScale := Cmd.lit 57 1 :: (List.range 10).flatMap fun i =>
  [Cmd.mask 56 (30+i) 1, .mul 57 57 56]

/-- Register zero holds the position, 1–27 the wide words, 28–29 the folded pairs.
30–46 are basis weights. 47–49 recover the three sponge columns. 50–53
invert the XOR of the two halves on the 32-dimensional subfield. The three
trees use the same coefficient order as the compact verifier. -/
def program : List Cmd :=
  [.lit 54 0] ++ linear 55 0 0 positionBasis ++ makeWeights ++ makeScale ++
  foldTree (#[0x0, 0x0, 0x0, 0x0, 0x40038e20070020f0, 0x1840c580e382590, 0x4100180008e801a1, 0x44f0fbf5606f647a, 0x5e8f6ad5d330526e, 0x7fc73c7b61494b4c, 0x8c004295c6f66cea, 0xe4c33c7972e95e5c, 0xf7cc92e1c5618e18, 0x3be7f6680bb1c847, 0xdb7043cf08757bb2, 0x77badafbfd43d602] ++ #[0x0, 0x0, 0x0, 0x8030500001e0840c, 0x31953040d0600010, 0x3e08505001060000, 0x6000c00c0063266, 0x34fe5a6214181ed1, 0x4fcb128386812f6e, 0xb913d9d348a8e89a, 0x7063b2fd56e7e2e5, 0x525049f077812bc0, 0x3aba6fb87aad63aa, 0x61ed7fb0ce6ca6af, 0x52de6de69935b888, 0x50a13329b93c785f] ++ #[0x0, 0x0, 0x0, 0x38ca983082300106, 0x60030c30241400c2, 0x40c0061063a6584, 0x43e30b96ff110a58, 0xb42abc5de738ddd5, 0x2c154103bd90dd0, 0x1edca3008e4023a2, 0x5c202896127a3201, 0x31a6e97ccae2238d, 0x73f3b6a47154402f, 0x3671348a3fbd6487, 0x98a1c2d38194eda1, 0xf8ae145adffbe076] ++ #[0x0, 0x0, 0x0, 0x8b0340041c14101, 0xa50434031950, 0x39801c4809030010, 0xd642c7df22b4173c, 0x7a8e099fe258e5d8, 0x375463e874af271c, 0x309632a97ced9ce8, 0xde117f77f405d44b, 0x43976056b7e1952d, 0x4577f0cb2ccb722a, 0x81e9f633f01dcf03, 0x9af85d4549fb53c7, 0x366d5164bb8f0bb5] ++ #[0x0, 0x0, 0x0, 0x2002783081a00483, 0x3e0038090a8080, 0xa08402100074184, 0xbfd660dfe2e0051d, 0x2d6cbeb27c4bc219, 0x1cee752edb4b48f6, 0x96cce37672278288, 0x93350e8d9591bc9e, 0x4a71a7f66478dd99, 0x4089b1d2ef5d3a26, 0xab5eefa38e5546d9, 0x667e09de6b59e740, 0x438298aa08f16a54] ++ #[0x0, 0x0, 0x0, 0x10488c0040d14100, 0xc400828e0c100043, 0x80859c8008192199, 0xa303b734f55677e6, 0xa58159b967a3ad93, 0x36e67b423707dcb0, 0xb8b4102d555463a0, 0x4735c6634ea08aa2, 0x2adef1f0f476bc2f, 0x8409f6c9be239ecb, 0x8298d4e430062494, 0xc08877b3d1a7a9f3, 0x6ee364e771b6bcf] ++ #[0x0, 0x0, 0x0, 0x49840d3042220, 0x22263021081812, 0xc700080080e020e2, 0x37c05e405b01af0c, 0xa4036d7eaf457157, 0xf36ba8b04378f57a, 0x781cb76c1b390af6, 0x479dabb00fd1751d, 0xe9231008af083f0c, 0x12657d5a4568ead5, 0x3229e84a8e1704c2, 0x5da108d19209739f, 0xe658feaa402f4bd5] ++ #[0x0, 0x0, 0x0, 0x11932210b0700202, 0xc41c018a18108081, 0x8584804017321c, 0xb5033314f45c5cb, 0x5f252e8e367f3dc8, 0xcfcd9cecd3ade3d5, 0x5efe9079fbd06374, 0xd06cfd3ab48c6998, 0xf19d1873be49dca9, 0x4d9f3e32387e66d3, 0x56f221867a1b3140, 0xe0e096ffe4ff71ea, 0xd9c51e50969aab69]) [46,45,44,43,42,41,40] 59 0 ++
  [.mul 47 57 59, .mask 56 43 1, .mul 57 57 56] ++
  foldTree (#[0x9473996fe1bb4ceb, 0x40b5bb60943d81fe, 0x50b4ad11e821c365, 0xa1d7456dd43b2098, 0x91282d2c07d3c3ea, 0x853d1f0e8d821215, 0x8e72c3b2db12a66f, 0x3cb75a7d2f1410e1, 0xf51cb0626da6f085, 0x65dee655c35a4195, 0xa027d4e0e1cd84da, 0x628b689b07200e95, 0x55c1963ad365f063, 0x508c1b026dafdc95, 0xeff0aac9862e6863, 0x5bbcb96cfede2e86] ++ #[0xd2ea3cac414eb63b, 0x53e3c5f2892e6bdb, 0x29ff28d8da171496, 0x67a8fa7ccafb6fcc, 0x471ab241a976b335, 0x7345ae61eb7c80a2, 0xcbcfe6fa8917f50f, 0xedb9f9068bf73fef, 0xf55fd4ddbf081e7d, 0x908c33b016575e0b, 0xe5800698cb3ae5b5, 0x4bc8b925db11fc4e, 0x8099b9e1f6f6e869, 0x87ccc9784dd9d4bf, 0xf0388aed43035577, 0xf29ee305774f5d41] ++ #[0xf666c3286f380b1d, 0xf135e2a8960f74e2, 0x637658693c47003f, 0x795330566efd965c, 0x321a2cfbb72874a4, 0x3a624359f6a8b2b5, 0x76c4ebd02adac11a, 0xdf8594cb00c06448, 0xc9e47ebe6f50efb2, 0x4c225dea370a687d, 0x8cbcfd35e82d3301, 0x12e5367ba3ec4777, 0xf35acbbfb66c85ca, 0x6da5463417ce143f, 0x88f1abd844d153fd, 0xb22a75014d2fbb08] ++ #[0xd19df82730ea16b5, 0x46230e694915f13e, 0xfbdf32a8511a215a, 0x6256066085a1c509, 0x56b6b30b89e00255, 0xc801eff982630994, 0x93ca1652def39a7, 0x96cf2f872c22d061, 0x3fb7294d1438d9b, 0x11c0069f4d346280, 0x77cc8c29c4070d1, 0x9a956cbbb31fa973, 0x84b0356a433bf9a8, 0xcb967722d7e71945, 0xafbd5eafaa200412, 0x50bcac8b9823c48c]) [46,45,44,42,41,40] 59 0 ++
  [.mul 48 57 59, .mask 56 40 1, .mul 57 57 56] ++
  foldTree #[0xced2c9104a8bc9a6, 0xf1258f7940e1dde7, 0xad30a6f71b19059c, 0x64befef28cc970f2, 0x1064930f71891b9d, 0x84d5ccf933c0478a, 0x30935ab7d08ffc64, 0x613670957bc46611, 0x6a81ca651589b15e, 0xd598261ea65aa9ee, 0xeb5aa93f2317d635, 0xb87c5a554fd00ecb, 0xa256c27254a4eaa6, 0xbd1547306f80494d, 0xa9a6e6260d712103, 0x8c3ee88a1ccf32c8, 0xf79babacba12d714, 0x8b284e056253d057, 0x81a57c16dbcf555f, 0x940c7922ae3a2614, 0xa980d201aecc693b, 0xff97a42d7f8e6fd4, 0x43b831cd0347c826, 0x1841f924a2c509e4, 0xcb631a23adca9452, 0x90fee5a0a44647c4, 0x1f22f1a11a5569f, 0x16f53526e70465c2, 0xdbdb6ee4e7362dc1, 0x8c5bda0cd6192e76, 0x5e5635a21d9ae61, 0x75f644e97f30a13b] [46,45,44,42,41] 59 0 ++ [.mul 49 57 59] ++
  linear 50 28 0 inverseFold ++ linear 51 28 32 inverseFold ++
  linear 52 29 0 inverseFold ++ linear 53 29 32 inverseFold

def slots : List Nat := [54, 54, 54, 54, 54, 1, 2, 3, 4, 5, 50, 6, 51, 7, 52, 8, 53, 9, 10, 49, 11, 12, 13, 48, 48, 48, 14, 15, 16, 17, 18, 47, 47, 47, 19, 20, 21, 22, 23, 47, 47, 47, 24, 25, 26, 27]

@[inline] def prodK (x y : UInt64) := (Lvm6.V.kmulB ⟨x⟩ ⟨y⟩).val

def runCmd (m : Array UInt64) : Cmd → Array UInt64
  | .lit d k => m.setIfInBounds d k
  | .bit d a b k => m.setIfInBounds d (m.getD d 0 ^^^ ((m.getD a 0 >>> b) &&& 1) * k)
  | .scale d a k => m.setIfInBounds d (prodK (m.getD a 0) k)
  | .mask d a k => m.setIfInBounds d (m.getD a 0 ^^^ k)
  | .mul d a b => m.setIfInBounds d (prodK (m.getD a 0) (m.getD b 0))
  | .mac d a b => m.setIfInBounds d (m.getD d 0 ^^^ prodK (m.getD a 0) (m.getD b 0))

def fromWords (p : Nat) (ws : Array Word) : Array UInt64 :=
  Array.ofFn fun j : Fin 72 =>
    if j.val = 0 then p.toUInt64 else if j.val ≤ 29 then ⟨ws.getD (j.val - 1) 0⟩ else 0

def start (p : Nat) (bs : Bytes) := fromWords p (packFast bs).toArray

def recover (p : Nat) (bs : Bytes) : List Word :=
  let m := program.foldl runCmd (start p bs)
  slots.map fun j => (m.getD j 0).toBitVec

def expand (lb p : Nat) (bs : Bytes) : Bytes :=
  if lb = 368 then wordsBytes (recover p bs) else bs

@[inline] def fold32 (b : ByteArray) (i : Nat) : ByteArray :=
  ⟨#[b.get! i ^^^ b.get! (i+4), b.get! (i+1) ^^^ b.get! (i+5),
     b.get! (i+2) ^^^ b.get! (i+6), b.get! (i+3) ^^^ b.get! (i+7)]⟩

/-- The 233rd byte keeps this length distinct from the 232-byte child draw. -/
def project (b : ByteArray) : ByteArray :=
  if b.size = 368 then
    b.extract 40 80 ++ b.extract 88 96 ++ b.extract 104 112 ++ b.extract 120 128 ++
    b.extract 136 152 ++ b.extract 160 184 ++ b.extract 208 248 ++ b.extract 272 312 ++
    b.extract 336 368 ++ fold32 b 80 ++ fold32 b 96 ++ fold32 b 112 ++ fold32 b 128 ++ ⟨#[1]⟩
  else b

/-- Read whole words in place. The final incomplete word, if present,
uses the ordinary little-endian decoder on just the remaining bytes. -/
def packed (b : ByteArray) : List Word :=
  (List.range ((b.size + 7) / 8)).map fun i =>
    if 8*i + 8 ≤ b.size then toWord (Lvm.u64At b (8*i))
    else toWord (ofLE (qb (b.extract (8*i) (8*i+8))))

theorem packed_eq (b : ByteArray) : packed b = packBytes (qb b) := by
  have hb : (qb b).length = b.size := (Lvm.Replay.size_bl b).symm
  unfold packed packBytes
  rw [hb]
  refine List.map_congr_left fun i _ => ?_
  split
  · rename_i h
    rw [Lvm.QLink.u64At_eq]
    apply congrArg toWord
    apply congrArg ofLE
    refine List.ext_getElem ?_ fun j hj hj' => ?_
    · simp only [List.length_take, List.length_drop, List.length_map, List.length_range, hb]
      omega
    simp only [List.length_map, List.length_range] at hj
    rw [List.getElem_map, List.getElem_range, Lvm.Replay.get!_bl, List.getElem_take, List.getElem_drop]
    exact List.getD_eq_getElem _ _ (by change 8*i+j < (qb b).length; omega)
  · have e : qb (b.extract (8*i) (8*i+8)) = ((qb b).drop (8*i)).take 8 := by
      change Lvm.Replay.bl _ = _
      rw [Lvm.Replay.bl_extract, Nat.add_sub_cancel_left]
      rfl
    rw [e]

def valid (lb p : Nat) (b : ByteArray) : Bool :=
  if lb = 368 then
    let m := program.foldl runCmd (fromWords p (packed (project b)).toArray)
    decide (packed b = slots.map fun j => (m.getD j 0).toBitVec)
  else true

theorem expand_project {lb p : Nat} {b : ByteArray} (hs : b.size = lb)
    (hv : valid lb p b = true) : expand lb p (qb (project b)) = qb b := by
  by_cases h : lb = 368
  · simp only [valid, h, ite_true, decide_eq_true_eq, packed_eq] at hv
    have eq : packBytes (qb b) = recover p (qb (project b)) := by
      unfold recover start
      rw [packFast_eq]
      exact hv
    rw [expand, if_pos h, ← eq]
    have hl : (qb b).length = 368 := hs.trans h
    have hu := unpack_packBytes (qb b)
    rw [List.take_of_length_le (by rw [wordsBytes_length, packBytes_length, hl])] at hu
    exact hu
  · simp [expand, h, project, hs]

end Lvm6.Leaf
