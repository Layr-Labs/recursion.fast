-- Hybrid full/truncated Fiat-Shamir compiler theorem (`Lvm.FST`) over an existing `Lvm.FS.Scheme`
-- and `Lvm.FS.KCert`, parameterized by a statement predicate `isTrunc : S.Stmt → Bool`.
-- Statements with `isTrunc x = false` (`P17`, `P17S`) keep full 32-byte Merkle hashing identically;
-- statements with `isTrunc x = true` (Shape B) use 228-bit projected Merkle siblings (`trimDigest`).
-- Both share one forest and one potential under `BadT L := Lvm.FS.Bad L ∨ ProjectedBad L`, achieving
-- `εFST K = K.ε + K.εB + (badCount + (3 * logCap + 1) * 2^27) / 2^256 ≤ 2^-128`.
import LvmQLinkBridge
import Lvm6VMulB
import LvmCompile
import LvmFSGen
import TruncatedMerkleBad
import ProjectedReadCols

set_option autoImplicit false

section LeafProgramSection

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
  [Cmd.scale (31+i) 57 (inverses.getD i 0), .mask 58 57 (scales.getD i 0), .mul 57 57 58]

def makeScale := Cmd.lit 59 1 :: (List.range 10).flatMap fun i =>
  [Cmd.mask 58 (31+i) 1, .mul 59 59 58]

/-- Register 0 holds the position, 1..27 the 27 wide words, 28..30 the 5 folded narrow lanes
(slots 35, 34, 33, 31, 29; lane 29 sits in low 32 bits of reg 30).
31..47 are basis weights. 48..50 recover the three sponge columns (first, middle, last).
51..55 invert fold32 on the five 32-bit subfield lanes. 56 holds 0. 60..67 are foldTree scratch. -/
def program : List Cmd :=
  [.lit 56 0] ++ linear 57 0 0 positionBasis ++ makeWeights ++ makeScale ++
  foldTree (#[0x0, 0x0, 0x0, 0x0, 0x40038e20070020f0, 0x1840c580e382590, 0x4100180008e801a1, 0x44f0fbf5606f647a, 0x5e8f6ad5d330526e, 0x7fc73c7b61494b4c, 0x8c004295c6f66cea, 0xe4c33c7972e95e5c, 0xf7cc92e1c5618e18, 0x3be7f6680bb1c847, 0xdb7043cf08757bb2, 0x77badafbfd43d602] ++ #[0x0, 0x0, 0x0, 0x8030500001e0840c, 0x31953040d0600010, 0x3e08505001060000, 0x6000c00c0063266, 0x34fe5a6214181ed1, 0x4fcb128386812f6e, 0xb913d9d348a8e89a, 0x7063b2fd56e7e2e5, 0x525049f077812bc0, 0x3aba6fb87aad63aa, 0x61ed7fb0ce6ca6af, 0x52de6de69935b888, 0x50a13329b93c785f] ++ #[0x0, 0x0, 0x0, 0x38ca983082300106, 0x60030c30241400c2, 0x40c0061063a6584, 0x43e30b96ff110a58, 0xb42abc5de738ddd5, 0x2c154103bd90dd0, 0x1edca3008e4023a2, 0x5c202896127a3201, 0x31a6e97ccae2238d, 0x73f3b6a47154402f, 0x3671348a3fbd6487, 0x98a1c2d38194eda1, 0xf8ae145adffbe076] ++ #[0x0, 0x0, 0x0, 0x8b0340041c14101, 0xa50434031950, 0x39801c4809030010, 0xd642c7df22b4173c, 0x7a8e099fe258e5d8, 0x375463e874af271c, 0x309632a97ced9ce8, 0xde117f77f405d44b, 0x43976056b7e1952d, 0x4577f0cb2ccb722a, 0x81e9f633f01dcf03, 0x9af85d4549fb53c7, 0x366d5164bb8f0bb5] ++ #[0x0, 0x0, 0x0, 0x2002783081a00483, 0x3e0038090a8080, 0xa08402100074184, 0xbfd660dfe2e0051d, 0x2d6cbeb27c4bc219, 0x1cee752edb4b48f6, 0x96cce37672278288, 0x93350e8d9591bc9e, 0x4a71a7f66478dd99, 0x4089b1d2ef5d3a26, 0xab5eefa38e5546d9, 0x667e09de6b59e740, 0x438298aa08f16a54] ++ #[0x0, 0x0, 0x0, 0x10488c0040d14100, 0xc400828e0c100043, 0x80859c8008192199, 0xa303b734f55677e6, 0xa58159b967a3ad93, 0x36e67b423707dcb0, 0xb8b4102d555463a0, 0x4735c6634ea08aa2, 0x2adef1f0f476bc2f, 0x8409f6c9be239ecb, 0x8298d4e430062494, 0xc08877b3d1a7a9f3, 0x6ee364e771b6bcf] ++ #[0x0, 0x0, 0x0, 0x49840d3042220, 0x22263021081812, 0xc700080080e020e2, 0x37c05e405b01af0c, 0xa4036d7eaf457157, 0xf36ba8b04378f57a, 0x781cb76c1b390af6, 0x479dabb00fd1751d, 0xe9231008af083f0c, 0x12657d5a4568ead5, 0x3229e84a8e1704c2, 0x5da108d19209739f, 0xe658feaa402f4bd5] ++ #[0x0, 0x0, 0x0, 0x11932210b0700202, 0xc41c018a18108081, 0x8584804017321c, 0xb5033314f45c5cb, 0x5f252e8e367f3dc8, 0xcfcd9cecd3ade3d5, 0x5efe9079fbd06374, 0xd06cfd3ab48c6998, 0xf19d1873be49dca9, 0x4d9f3e32387e66d3, 0x56f221867a1b3140, 0xe0e096ffe4ff71ea, 0xd9c51e50969aab69]) [47,46,45,44,43,42,41] 60 0 ++
  [.mul 48 59 60, .mask 58 44 1, .mul 59 59 58] ++
  foldTree (#[0x9473996fe1bb4ceb, 0x40b5bb60943d81fe, 0x50b4ad11e821c365, 0xa1d7456dd43b2098, 0x91282d2c07d3c3ea, 0x853d1f0e8d821215, 0x8e72c3b2db12a66f, 0x3cb75a7d2f1410e1, 0xf51cb0626da6f085, 0x65dee655c35a4195, 0xa027d4e0e1cd84da, 0x628b689b07200e95, 0x55c1963ad365f063, 0x508c1b026dafdc95, 0xeff0aac9862e6863, 0x5bbcb96cfede2e86] ++ #[0xd2ea3cac414eb63b, 0x53e3c5f2892e6bdb, 0x29ff28d8da171496, 0x67a8fa7ccafb6fcc, 0x471ab241a976b335, 0x7345ae61eb7c80a2, 0xcbcfe6fa8917f50f, 0xedb9f9068bf73fef, 0xf55fd4ddbf081e7d, 0x908c33b016575e0b, 0xe5800698cb3ae5b5, 0x4bc8b925db11fc4e, 0x8099b9e1f6f6e869, 0x87ccc9784dd9d4bf, 0xf0388aed43035577, 0xf29ee305774f5d41] ++ #[0xf666c3286f380b1d, 0xf135e2a8960f74e2, 0x637658693c47003f, 0x795330566efd965c, 0x321a2cfbb72874a4, 0x3a624359f6a8b2b5, 0x76c4ebd02adac11a, 0xdf8594cb00c06448, 0xc9e47ebe6f50efb2, 0x4c225dea370a687d, 0x8cbcfd35e82d3301, 0x12e5367ba3ec4777, 0xf35acbbfb66c85ca, 0x6da5463417ce143f, 0x88f1abd844d153fd, 0xb22a75014d2fbb08] ++ #[0xd19df82730ea16b5, 0x46230e694915f13e, 0xfbdf32a8511a215a, 0x6256066085a1c509, 0x56b6b30b89e00255, 0xc801eff982630994, 0x93ca1652def39a7, 0x96cf2f872c22d061, 0x3fb7294d1438d9b, 0x11c0069f4d346280, 0x77cc8c29c4070d1, 0x9a956cbbb31fa973, 0x84b0356a433bf9a8, 0xcb967722d7e71945, 0xafbd5eafaa200412, 0x50bcac8b9823c48c]) [47,46,45,43,42,41] 60 0 ++
  [.mul 49 59 60, .mask 58 41 1, .mul 59 59 58] ++
  foldTree #[0xced2c9104a8bc9a6, 0xf1258f7940e1dde7, 0xad30a6f71b19059c, 0x64befef28cc970f2, 0x1064930f71891b9d, 0x84d5ccf933c0478a, 0x30935ab7d08ffc64, 0x613670957bc46611, 0x6a81ca651589b15e, 0xd598261ea65aa9ee, 0xeb5aa93f2317d635, 0xb87c5a554fd00ecb, 0xa256c27254a4eaa6, 0xbd1547306f80494d, 0xa9a6e6260d712103, 0x8c3ee88a1ccf32c8, 0xf79babacba12d714, 0x8b284e056253d057, 0x81a57c16dbcf555f, 0x940c7922ae3a2614, 0xa980d201aecc693b, 0xff97a42d7f8e6fd4, 0x43b831cd0347c826, 0x1841f924a2c509e4, 0xcb631a23adca9452, 0x90fee5a0a44647c4, 0x1f22f1a11a5569f, 0x16f53526e70465c2, 0xdbdb6ee4e7362dc1, 0x8c5bda0cd6192e76, 0x5e5635a21d9ae61, 0x75f644e97f30a13b] [47,46,45,43,42] 60 0 ++ [.mul 50 59 60] ++
  linear 51 28 0 inverseFold ++ linear 52 28 32 inverseFold ++
  linear 53 29 0 inverseFold ++ linear 54 29 32 inverseFold ++
  linear 55 30 0 inverseFold

def slots : List Nat :=
  [56, 56, 56, 56, 1, 2, 3, 4, 5, 6, 51, 52, 53, 7, 54, 8, 55, 9, 10, 50,
   11, 12, 13, 49, 49, 49, 14, 15, 16, 17, 18, 48, 48, 48, 19, 20, 21, 22, 23,
   48, 48, 48, 24, 25, 26, 27]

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
    if j.val = 0 then p.toUInt64 else if j.val ≤ 30 then ⟨ws.getD (j.val - 1) 0⟩ else 0

def start (p : Nat) (bs : Bytes) := fromWords p (packFast bs).toArray

def recover (p : Nat) (bs : Bytes) : List Word :=
  let m := program.foldl runCmd (start p bs)
  slots.map fun j => (m.getD j 0).toBitVec

def expand (lb p : Nat) (bs : Bytes) : Bytes :=
  if lb = 368 then wordsBytes (recover p bs) else bs

@[inline] def fold32 (b : ByteArray) (i : Nat) : ByteArray :=
  ⟨#[b.get! i ^^^ b.get! (i+4), b.get! (i+1) ^^^ b.get! (i+5),
     b.get! (i+2) ^^^ b.get! (i+6), b.get! (i+3) ^^^ b.get! (i+7)]⟩

/-- 27 wide words (216 B) + 5 folded narrow words (20 B) + tag byte 0x01 = 237 B (2 Keccak blocks).
The odd length 237 is disjoint from every 8-byte-aligned Fiat-Shamir draw and every other leaf/node length. -/
def project (b : ByteArray) : ByteArray :=
  if b.size = 368 then
    b.extract 32 80 ++ b.extract 104 112 ++ b.extract 120 128 ++
    b.extract 136 152 ++ b.extract 160 184 ++ b.extract 208 248 ++ b.extract 272 312 ++
    b.extract 336 368 ++ fold32 b 80 ++ fold32 b 88 ++ fold32 b 96 ++ fold32 b 112 ++ fold32 b 128 ++ ⟨#[1]⟩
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

end LeafProgramSection

namespace Lvm.FST

open LeanVM.Parameters Lvm.FS Lvm.FS.Scheme
open RecursionFast hiding Word
open LeanVM.Protocol.Compile hiding Proof Bytes
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent logicalAnswer referenced
  ProjectedBad card_declared_bad satisfying mem_satisfying)

abbrev BadT : Log → Prop := Multiproof.TruncatedMerkle.Bad
open scoped NNReal

/-! ## 1. Truncated Merkle queries, descent, and hybrid compiled verifier -/

/-- Projected node query: `trimDigest d ‖ sibling` on bit 0, `sibling ‖ trimDigest d` on bit 1. -/
def pathQuery (d sibling : Digest) (b : Nat) : ByteArray :=
  if b = 0 then toQ ((trimDigest d).toList ++ sibling.toList)
  else toQ (sibling.toList ++ (trimDigest d).toList)

@[simp] theorem pathQuery_size (d s : Digest) (b : Nat) : (pathQuery d s b).size = 64 := by
  by_cases h : b = 0 <;> simp [pathQuery, h]

/-- Search the log by projected (trimmed) answer label. -/
def findProjected (L : Log) (v : Digest) : Option (ByteArray × Digest) :=
  L.find? fun e => decide (logicalAnswer e = v)

/-- Child digest extracted from a 64-byte node query and projected via `trimDigest`. -/
def child (q : ByteArray) (b : Nat) : Digest :=
  trimDigest (if b = 0 then win q 0 else win q 32)

@[simp] theorem pathQuery_child (d s : Digest) (b : Nat) :
    child (pathQuery d s b) b = trimDigest d := by
  unfold child pathQuery
  by_cases h : b = 0
  · rw [ite_eq_left h, ite_eq_left h, win, qb_toQ, List.drop_zero,
      dg_toList_append, trimDigest_idempotent]
  · rw [ite_eq_right h, ite_eq_right h, win, qb_toQ,
      dg_drop_append _ _ (by simp), trimDigest_idempotent]

/-- Projected descent below the cap level. -/
def descendInner (L : Log) : Nat → Digest → Nat → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findProjected L v).bind fun e =>
    if e.1.size = 64 then descendInner L n (child e.1 (q / 2 ^ n % 2)) q else none

/-- Truncated Merkle descent from an untrimmed cap digest `v`. -/
def descendTrunc (L : Log) : Nat → Digest → Nat → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findA L v).bind fun e =>
    if e.1.size = 64 then descendInner L n (child e.1 (q / 2 ^ n % 2)) q else none

/-- Truncated first-preimage leaf bytes under a cap. -/
def leafBytesTrunc (L : Log) (ci : CapI) (p : Nat) : Option Bytes :=
  (ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]?).bind fun v =>
    (descendTrunc L (ci.ht - ci.lv) v (p % 2 ^ ci.ht)).bind fun d =>
      (if ci.ht - ci.lv = 0 then findA L d else findProjected L d).map fun e => qb e.1

/-- Truncated first-preimage committed word for scheme `S`. -/
def wordOfTrunc (S : Scheme) (L : Log) (ci : CapI) : Word :=
  fun p => S.padRow ci (Lvm6.Leaf.expand (S.lb ci) (p % 2 ^ ci.ht) ((leafBytesTrunc L ci p).getD []))

/-- Hybrid committed word: truncated when `trunc = true`, original full 32B when `trunc = false`. -/
def wordOfT (S : Scheme) (trunc : Bool) (L : Log) (ci : CapI) : Word :=
  if trunc then wordOfTrunc S L ci else S.wordOf L ci

theorem wellShaped_wordOfT (S : Scheme) (trunc : Bool) (L : Log) (ci : CapI) :
    WellShaped ci.wd (wordOfT S trunc L ci) := by
  cases trunc
  · exact S.wellShaped_wordOf L ci
  · intro _; exact S.length_padRow _ _

@[simp] theorem wordOfT_false (S : Scheme) (L : Log) (ci : CapI) :
    wordOfT S false L ci = S.wordOf L ci := rfl

@[simp] theorem wordOfT_true (S : Scheme) (L : Log) (ci : CapI) :
    wordOfT S true L ci = wordOfTrunc S L ci := rfl

@[simp] theorem atS_wordOfT (S : Scheme) (x : S.Stmt) (trunc : Bool) (L : Log) :
    wordOfT (S.atS x) trunc L = wordOfT S trunc L := rfl

/-- Truncated climb: hashes `pathQuery d (dg body) (q % 2)` at each level. -/
def climbTrunc : Nat → Digest → Nat → Bytes → OProg (Option (Digest × Bytes))
  | 0, d, _, body => .ret (some (d, body))
  | n + 1, d, q, body =>
    if body.length < 32 then .ret none else
    .query (pathQuery d (dg body) (q % 2)) fun d' => climbTrunc n d' (q / 2) (body.drop 32)

/-- Hybrid climb. -/
def climbT (trunc : Bool) : Nat → Digest → Nat → Bytes → OProg (Option (Digest × Bytes)) :=
  if trunc then climbTrunc else Scheme.climb

/-- Hybrid single opening. -/
def openOneT (S : Scheme) (trunc : Bool) (ci : CapI) (p : Nat) (body : Bytes) :
    OProg (Option (List K × Bytes)) :=
  if body.length < S.lb ci then .ret none else
  if trunc && !Lvm6.Leaf.valid (S.lb ci) (p % 2 ^ ci.ht) (toQ (body.take (S.lb ci))) then .ret none else
  .query (if trunc then Lvm6.Leaf.project (toQ (body.take (S.lb ci))) else toQ (body.take (S.lb ci))) fun d₀ =>
    (climbT trunc (ci.ht - ci.lv) d₀ (p % 2 ^ ci.ht) (body.drop (S.lb ci))).bind fun
      | some (top, rest) =>
        .ret (if ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top then
          some (S.padRow ci (body.take (S.lb ci)), rest) else none)
      | none => .ret none

/-- Hybrid batch opening. -/
def openAllT (S : Scheme) (trunc : Bool) (ci : CapI) : List Nat → Bytes → OProg (Option (List (List K) × Bytes))
  | [], body => .ret (some ([], body))
  | p :: ps, body => (openOneT S trunc ci p body).bind fun
      | some (r, rest) => (openAllT S trunc ci ps rest).bind fun
          | some (rs, rest') => .ret (some (r :: rs, rest'))
          | none => .ret none
      | none => .ret none

theorem openOneT_false (S : Scheme) (ci : CapI) (p : Nat) (body : Bytes) :
    openOneT S false ci p body = S.openOne ci p body := by simp [openOneT, Scheme.openOne, climbT]; rfl

theorem openAllT_false (S : Scheme) (ci : CapI) (ps : List Nat) (body : Bytes) :
    openAllT S false ci ps body = S.openAll ci ps body := by
  induction ps generalizing body with
  | nil => rfl
  | cons p ps ih =>
    simp only [openAllT, Scheme.openAll, openOneT_false]
    congr 1; funext o; rcases o with _ | ⟨r, rest⟩
    · rfl
    · dsimp only; rw [ih rest]
      rfl

@[simp] theorem atS_openOneT (S : Scheme) (x : S.Stmt) (trunc : Bool) :
    openOneT (S.atS x) trunc = openOneT S trunc := rfl

@[simp] theorem atS_openAllT (S : Scheme) (x : S.Stmt) (trunc : Bool) :
    openAllT (S.atS x) trunc = openAllT S trunc := by
  funext ci ps
  induction ps with
  | nil => rfl
  | cons p ps ih => funext body; simp only [openAllT, ih, atS_openOneT]

/-- Hybrid compiled run with read widths. -/
def runWT (S : Scheme) (trunc : Bool) :
    Nat → VerifierProgram Bool → Digest → Bytes → List CapI → Bytes → OProg Bool
  | _, .ret b, _, _, _, body => .ret (b && body.isEmpty)
  | _, .fail, _, _, _, _ => .ret false
  | _, .grind _ _, _, _, _, _ => .ret false
  | n, .read k, st, buf, caps, body =>
    if body.length < S.rw n then .ret false else
    runWT S trunc (n + 1) (k (S.decE (body.take (S.rw n)))) st (buf ++ body.take (S.rw n)) caps (body.drop (S.rw n))
  | n, .sample k, st, buf, caps, body =>
    if 32 + buf.length ≤ queryCap then
      .query (toQ (st.toList ++ buf)) fun a => runWT S trunc n (k (S.chal a)) a [] caps body
    else .ret false
  | n, .commit ht w k, st, buf, caps, body =>
    if body.length < S.capBytes ht w then .ret false else
    runWT S trunc n k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w))
  | n, .query i ps k, st, buf, caps, body =>
    match caps[i]? with
    | none => .ret false
    | some ci => (openAllT S trunc ci ps body).bind fun
      | some (rows, rest) => runWT S trunc n (k rows) st buf caps rest
      | none => .ret false

theorem runWT_false (S : Scheme) : ∀ n p st buf caps body,
    runWT S false n p st buf caps body = S.runW n p st buf caps body := by
  intro n p
  induction p generalizing n with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro st buf caps body; simp only [runWT, Scheme.runW]; split_ifs
    · rfl
    · exact ih _ _ _ _ _ _
  | sample k ih =>
    intro st buf caps body; simp only [runWT, Scheme.runW]; split_ifs
    · congr 1; funext a; exact ih _ _ _ _ _ _
    · rfl
  | commit ht w k ih =>
    intro st buf caps body; simp only [runWT, Scheme.runW]; split_ifs
    · rfl
    · exact ih _ _ _ _ _
  | query i ps k ih =>
    intro st buf caps body; simp only [runWT, Scheme.runW]
    cases caps[i]? with
    | none => rfl
    | some ci =>
      simp only [openAllT_false]; congr 1; funext o
      rcases o with _ | ⟨rows, rest⟩
      · rfl
      · exact ih rows _ _ _ _ _

/-- Hybrid trace replay on a log. -/
def trunT (S : Scheme) (trunc : Bool) (L : Log) :
    VerifierProgram Bool → Digest → Bytes → List CapI → Bytes → List Ev → Option (Bool × List Ev)
  | .ret b, _, _, _, body, h => some (b && body.isEmpty, h)
  | .fail, _, _, _, _, h => some (false, h)
  | .grind _ _, _, _, _, _, h => some (false, h)
  | .read k, st, buf, caps, body, h =>
    if body.length < S.rw (nReads h) then some (false, h) else
    trunT S trunc L (k (S.decE (body.take (S.rw (nReads h))))) st (buf ++ body.take (S.rw (nReads h))) caps
      (body.drop (S.rw (nReads h))) (h ++ [.read (S.decE (body.take (S.rw (nReads h))))])
  | .sample k, st, buf, caps, body, h =>
    if 32 + buf.length ≤ queryCap then
      (L.find? fun e => e.1 = toQ (st.toList ++ buf)).bind fun e =>
        trunT S trunc L (k (S.chal e.2)) e.2 [] caps body (h ++ [.sample (S.chal e.2)])
    else some (false, h)
  | .commit ht w k, st, buf, caps, body, h =>
    if body.length < S.capBytes ht w then some (false, h) else
    trunT S trunc L k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w)) (h ++ [.commit ht w (wordOfT S trunc L (S.capI ht w body))])
  | .query i ps k, st, buf, caps, body, h =>
    match caps[i]? with
    | none => some (false, h)
    | some ci => ((openAllT S trunc ci ps body).runLog L).bind fun
      | some (rows, rest) => trunT S trunc L (k rows) st buf caps rest (h ++ [.query rows])
      | none => some (false, h)

theorem trunT_false (S : Scheme) (L : Log) : ∀ p st buf caps body h,
    trunT S false L p st buf caps body h = S.trun L p st buf caps body h := by
  intro p
  induction p with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro st buf caps body h; simp only [trunT, Scheme.trun]; split_ifs
    · rfl
    · exact ih _ _ _ _ _ _
  | sample k ih =>
    intro st buf caps body h; simp only [trunT, Scheme.trun]; split_ifs
    · cases L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rfl
      | some e => exact ih _ _ _ _ _ _
    · rfl
  | commit ht w k ih =>
    intro st buf caps body h; simp only [trunT, Scheme.trun, wordOfT_false]; split_ifs
    · rfl
    · exact ih _ _ _ _ _
  | query i ps k ih =>
    intro st buf caps body h; simp only [trunT, Scheme.trun]
    cases caps[i]? with
    | none => rfl
    | some ci =>
      simp only [openAllT_false]
      cases (S.openAll ci ps body).runLog L with
      | none => rfl
      | some r => rcases r with _ | ⟨rows, rest⟩ <;> [rfl; exact ih rows _ _ _ _ _]

/-- Hybrid compiled verifier for `(S, isTrunc)`. -/
def VT (S : Scheme) (isTrunc : S.Stmt → Bool) (c : Digest) (π : Proof) : OProg Bool :=
  match S.hdr π with
  | none => .ret false
  | some (x, body) =>
    if S.preOk c x then
      .query (toQ S.q0) fun a₀ => .query (S.seedQ a₀ x) fun st =>
        runWT (S.atS x) (isTrunc x) 0 (S.P x) st [] [] body
    else .ret false

/-- Hybrid specification extractor for `(S, isTrunc)`. -/
def ExT (S : Scheme) (isTrunc : S.Stmt → Bool) {Wit' : Type}
    (ext : Digest → S.Stmt → List Ev → Wit') (c : Digest) (π : Proof) (L : Log) : Option Wit' :=
  match S.hdr π with
  | none => none
  | some (x, body) =>
    if S.preOk c x then
      (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
      (trunT (S.atS x) (isTrunc x) L (S.P x) e₁.2 [] [] body []).bind fun r =>
        if r.1 then some (ext c x r.2) else none
    else none

theorem runLog_runWT (S : Scheme) (trunc : Bool) (L : Log) :
    ∀ p st buf caps body h,
      (runWT S trunc (nReads h) p st buf caps body).runLog L =
        (trunT S trunc L p st buf caps body h).map Prod.fst := by
  intro p
  induction p with
  | ret b => intros; simp [runWT, trunT, OProg.runLog]
  | fail => intros; simp [runWT, trunT, OProg.runLog]
  | grind _ _ _ => intros; simp [runWT, trunT, OProg.runLog]
  | read k ih =>
    intro st buf caps body h; simp only [runWT, trunT]; split_ifs
    · simp [OProg.runLog]
    · rw [← nReads_read h]; exact ih _ _ _ _ _ _
  | sample k ih =>
    intro st buf caps body h; simp only [runWT, trunT]; split_ifs
    · simp only [OProg.runLog]
      cases L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rfl
      | some e => rw [← nReads_sample h (S.chal e.2)]; exact ih _ _ _ _ _ _
    · simp [OProg.runLog]
  | commit ht w k ih =>
    intro st buf caps body h; simp only [runWT, trunT]; split_ifs
    · simp [OProg.runLog]
    · rw [← nReads_commit h ht w (wordOfT S trunc L (S.capI ht w body))]; exact ih _ _ _ _ _
  | query i ps k ih =>
    intro st buf caps body h; simp only [runWT, trunT]
    cases caps[i]? with
    | none => simp [OProg.runLog]
    | some ci =>
      simp only
      rw [OProgFacts.runLog_bind]
      cases (openAllT S trunc ci ps body).runLog L with
      | none => rfl
      | some r =>
        rcases r with _ | ⟨rows, rest⟩
        · simp [OProg.runLog]
        · rw [← nReads_query h rows]; exact ih rows _ _ _ _ _

theorem runLog_VT (S : Scheme) (isTrunc : S.Stmt → Bool) (L : Log) (c : Digest) (π : Proof) :
    (VT S isTrunc c π).runLog L = match S.hdr π with
      | none => some false
      | some (x, body) =>
        if S.preOk c x then
          (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
          (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
          (trunT (S.atS x) (isTrunc x) L (S.P x) e₁.2 [] [] body []).map Prod.fst
        else some false := by
  unfold VT
  rcases S.hdr π with _ | ⟨x, body⟩
  · rfl
  · simp only
    split_ifs
    · simp only [OProg.runLog]
      cases L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rfl
      | some e₀ =>
        simp only [Option.bind_some]
        cases L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rfl
        | some e₁ => exact runLog_runWT (S.atS x) (isTrunc x) L _ _ _ _ _ []
    · rfl

theorem VT_eq_V_of_false (S : Scheme) (isTrunc : S.Stmt → Bool) {c : Digest} {π : Proof}
    (h : ∀ x body, S.hdr π = some (x, body) → isTrunc x = false) :
    VT S isTrunc c π = S.V c π := by
  unfold VT Scheme.V
  cases hh : S.hdr π with
  | none => rfl
  | some xb =>
    obtain ⟨x, body⟩ := xb
    dsimp only
    rw [h x body hh]
    split_ifs
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact runWT_false (S.atS x) 0 (S.P x) st [] [] body
    · rfl

theorem ExT_eq_Ex_of_false (S : Scheme) (isTrunc : S.Stmt → Bool) {Wit' : Type}
    (ext : Digest → S.Stmt → List Ev → Wit') {c : Digest} {π : Proof} {L : Log}
    (h : ∀ x body, S.hdr π = some (x, body) → isTrunc x = false) :
    ExT S isTrunc ext c π L = S.Ex ext c π L := by
  unfold ExT Scheme.Ex
  cases hh : S.hdr π with
  | none => rfl
  | some xb =>
    obtain ⟨x, body⟩ := xb
    dsimp only
    rw [h x body hh]
    split_ifs
    · simp only [trunT_false]
    · rfl

theorem ExT_map (S : Scheme) (isTrunc : S.Stmt → Bool) {A B : Type}
    (f : A → B) (ext : Digest → S.Stmt → List Ev → A) (c : Digest) (π : Proof) (L : Log) :
    ExT S isTrunc (fun c x h => f (ext c x h)) c π L = (ExT S isTrunc ext c π L).map f := by
  unfold ExT
  cases S.hdr π with
  | none => rfl
  | some xb =>
    obtain ⟨x, body⟩ := xb
    dsimp only
    split_ifs
    · cases L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rfl
      | some e₀ =>
        simp only [Option.bind_some]
        cases L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rfl
        | some e₁ =>
          simp only [Option.bind_some]
          cases trunT (S.atS x) (isTrunc x) L (S.P x) e₁.2 [] [] body [] with
          | none => rfl
          | some r => rcases r with ⟨b, h⟩; cases b <;> rfl
    · rfl

/-! ## 2. Bridge from `ProjectedReadCols.followPath` to `descendTrunc` / `wordOfTrunc` -/

section ProjectedBridge

open Multiproof.TruncatedMerkle

private theorem path_tail (L : Log) (A : Option (ByteArray × Digest)) (n p : Nat)
    (h : ∀ v, followPath L true n p v = descendInner L n v p) :
    (A.bind (fun e => if e.1.size = 64 then
      some (trimDigest (if p / 2 ^ n % 2 = 0 then Lvm.X.xWin e.1 0 else Lvm.X.xWin e.1 32)) else none)).bind
        (followPath L true n p) =
    A.bind (fun e => if e.1.size = 64 then descendInner L n (child e.1 (p / 2 ^ n % 2)) p else none) := by
  rw [Option.bind_assoc]
  apply congrArg (fun f => A.bind f)
  funext e
  by_cases he : e.1.size = 64
  · simp only [he, ite_true, Option.bind_some, h, child]; rfl
  · simp only [he, ite_false, Option.bind_none]

theorem followPath_inner (L : Log) : ∀ (n : Nat) (v : Digest) (p : Nat),
    followPath L true n p v = descendInner L n v p
  | 0, _, _ => rfl
  | n + 1, v, p => by
    rw [followPath, readStep, descendInner]
    change ((findProjected L v).bind _).bind _ = _
    exact path_tail L _ n p (fun d => followPath_inner L n d p)

theorem followPath_root (L : Log) (n : Nat) (v : Digest) (p : Nat) :
    followPath L false n p v = descendTrunc L n v p := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [followPath, readStep, descendTrunc]
    change ((findA L v).bind _).bind _ = _
    exact path_tail L _ n p (fun d => followPath_inner L n d p)

theorem projectedRead_eq_leafBytesTrunc (L : Log) (ci : CapI) (p : Nat) :
    projectedRead (ci.ht - ci.lv) L ci.cap (p % 2 ^ ci.ht) = leafBytesTrunc L ci p := by
  unfold projectedRead leafBytesTrunc
  congr 1; funext v
  rw [followPath_root]
  cases descendTrunc L (ci.ht - ci.lv) v (p % 2 ^ ci.ht) with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    cases hD : ci.ht - ci.lv with
    | zero => rfl
    | succ n => rfl

end ProjectedBridge

/-! ## 3. BadT-log helpers, truncated forest immutability, and opening soundness -/

theorem not_fullBad_of_not_badT {L : Log} (hb : ¬ BadT L) : ¬ Lvm.FS.Bad L := fun h => hb (Or.inl h)

theorem nodup_logical_of_not_badT {L : Log} (hb : ¬ BadT L) : (L.map logicalAnswer).Nodup := by
  by_contra h; exact hb (Or.inr (Or.inl h))

theorem findProjected_mem {L : Log} {v : Digest} {e : ByteArray × Digest}
    (h : findProjected L v = some e) : e ∈ L ∧ logicalAnswer e = v :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem findProjected_of_mem {L : Log} (hn : (L.map logicalAnswer).Nodup)
    {e : ByteArray × Digest} (he : e ∈ L) : findProjected L (trimDigest e.2) = some e := by
  have label : logicalAnswer e = trimDigest e.2 := rfl
  cases hf : findProjected L (trimDigest e.2) with
  | none =>
    have h := List.find?_eq_none.mp hf e he
    simp [label] at h
  | some e' =>
    have h := findProjected_mem hf
    rw [List.inj_on_of_nodup_map hn h.1 he (h.2.trans label.symm)]

theorem findProjected_append {L L₂ : Log} {v : Digest}
    (h : ∀ e ∈ L₂, logicalAnswer e ≠ v) : findProjected (L ++ L₂) v = findProjected L v := by
  unfold findProjected
  rw [List.find?_append]
  cases hf : L.find? (fun e => decide (logicalAnswer e = v)) with
  | some e => rfl
  | none =>
    simp only [Option.none_or]
    exact List.find?_eq_none.mpr fun e he => by simp [h e he]

theorem child_referenced {q : ByteArray} (h : q.size = 64) (b : Nat) :
    child q b ∈ referenced q := by
  simp only [referenced, ite_eq_left h, Finset.mem_insert, Finset.mem_singleton]
  by_cases hb : b = 0 <;> simp [child, hb]

theorem descendInner_append {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswer e' ∉ referenced e.1) :
    ∀ (n : Nat) (v : Digest) (q : Nat), (∀ e' ∈ L₂, logicalAnswer e' ≠ v) →
      descendInner (L ++ L₂) n v q = descendInner L n v q := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro v q hv
    rw [descendInner, descendInner, findProjected_append hv]
    cases hf : findProjected L v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases h64 : e.1.size = 64
      · simp only [ite_eq_left h64]
        apply ih
        intro e' he' heq
        apply hL e' he' e (findProjected_mem hf).1
        rw [heq]; exact child_referenced h64 _
      · simp [h64]

theorem noChild_append {L L₂ : Log} (hb : ¬ BadT (L ++ L₂)) :
    ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswer e' ∉ referenced e.1 := by
  intro e' he' e he hit
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  have hiL := (List.getElem?_eq_some_iff.mp hi).1
  have hjL := (List.getElem?_eq_some_iff.mp hj).1
  have hpos : L.length + j < (L ++ L₂).length := by simp only [List.length_append]; omega
  have hbefore : i ≤ L.length + j := by omega
  have first : (L ++ L₂)[i]? = some e := by rw [List.getElem?_append_left hiL]; exact hi
  have second : (L ++ L₂)[L.length + j]? = some e' := by
    rw [List.getElem?_append_right (show L.length ≤ L.length + j by omega), Nat.add_sub_cancel_left]; exact hj
  have first' := (List.getElem?_eq_some_iff.mp first).2
  have second' := (List.getElem?_eq_some_iff.mp second).2
  refine hb (Or.inr (Or.inr ⟨i, L.length + j, hbefore, hpos, ?_⟩))
  rwa [first', second']

theorem descendInner_cases {L : Log} : ∀ (n : Nat) (v : Digest) (q : Nat) (d : Digest),
    descendInner L n v q = some d → d = v ∨ ∃ e ∈ L, d ∈ referenced e.1 := by
  intro n
  induction n with
  | zero => intro v q d run; exact Or.inl (Option.some.inj run).symm
  | succ n ih =>
    intro v q d run
    rw [descendInner] at run
    cases hf : findProjected L v with
    | none => simp [hf] at run
    | some e =>
      by_cases h64 : e.1.size = 64
      · simp only [hf, Option.bind_some, ite_eq_left h64] at run
        rcases ih _ q d run with rfl | prev
        · exact Or.inr ⟨e, (findProjected_mem hf).1, child_referenced h64 _⟩
        · exact Or.inr prev
      · simp [hf, h64] at run

theorem projected_leaf_append {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswer e' ∉ referenced e.1)
    {e : ByteArray × Digest} (he : e ∈ L) (h64 : e.1.size = 64) (b n q : Nat) :
    (descendInner (L ++ L₂) n (child e.1 b) q).bind (findProjected (L ++ L₂)) =
      (descendInner L n (child e.1 b) q).bind (findProjected L) := by
  rw [descendInner_append hL _ _ _ (fun e' he' eq =>
    hL e' he' e he (eq.symm ▸ child_referenced h64 b))]
  cases hw : descendInner L n (child e.1 b) q with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    apply findProjected_append
    intro e' he' eq
    rcases descendInner_cases _ _ _ _ hw with rfl | ⟨prior, hprior, hit⟩
    · exact hL e' he' e he (eq.symm ▸ child_referenced h64 b)
    · exact hL e' he' prior hprior (eq.symm ▸ hit)

theorem wordOfTrunc_append' (S : Scheme) {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswer e' ∉ referenced e.1) (ci : CapI)
    (hci : ∀ v ∈ ci.cap, ∀ e' ∈ L₂, e'.2 ≠ v) : wordOfTrunc S (L ++ L₂) ci = wordOfTrunc S L ci := by
  funext p
  unfold wordOfTrunc leafBytesTrunc
  apply congrArg (S.padRow ci)
  apply congrArg (Lvm6.Leaf.expand (S.lb ci) (p % 2 ^ ci.ht))
  cases hv : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    have noCap : ∀ e' ∈ L₂, e'.2 ≠ v := hci v (List.mem_of_getElem? hv)
    cases depth : ci.ht - ci.lv with
    | zero => simp [descendTrunc, findA_append noCap]
    | succ n =>
      simp only [descendTrunc, Nat.succ_ne_zero, ite_false, findA_append noCap]
      cases hf : findA L v with
      | none => rfl
      | some e =>
        by_cases h64 : e.1.size = 64
        · simp only [Option.bind_some, ite_eq_left h64, ← Option.map_bind]
          let b := p % 2 ^ ci.ht / 2 ^ n % 2
          let q := p % 2 ^ ci.ht
          have eq := projected_leaf_append hL (findA_mem hf).1 h64 b n q
          have mapped := congrArg (fun a : Option (ByteArray × Digest) => (a.map fun e => qb e.1).getD []) eq
          simpa only [Option.map_bind, Function.comp_def, b, q] using mapped
        · simp [h64]

theorem wordOfT_append' (S : Scheme) (trunc : Bool) {L L₂ : Log} (hb : ¬ BadT (L ++ L₂)) (ci : CapI)
    (hci : ∀ v ∈ ci.cap, ∀ e' ∈ L₂, e'.2 ≠ v) :
    wordOfT S trunc (L ++ L₂) ci = wordOfT S trunc L ci := by
  cases trunc
  · exact S.wordOf_append' (noWin_append (not_fullBad_of_not_badT hb)) ci hci
  · exact wordOfTrunc_append' S (noChild_append hb) ci hci

theorem wordOfT_append (S : Scheme) (trunc : Bool) {L L₂ : Log} (hb : ¬ BadT (L ++ L₂)) (ci : CapI)
    (hci : ∀ v ∈ ci.cap, ∃ e ∈ L, InWins v e.1) :
    wordOfT S trunc (L ++ L₂) ci = wordOfT S trunc L ci :=
  wordOfT_append' S trunc hb ci fun v hv e' he' heq => by
    obtain ⟨e, he, hw⟩ := hci v hv
    exact noWin_append (not_fullBad_of_not_badT hb) e' he' e he (heq ▸ hw)

/-- One inner descent step using projected labels. -/
def stepInner (L : Log) (v : Digest) (b : Nat) : Option Digest :=
  (findProjected L v).bind fun e => if e.1.size = 64 then some (child e.1 b) else none

theorem descendInner_bottom (L : Log) : ∀ (n : Nat) (v : Digest) (q : Nat),
    descendInner L (n + 1) v q = (descendInner L n v (q / 2)).bind fun d => stepInner L d (q % 2) := by
  intro n
  induction n with
  | zero => intros; simp [descendInner, stepInner]
  | succ n ih =>
    intro v q
    have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    conv_lhs => rw [descendInner]
    conv_rhs => rw [descendInner]
    rw [hdiv]
    cases findProjected L v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases w : e.1.size = 64 <;> simp [w, ih]

theorem descendTrunc_bottom (L : Log) (n : Nat) (v : Digest) (q : Nat) :
    descendTrunc L (n + 2) v q = (descendTrunc L (n + 1) v (q / 2)).bind fun d => stepInner L d (q % 2) := by
  have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  rw [descendTrunc, descendTrunc, hdiv]
  cases findA L v with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    by_cases w : e.1.size = 64 <;> simp [w, descendInner_bottom]

theorem stepInner_path {L : Log} (hn : (L.map logicalAnswer).Nodup)
    {e : ByteArray × Digest} (he : e ∈ L) (d s : Digest) (b : Nat)
    (hq : e.1 = pathQuery d s b) : stepInner L (trimDigest e.2) b = some (trimDigest d) := by
  simp [stepInner, findProjected_of_mem hn he, hq]

theorem descendTrunc_path_one {L : Log} (hn : (L.map Prod.snd).Nodup)
    {e : ByteArray × Digest} (he : e ∈ L) (d s : Digest) (q : Nat)
    (hq : e.1 = pathQuery d s (q % 2)) : descendTrunc L 1 e.2 q = some (trimDigest d) := by
  simp [descendTrunc, findA_of_mem hn he, hq, descendInner]

def pathDown (tag : Bool) (L : Log) (n : Nat) (top : Digest) (q : Nat) : Option Digest :=
  if tag then descendTrunc L n top q else descendInner L n (trimDigest top) q

theorem climbTrunc_inverse {L : Log} (hn : (L.map Prod.snd).Nodup)
    (hp : (L.map logicalAnswer).Nodup) (tag : Bool) :
    ∀ (n : Nat) (d : Digest) (q : Nat) (body : Bytes) (top : Digest) (rest : Bytes),
      (climbTrunc (n + 1) d q body).runLog L = some (some (top, rest)) →
      pathDown tag L (n + 1) top q = some (trimDigest d) := by
  intro n
  induction n with
  | zero =>
    intro d q body top rest run
    rw [climbTrunc] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQuery d (dg body) (q % 2)
      change ((L.find? fun e => decide (e.1 = query)).bind fun e =>
        some (some (e.2, body.drop 32))) = some (some (top, rest)) at run
      cases h : L.find? (fun e => decide (e.1 = query)) with
      | none => simp [h] at run
      | some e =>
        simp only [h, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at run
        cases run.1
        have he := List.mem_of_find?_eq_some h
        have hq : e.1 = query := by simpa using List.find?_some h
        cases tag
        · simpa [pathDown, descendInner_bottom, descendInner, stepInner] using
            stepInner_path hp he d (dg body) (q % 2) hq
        · exact descendTrunc_path_one hn he d (dg body) q hq
  | succ n ih =>
    intro d q body top rest run
    rw [climbTrunc] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQuery d (dg body) (q % 2)
      change ((L.find? fun e => decide (e.1 = query)).bind fun e =>
        (climbTrunc (n + 1) e.2 (q / 2) (body.drop 32)).runLog L) =
        some (some (top, rest)) at run
      cases h : L.find? (fun e => decide (e.1 = query)) with
      | none => simp [h] at run
      | some e =>
        simp only [h, Option.bind_some] at run
        have read := ih e.2 (q / 2) (body.drop 32) top rest run
        have he := List.mem_of_find?_eq_some h
        have hq : e.1 = query := by simpa using List.find?_some h
        have step := stepInner_path hp he d (dg body) (q % 2) hq
        cases tag
        · simp only [pathDown, Bool.false_eq_true, ite_false] at read ⊢
          rw [descendInner_bottom, read, Option.bind_some, step]
        · simp only [pathDown, ite_true] at read ⊢
          rw [descendTrunc_bottom, read, Option.bind_some, step]

theorem openOneTrunc_row (S : Scheme) {L : Log} (hc : (L.map Prod.snd).Nodup)
    (hp : (L.map logicalAnswer).Nodup) (ci : CapI) (p : Nat) (body rest : Bytes) (row : List K)
    (h : (openOneT S true ci p body).runLog L = some (some (row, rest))) :
    row = wordOfTrunc S L ci (p % 2 ^ ci.ht) := by
  rw [openOneT] at h
  by_cases hl : body.length < S.lb ci
  · rw [ite_eq_left hl] at h; exact absurd h (by simp [OProg.runLog])
  · rw [ite_eq_right hl] at h
    cases hv : Lvm6.Leaf.valid (S.lb ci) (p % 2 ^ ci.ht) (toQ (body.take (S.lb ci))) with
    | false => simp [hv, OProg.runLog] at h
    | true =>
    simp only [hv, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, OProg.runLog] at h
    have hx := Lvm6.Leaf.expand_project (b := toQ (body.take (S.lb ci))) (lb := S.lb ci)
      (by simp [Nat.min_eq_left (Nat.le_of_not_gt hl)]) hv
    rw [qb_toQ] at hx
    cases hf : L.find? (fun e => decide (e.1 = Lvm6.Leaf.project (toQ (body.take (S.lb ci))))) with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some e =>
      rw [hf, Option.bind_some, OProgFacts.runLog_bind] at h
      have he : e ∈ L := List.mem_of_find?_eq_some hf
      have heq : e.1 = Lvm6.Leaf.project (toQ (body.take (S.lb ci))) := by simpa using List.find?_some hf
      have hct : climbT true = climbTrunc := rfl
      rw [hct] at h
      cases hcl : (climbTrunc (ci.ht - ci.lv) e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci))).runLog L with
      | none => rw [hcl] at h; exact absurd h (by simp)
      | some r =>
        rw [hcl, Option.bind_some] at h
        rcases r with _ | ⟨top, rest'⟩
        · exact absurd h (by simp [OProg.runLog])
        · simp only [OProg.runLog] at h
          by_cases hcap : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top
          · rw [ite_eq_left hcap, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            unfold wordOfTrunc leafBytesTrunc
            rw [Nat.mod_mod, hcap, Option.bind_some]
            cases dep : ci.ht - ci.lv with
            | zero =>
              rw [dep, climbTrunc, OProg.runLog, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at hcl
              rw [descendTrunc, Option.bind_some, ite_eq_left rfl, ← hcl.1,
                findA_of_mem hc he, Option.map_some, Option.getD_some, heq, hx]
            | succ n =>
              rw [dep] at hcl
              have down := climbTrunc_inverse hc hp true _ _ _ _ _ _ hcl
              simp only [pathDown, ite_true] at down
              rw [down, Option.bind_some, ite_eq_right (Nat.succ_ne_zero n),
                findProjected_of_mem hp he, Option.map_some, Option.getD_some, heq, hx]
          · rw [ite_eq_right hcap] at h; exact absurd h (by simp)

theorem openAllT_rows (S : Scheme) (trunc : Bool) {L : Log} (hc : (L.map Prod.snd).Nodup)
    (hp : (L.map logicalAnswer).Nodup) (ci : CapI) :
    ∀ (ps : List Nat) (body rest : Bytes) (rows : List (List K)),
      (openAllT S trunc ci ps body).runLog L = some (some (rows, rest)) →
      rows = ps.map fun p => wordOfT S trunc L ci (p % 2 ^ ci.ht) := by
  cases trunc
  · intro ps body rest rows h
    rw [openAllT_false] at h
    exact S.openAll_rows hc ci ps body rest rows h
  · intro ps
    induction ps with
    | nil =>
      intro body rest rows h
      simp only [openAllT, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
      simp [← h.1]
    | cons p ps ih =>
      intro body rest rows h
      simp only [openAllT] at h
      rw [OProgFacts.runLog_bind] at h
      cases h1 : (openOneT S true ci p body).runLog L with
      | none => simp [h1] at h
      | some r =>
        rw [h1, Option.bind_some] at h
        rcases r with _ | ⟨row, rest₁⟩
        · simp [OProg.runLog] at h
        · simp only at h
          rw [OProgFacts.runLog_bind] at h
          cases h2 : (openAllT S true ci ps rest₁).runLog L with
          | none => simp [h2] at h
          | some r' =>
            rw [h2, Option.bind_some] at h
            rcases r' with _ | ⟨rs, rest₂⟩
            · simp [OProg.runLog] at h
            · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              rw [List.map_cons, openOneTrunc_row S hc hp ci p body rest₁ row h1, ih rest₁ rest₂ rs h2]
              rfl

/-! ## 4. Unified forest, potential, and `kstate_of_kcertT` -/

section Forest

variable {S : Scheme} (isTrunc : S.Stmt → Bool) {R : Digest → Wit → Prop}

inductive IsNodeT (isTrunc : S.Stmt → Bool) (L : Log) : Nat → S.NI → Prop
  | seed {r j : Nat} {a₀ st : Digest} (x : S.Stmt) :
      r < j → L[r]? = some (toQ S.q0, a₀) → L[j]? = some (S.seedQ a₀ x, st) →
      32 + (S.enc x).length ≤ queryCap →
      IsNodeT isTrunc L j (S.seedNI x)
  | child {i j : Nat} {I : S.NI} {qi : ByteArray} {ai a : Digest} {msg : Bytes}
      {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI} :
      IsNodeT isTrunc L i I → i < j → L[i]? = some (qi, ai) →
      L[j]? = some (toQ (ai.toList ++ msg), a) → 32 + msg.length ≤ queryCap →
      (S.atS I.x).Steps (wordOfT S (isTrunc I.x) L) (I.st, msg) (⟨.sample k, hs, hb, caps⟩, []) →
      IsNodeT isTrunc L j (S.childNI I.x k hs hb caps a)

def ChildQT (L : Log) (q : ByteArray) (i : Nat) (I : S.NI) (msg : Bytes)
    (k : E → VerifierProgram Bool) (hs hb : List Ev) (caps : List CapI) : Prop :=
  IsNodeT isTrunc L i I ∧
    (∃ (qi : ByteArray) (ai : Digest), L[i]? = some (qi, ai) ∧ q = toQ (ai.toList ++ msg)) ∧
    32 + msg.length ≤ queryCap ∧
    (S.atS I.x).Steps (wordOfT S (isTrunc I.x) L) (I.st, msg) (⟨.sample k, hs, hb, caps⟩, [])

theorem isNodeT_size {L : Log} {j : Nat} {I : S.NI} (h : IsNodeT isTrunc L j I) :
    ∃ e, L[j]? = some e ∧ 32 ≤ e.1.size := by
  cases h with
  | seed x hr h0 hq hcap => exact ⟨_, hq, by rw [S.seedQ_size]; omega⟩
  | child hI hij hi hq hcap hs => exact ⟨_, hq, by simp⟩

theorem isNodeT_unique {L : Log} (hb : ¬ BadT L) {j : Nat} {I I' : S.NI} :
    IsNodeT isTrunc L j I → IsNodeT isTrunc L j I' → I = I' := by
  have hbF := not_fullBad_of_not_badT hb
  intro h
  induction h generalizing I' with
  | seed x hr h0 hq hcap =>
    intro h'
    cases h' with
    | seed x' hr' h0' hq' hcap' =>
      have hrr := idx_eq_of_fst (nodup_fst_of_not_bad hbF) h0 h0' rfl
      subst hrr
      rw [h0] at h0'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h0'
      subst h0'
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      rw [S.enc_inj (toQ_append_inj hq'.1).2]
    | child hI' hij' hi' hq' hcap' hs' =>
      exfalso
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have hri := idx_eq_of_snd (nodup_snd_of_not_bad hbF) h0 hi' (toQ_append_inj hq'.1).1
      subst hri
      obtain ⟨e, he, hsz⟩ := isNodeT_size isTrunc hI'
      rw [h0] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz; have := S.q0_short; omega
  | child hI hij hi hq hcap hs ih =>
    intro h'
    cases h' with
    | seed x' hr' h0' hq' hcap' =>
      exfalso
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have hri := idx_eq_of_snd (nodup_snd_of_not_bad hbF) hi h0' (toQ_append_inj hq'.1).1
      subst hri
      obtain ⟨e, he, hsz⟩ := isNodeT_size isTrunc hI
      rw [h0'] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz; have := S.q0_short; omega
    | child hI' hij' hi' hq' hcap' hs' =>
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨ha, hm⟩ := toQ_append_inj hq'.1
      have hii := idx_eq_of_snd (nodup_snd_of_not_bad hbF) hi hi' ha
      subst hii
      have hII := ih hI'
      subst hII hm
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := (S.atS _).steps_sample_unique hs hs'
      rw [hq'.2]

theorem isNodeT_append_aux {L L₂ : Log} {j : Nat} {I : S.NI}
    (hW : ∀ (b : Bool) (a : Digest) (m : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ m) → 32 + m.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v m) → wordOfT S b L ci = wordOfT S b (L ++ L₂) ci) :
    IsNodeT isTrunc (L ++ L₂) j I → j < L.length → IsNodeT isTrunc L j I := by
  intro h
  induction h with
  | seed x hr h0 hq hcap =>
    intro hj
    rw [List.getElem?_append_left (by omega)] at h0
    rw [List.getElem?_append_left hj] at hq
    exact IsNodeT.seed x hr h0 hq hcap
  | child hI hij hi hq hcap hs ih =>
    intro hj
    have hi' := hi
    rw [List.getElem?_append_left (by omega)] at hi'
    rw [List.getElem?_append_left hj] at hq
    refine IsNodeT.child (ih (by omega)) hij hi' hq hcap ?_
    exact (S.atS _).steps_congrW' (fun ci hci =>
      (hW _ _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci).symm) hs

theorem isNodeT_append_aux' {L L₂ : Log} {j : Nat} {I : S.NI}
    (hW : ∀ (b : Bool) (a : Digest) (m : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ m) → 32 + m.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v m) → wordOfT S b L ci = wordOfT S b (L ++ L₂) ci) :
    IsNodeT isTrunc L j I → IsNodeT isTrunc (L ++ L₂) j I := by
  intro h
  induction h with
  | @seed r j a₀ st x hr h0 hq hcap =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    exact IsNodeT.seed x hr (by rw [List.getElem?_append_left (by omega)]; exact h0)
      (by rw [List.getElem?_append_left hj]; exact hq) hcap
  | @child i j I qi ai a msg k hs' hb' caps hI hij hi hq hcap hs ih =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    exact IsNodeT.child ih hij (by rw [List.getElem?_append_left (by omega)]; exact hi)
      (by rw [List.getElem?_append_left hj]; exact hq) hcap
      ((S.atS _).steps_congrW' (fun ci hci => hW _ _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci) hs)

theorem isNodeT_append {L L₂ : Log} (hb : ¬ BadT (L ++ L₂)) {j : Nat} (hj : j < L.length) (I : S.NI) :
    IsNodeT isTrunc (L ++ L₂) j I ↔ IsNodeT isTrunc L j I := by
  have hW : ∀ (b : Bool) (a : Digest) (m : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ m) → 32 + m.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v m) → wordOfT S b L ci = wordOfT S b (L ++ L₂) ci := by
    intro b a m e he heq hcap ci hci
    refine (wordOfT_append S b hb ci fun v hv => ⟨e, he, ?_⟩).symm
    rw [heq]; exact inWins_of_inMsg hcap (hci v hv)
  exact ⟨fun h => isNodeT_append_aux isTrunc hW h hj, isNodeT_append_aux' isTrunc hW⟩

theorem isNodeT_new {L : Log} {q : ByteArray} {a : Digest} (hb : ¬ BadT (L ++ [(q, a)])) (I : S.NI) :
    IsNodeT isTrunc (L ++ [(q, a)]) L.length I ↔
      (∃ x, S.SeedQ L q x ∧ I = S.seedNI x) ∨
      (∃ i I₀ msg k hs hb' caps, ChildQT isTrunc L q i I₀ msg k hs hb' caps ∧
        I = S.childNI I₀.x k hs hb' caps a) := by
  have hbF := not_fullBad_of_not_badT hb
  have hself : ¬ InWins a q := by
    have := not_inWins_of_not_bad hbF (i := L.length) (j := L.length) le_rfl
      List.getElem?_concat_length List.getElem?_concat_length
    simpa using this
  have hW : ∀ (b : Bool) (m : Bytes), (∃ ai : Digest, q = toQ (ai.toList ++ m)) → 32 + m.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v m) → wordOfT S b L ci = wordOfT S b (L ++ [(q, a)]) ci := by
    rintro b m ⟨ai, rfl⟩ hcap ci hci
    refine (wordOfT_append' S b hb ci fun v hv e' he' heq => ?_).symm
    simp only [List.mem_singleton] at he'
    subst he'
    simp only at heq
    apply hself; rw [heq]; exact inWins_of_inMsg hcap (hci v hv)
  constructor
  · intro h
    cases h with
    | seed x hr h0 hq hcap =>
      left
      rw [List.getElem?_append_left hr] at h0
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      exact ⟨x, ⟨_, _, h0, hq.1, hcap⟩, rfl⟩
    | child hI hij hi hq hcap hs =>
      right
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨hq1, rfl⟩ := hq
      have hi' := hi
      rw [List.getElem?_append_left hij] at hi'
      refine ⟨_, _, _, _, _, _, _, ⟨(isNodeT_append isTrunc hb hij _).mp hI, ⟨_, _, hi', hq1⟩, hcap,
        (S.atS _).steps_congrW' (fun ci hci => (hW _ _ ⟨_, hq1⟩ hcap ci hci).symm) hs⟩, rfl⟩
  · rintro (⟨x, ⟨r, a₀, h0, rfl, hcap⟩, rfl⟩ | ⟨i, I₀, msg, k, hs, hb', caps,
      ⟨hI, ⟨qi, ai, hi, rfl⟩, hcap, hst⟩, rfl⟩)
    · have hr : r < L.length := (List.getElem?_eq_some_iff.mp h0).1
      exact IsNodeT.seed x hr (by rw [List.getElem?_append_left hr]; exact h0)
        List.getElem?_concat_length hcap
    · have hi' : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
      exact IsNodeT.child ((isNodeT_append isTrunc hb hi' _).mpr hI) hi'
        (by rw [List.getElem?_append_left hi']; exact hi) List.getElem?_concat_length hcap
        ((S.atS _).steps_congrW' (fun ci hci => hW _ _ ⟨_, rfl⟩ hcap ci hci) hst)

theorem nodeT_inv {L : Log} {j : Nat} {I : S.NI} (h : IsNodeT isTrunc L j I) : Inv (S.P I.x) I.st := by
  induction h with
  | seed x hr h0 hq hcap => exact ⟨VerifierProgram.Reachable.nil, after_nil _⟩
  | child hI hij hi hq hcap hs ih =>
    rename_i i j I qi ai a msg k hs' hb caps
    obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfT S (isTrunc I.x) L) ih _ hs
    have ha' := after_snoc ha (Ev.sample (S.chal a))
    simp only [VerifierProgram.after] at ha'
    exact ⟨VerifierProgram.Reachable.sample _ hr ha, ha'⟩

/-! ### Potential and step law -/

open Classical in
noncomputable def termT (K : KCert S R) (L : Log) (j : Nat) : ℝ≥0 :=
  if h : ∃ I, IsNodeT isTrunc L j I then contrib K L j h.choose else 0

noncomputable def sumTT (K : KCert S R) (L : Log) : ℝ≥0 :=
  ∑ j ∈ Finset.range L.length, termT isTrunc K L j

open Classical in
noncomputable def μT (K : KCert S R) (L : Log) : ℝ≥0 :=
  if BadT L then 1 else sumTT isTrunc K L

def badCountT (n : Nat) : Nat := Lvm.FS.badCount + (3 * n + 2) * 2 ^ 28

noncomputable def εSizeT (K : KCert S R) (n : Nat) : ℝ≥0 :=
  K.ε + K.εB + (badCountT n : ℝ≥0) / 2 ^ 256

noncomputable def εFST (K : KCert S R) : ℝ≥0 :=
  K.ε + K.εB + ((Lvm.FS.badCount + (3 * logCap + 1) * 2 ^ 27 : Nat) : ℝ≥0) / 2 ^ 256

/-- Reserve part of the uniform per-query budget on shorter logs, where fewer labels
can already have been exposed. This reserve returns to zero at the query limit. -/
noncomputable def projectionReserve (n : Nat) : ℝ≥0 :=
  (3 * (n : ℝ≥0) * (logCap - n : Nat) * 2 ^ 27) / 2 ^ 256

theorem projectionReserve_step (K : KCert S R) (n : Nat) (hn : n < logCap) :
    εSizeT K n + projectionReserve (n + 1) = projectionReserve n + εFST K := by
  unfold εSizeT badCountT projectionReserve εFST
  rw [← NNReal.coe_inj]
  have hn₁ : n + 1 ≤ logCap := by omega
  have h₀ : (n : ℝ≥0) ≤ logCap := by exact_mod_cast hn.le
  have h₁ : (n : ℝ≥0) + 1 ≤ logCap := by exact_mod_cast hn₁
  push_cast [Nat.cast_sub hn₁, Nat.cast_sub hn.le, NNReal.coe_sub h₀, NNReal.coe_sub h₁]
  ring


theorem termT_of_node (K : KCert S R) {L : Log} {j : Nat} {I : S.NI} (hb : ¬ BadT L)
    (h : IsNodeT isTrunc L j I) : termT isTrunc K L j = contrib K L j I := by
  unfold termT
  rw [dite_eq_left ⟨I, h⟩, isNodeT_unique isTrunc hb (Exists.choose_spec ⟨I, h⟩) h]

theorem termT_of_not_node (K : KCert S R) {L : Log} {j : Nat} (h : ¬ ∃ I, IsNodeT isTrunc L j I) :
    termT isTrunc K L j = 0 := by
  unfold termT; rw [dite_eq_right h]

open Classical in
noncomputable def tdropT (K : KCert S R) (L : Log) (q : ByteArray) (j : Nat) : ℝ≥0 :=
  if ∃ I, IsNodeT isTrunc L j I ∧ S.Cont I ∧ ∃ e, L[j]? = some e ∧ toQ e.2.toList = q then termT isTrunc K L j
  else 0

theorem tdropT_le (K : KCert S R) (L : Log) (q : ByteArray) (j : Nat) :
    tdropT isTrunc K L q j ≤ termT isTrunc K L j := by
  unfold tdropT; split_ifs <;> simp

theorem termT_old (K : KCert S R) {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ BadT (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) {j : Nat} (hj : j < L.length) :
    termT isTrunc K (L ++ [(q, a)]) j + tdropT isTrunc K L q j = termT isTrunc K L j := by
  classical
  have hbL := Multiproof.TruncatedMerkle.not_bad_of_append hb
  by_cases hn : ∃ I, IsNodeT isTrunc L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' := (isNodeT_append isTrunc hb hj I).mpr hI
    obtain ⟨e, he⟩ : ∃ e, L[j]? = some e := ⟨L[j], List.getElem?_eq_getElem hj⟩
    have hget : (L ++ [(q, a)])[j]? = some e := by rw [List.getElem?_append_left hj]; exact he
    have hmem : toQ e.2.toList ∈ (L ++ [(q, a)]).map Prod.fst ↔
        toQ e.2.toList ∈ L.map Prod.fst ∨ toQ e.2.toList = q := by simp
    rw [termT_of_node isTrunc K hb hI', termT_of_node isTrunc K hbL hI]
    unfold tdropT contrib
    simp only [hget, he, Option.some.injEq, exists_eq_left', hmem]
    by_cases hc : S.Cont I
    · by_cases heq : toQ e.2.toList = q
      · have hnm : toQ e.2.toList ∉ L.map Prod.fst := heq ▸ hq
        have hex : ∃ I', IsNodeT isTrunc L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q := ⟨I, hI, hc, heq⟩
        rw [ite_eq_left hex, termT_of_node isTrunc K hbL hI]
        unfold contrib
        simp only [he, Option.some.injEq, exists_eq_left']
        simp [hc, heq]
      · have hex : ¬ ∃ I', IsNodeT isTrunc L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q :=
          fun ⟨_, _, _, h⟩ => heq h
        rw [ite_eq_right hex]; simp [hc, heq]
    · have hex : ¬ ∃ I', IsNodeT isTrunc L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q := by
        rintro ⟨I', hI'', hc', -⟩
        rw [isNodeT_unique isTrunc hbL hI'' hI] at hc'
        exact hc hc'
      rw [ite_eq_right hex]; simp [hc]
  · have hn' : ¬ ∃ I, IsNodeT isTrunc (L ++ [(q, a)]) j I := fun ⟨I, hI⟩ =>
      hn ⟨I, (isNodeT_append isTrunc hb hj I).mp hI⟩
    rw [termT_of_not_node isTrunc K hn', termT_of_not_node isTrunc K hn]
    unfold tdropT
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]; simp

theorem muT_empty (K : KCert S R) : μT isTrunc K [] = 0 := by
  unfold μT; rw [ite_eq_right Multiproof.TruncatedMerkle.not_bad_nil]; simp [sumTT]

theorem muT_lt_one {K : KCert S R} {L : Log} (h : μT isTrunc K L < 1) :
    ¬ BadT L ∧ sumTT isTrunc K L < 1 := by
  unfold μT at h
  by_cases hb : BadT L
  · rw [ite_eq_left hb] at h; exact absurd h (lt_irrefl _)
  · rw [ite_eq_right hb] at h; exact ⟨hb, h⟩

theorem sumTT_good (K : KCert S R) {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ BadT (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) :
    sumTT isTrunc K (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdropT isTrunc K L q j =
      sumTT isTrunc K L + termT isTrunc K (L ++ [(q, a)]) L.length := by
  unfold sumTT
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => termT_old isTrunc K hb hq (Finset.mem_range.mp hj)

theorem muT_step (K : KCert S R) (L : Log) (q : ByteArray) (hl : L.length < logCap)
    (hμ : μT isTrunc K L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, μT isTrunc K (L ++ [(q, a)]) ≤ (μT isTrunc K L + εSizeT K L.length) * 2 ^ 256 := by
  classical
  obtain ⟨hbL, -⟩ := muT_lt_one isTrunc hμ
  have hμL : μT isTrunc K L = sumTT isTrunc K L := by unfold μT; rw [ite_eq_right hbL]
  rw [hμL]
  set D := ∑ j ∈ Finset.range L.length, tdropT isTrunc K L q j with hDdef
  have hD : D ≤ sumTT isTrunc K L := Finset.sum_le_sum fun j _ => tdropT_le isTrunc K L q j
  set X := sumTT isTrunc K L - D with hX
  have hXD : X + D = sumTT isTrunc K L := tsub_add_cancel_of_le hD
  have hgood : ∀ a, ¬ BadT (L ++ [(q, a)]) →
      sumTT isTrunc K (L ++ [(q, a)]) = X + termT isTrunc K (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTT_good isTrunc K ha hq
    rw [← hXD, add_right_comm] at h1
    exact add_right_cancel h1
  suffices hsuff : ∀ newF : Digest → ℝ≥0,
      (∀ a, ¬ BadT (L ++ [(q, a)]) → termT isTrunc K (L ++ [(q, a)]) L.length ≤ newF a) →
      ∑ a, newF a ≤ 2 ^ 256 * (D + K.ε + K.εB) →
      ∑ a : Digest, μT isTrunc K (L ++ [(q, a)]) ≤ (sumTT isTrunc K L + εSizeT K L.length) * 2 ^ 256 by
    by_cases hseed : ∃ x, S.SeedQ L q x
    · obtain ⟨x, hx⟩ := hseed
      refine hsuff (fun _ => gterm K (S.seedNI x)) (fun a ha => ?_) ?_
      · have hN := (isNodeT_new isTrunc ha (S.seedNI x)).mpr (Or.inl ⟨x, hx, rfl⟩)
        rw [termT_of_node isTrunc K ha hN]; exact contrib_le_gterm K _ _ _
      · rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans ?_ (le_add_of_nonneg_left zero_le |>.trans_eq (add_assoc _ _ _).symm)
        exact group_le K (x := x) VerifierProgram.Reachable.nil trivial (after_nil _)
    · by_cases hchild : ∃ i I₀ msg k hs hb' caps, ChildQT isTrunc L q i I₀ msg k hs hb' caps
      · obtain ⟨i, I₀, msg, k, hs, hb', caps, hC⟩ := hchild
        refine hsuff (fun a => gterm K (S.childNI I₀.x k hs hb' caps a)) (fun a ha => ?_) ?_
        · have hN := (isNodeT_new isTrunc ha _).mpr
            (Or.inr ⟨i, I₀, msg, k, hs, hb', caps, hC, rfl⟩)
          rw [termT_of_node isTrunc K ha hN]; exact contrib_le_gterm K _ _ _
        · rw [sum_child]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          obtain ⟨hI, ⟨qi, ai, hi, hqeq⟩, hcap, hst⟩ := hC
          by_cases hm : msg = []
          · subst hm
            obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
            simp only at ho hhb
            subst hhb
            have hg : gterm K I₀ ≤ D := by
              have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
              have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp
              have hcont : S.Cont I₀ := ⟨k, hs, ho⟩
              have ht : tdropT isTrunc K L q i = gterm K I₀ := by
                unfold tdropT
                rw [ite_eq_left ⟨I₀, hI, hcont, (qi, ai), hi, hq'⟩, termT_of_node isTrunc K hbL hI]
                unfold contrib
                rw [ite_eq_right]
                rintro ⟨-, e, he, hm⟩
                rw [hi, Option.some.injEq] at he
                subst he
                exact hq (hq' ▸ hm)
              rw [← ht]
              exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
            refine le_trans ?_ (le_add_of_nonneg_right zero_le)
            refine le_trans ?_ (le_add_of_nonneg_right zero_le)
            refine le_trans (le_of_eq ?_) hg
            unfold gterm
            rw [← escR_opens' _ ho, ← escR_opens' _ ho]
          · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfT S (isTrunc I₀.x) L) (nodeT_inv isTrunc hI) _ hst
            obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by
              simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
            simp only at h1 h2 h3 h4
            rw [← escR_opens' _ h4, ← escR_opens' _ h4]
            refine (group_le K h1 h3 h2).trans ?_
            rw [add_assoc]; exact le_add_of_nonneg_left zero_le
      · refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
        have hn : ¬ ∃ I, IsNodeT isTrunc (L ++ [(q, a)]) L.length I := by
          rintro ⟨I, hI⟩
          rcases (isNodeT_new isTrunc ha I).mp hI with ⟨x, hx, -⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, -⟩
          · exact hseed ⟨x, hx⟩
          · exact hchild ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
        rw [termT_of_not_node isTrunc K hn]
  intro newF h1 h2
  have hbad : (Finset.univ.filter fun a : Digest => BadT (L ++ [(q, a)])).card ≤ badCountT L.length := by
    have hc := card_declared_bad hbL hq hl
    have hEq : Finset.univ.filter (fun a : Digest => BadT (L ++ [(q, a)])) =
        satisfying (fun a : Digest => BadT (L ++ [(q, a)])) := by
      ext a; simp [mem_satisfying]
    rw [hEq]; exact hc
  have hpt : ∀ a, μT isTrunc K (L ++ [(q, a)]) ≤
      (if BadT (L ++ [(q, a)]) then 1 else 0) + (X + newF a) := by
    intro a
    unfold μT
    split_ifs with ha
    · exact le_add_of_le_of_nonneg le_rfl zero_le
    · rw [zero_add, hgood a ha]; exact add_le_add le_rfl (h1 a ha)
  calc ∑ a : Digest, μT isTrunc K (L ++ [(q, a)])
      ≤ ∑ a : Digest, ((if BadT (L ++ [(q, a)]) then 1 else 0) + (X + newF a)) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = ((Finset.univ.filter fun a : Digest => BadT (L ++ [(q, a)])).card : ℝ≥0) +
          (2 ^ 256 * X + ∑ a, newF a) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (badCountT L.length : ℝ≥0) + (2 ^ 256 * X + 2 ^ 256 * (D + K.ε + K.εB)) := by
        exact add_le_add (by exact_mod_cast hbad) (add_le_add le_rfl h2)
    _ = (sumTT isTrunc K L + εSizeT K L.length) * 2 ^ 256 := by
        rw [← hXD]
        unfold εSizeT
        have h256 : (2 : ℝ≥0) ^ 256 ≠ 0 := by positivity
        field_simp
        ring

/-- Length-adjusted potential with a uniform bound on each fresh query's expected increase. -/
noncomputable def μAdjustedT (K : KCert S R) (L : Log) : ℝ≥0 :=
  μT isTrunc K L + projectionReserve L.length

theorem muT_le_adjusted (K : KCert S R) (L : Log) :
    μT isTrunc K L ≤ μAdjustedT isTrunc K L :=
  le_add_of_nonneg_right zero_le

set_option maxRecDepth 4000 in
theorem muAdjustedT_step (K : KCert S R) (L : Log) (q : ByteArray) (hl : L.length < logCap)
    (hμ : μAdjustedT isTrunc K L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, μAdjustedT isTrunc K (L ++ [(q, a)]) ≤
      (μAdjustedT isTrunc K L + εFST K) * 2 ^ 256 := by
  classical
  have hBase := muT_step isTrunc K L q hl ((muT_le_adjusted isTrunc K L).trans_lt hμ) hq
  have hNext : ∀ a : Digest,
      μAdjustedT isTrunc K (L ++ [(q, a)]) =
        μT isTrunc K (L ++ [(q, a)]) + projectionReserve (L.length + 1) := by
    intro a
    simp only [μAdjustedT, List.length_append, List.length_singleton]
  simp only [hNext, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (add_le_add hBase le_rfl).trans_eq ?_
  unfold μAdjustedT
  rw [mul_comm (2 ^ 256) (projectionReserve _), ← add_mul, add_assoc,
    projectionReserve_step K L.length hl, ← add_assoc]

/-! ### Final law (`final_goodT`, `final_lawT`, `kstate_of_kcertT`) -/

open Classical in
theorem group_endT (K : KCert S R) {L : Log} (hb : ¬ BadT L) (hS : sumTT isTrunc K L < 1) {j : Nat}
    {I : S.NI} (hN : IsNodeT isTrunc L j I) {s : PS} {buf : Bytes}
    (hst : (S.atS I.x).Steps (wordOfT S (isTrunc I.x) L) (I.st, buf) (s, [])) (hp : IsEnd s.p) :
    ((K.cert I.x).D s.hb → (K.cert I.x).D s.h) ∧ (¬ K.B I.x s.hb → ¬ K.B I.x s.h) := by
  by_cases hm : buf = []
  · subst hm
    obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
    have hnc := S.not_cont_of_opens ho (isEnd_not_query hp) (isEnd_not_sample hp)
    have hj : j < L.length := by
      obtain ⟨e, he, -⟩ := isNodeT_size isTrunc hN
      exact (List.getElem?_eq_some_iff.mp he).1
    have hlt : contrib K L j I < 1 := by
      rw [← termT_of_node isTrunc K hb hN]
      refine lt_of_le_of_lt ?_ hS
      exact Finset.single_le_sum (f := termT isTrunc K L) (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
    unfold contrib at hlt
    rw [ite_eq_right (fun h => hnc h.1)] at hlt
    unfold gterm at hlt
    rw [escR_opens' _ ho, escR_opens' _ ho, escR_isEnd _ _ hp, escR_isEnd _ _ hp, ← hhb] at hlt
    constructor
    · intro hD
      by_contra hD'
      rw [ite_eq_left hD, ite_eq_right hD'] at hlt
      exact absurd (le_add_of_le_of_nonneg le_rfl zero_le) (not_le.mpr hlt)
    · intro hB hB'
      rw [ite_eq_left hB, ite_eq_right (show ¬ ¬ K.B I.x s.h from fun h => h hB')] at hlt
      exact absurd (le_add_of_nonneg_left zero_le) (not_le.mpr hlt)
  · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfT S (isTrunc I.x) L) (nodeT_inv isTrunc hN) _ hst
    obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
    by_cases hg : (∃ k, pb = .sample k) ∨ (∃ i ps k, pb = .query i ps k)
    · constructor
      · intro hD
        by_contra hD'
        have := escD_le K h1 h3 h2 hg hD
        rw [escR_opens' _ h4, escR_isEnd _ _ hp, ite_eq_right hD'] at this
        exact absurd K.ε_lt_one (not_lt.mpr this)
      · intro hB hB'
        have := escB_le K h1 h3 h2 hg hB
        rw [escR_opens' _ h4, escR_isEnd _ _ hp, ite_eq_right (show ¬ ¬ K.B I.x s.h from fun h => h hB')] at this
        exact absurd K.εB_lt_one (not_lt.mpr this)
    · have hq : ¬ ∃ i ps k, pb = .query i ps k := fun h => hg (Or.inr h)
      have := opens_of_not_query h4 hq
      simp only [Prod.mk.injEq] at this
      rw [← this.2]
      exact ⟨id, id⟩

def AlignT (S : Scheme) (trunc : Bool) (L : Log) (caps : List CapI) (h : List Ev) : Prop :=
  commits h = caps.map fun ci => (ci.ht, ci.wd, wordOfT S trunc L ci)

open Classical in
theorem trunT_accept (K : KCert S R) {L : Log} (hb : ¬ BadT L) (hS : sumTT isTrunc K L < 1) (x : S.Stmt) :
    ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes)
      (h hbc : List Ev) (j : Nat) (I : S.NI) (hf : List Ev),
      IsNodeT isTrunc L j I → I.x = x → (∃ e, L[j]? = some e ∧ e.2 = st) →
      (S.atS x).Steps (wordOfT S (isTrunc x) L) (I.st, buf) (⟨p, h, hbc, caps⟩, []) →
      (∀ h', h' <+: h → Boundary h' → (K.cert x).D h' → (K.cert x).D hbc) →
      ¬ K.B x hbc → (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') →
      AlignT S (isTrunc x) L caps h →
      trunT (S.atS x) (isTrunc x) L p st buf caps body h = some (true, hf) →
      (S.P x).Reachable hf ∧ (S.P x).after hf = some (.ret true) ∧ ¬ K.B x hf ∧
        (∀ h', h' <+: hf → Boundary h' → ¬ K.B x h') ∧
        ∀ h', h' <+: hf → Boundary h' → ¬ (K.cert x).D h' := by
  have hbF := not_fullBad_of_not_badT hb
  intro p
  induction p with
  | ret b =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trunT, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨hb1, rfl⟩ := hrun
    have hbt : b = true := by cases b <;> simp_all
    subst hbt; subst hx
    obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfT S (isTrunc I.x) L) (nodeT_inv isTrunc hN) _ hsteps
    obtain ⟨hgD, hgB⟩ := group_endT isTrunc K hb hS hN hsteps (Or.inr (Or.inr rfl))
    have hfin : ¬ (K.cert I.x).D h := (K.cert I.x).final hr ha
    exact ⟨hr, ha, hgB hB, hB', fun h' hp' hbd' hD' => hfin (hgD (hD h' hp' hbd' hD'))⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunT] at hrun
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunT] at hrun
  | read k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trunT, atS_capBytes, atS_capI, atS_wordOfT, atS_openAllT, atS_chal, atS_decE] at hrun
    by_cases hl : body.length < (S.atS x).rw (nReads h)
    · rw [ite_eq_left hl] at hrun; simp at hrun
    · rw [ite_eq_right hl] at hrun
      subst hx
      obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfT S (isTrunc I.x) L) (nodeT_inv isTrunc hN) _ hsteps
      obtain ⟨hgD, hgB⟩ := group_endT isTrunc K hb hS hN hsteps (Or.inl ⟨k, rfl⟩)
      set y := S.decE (body.take ((S.atS I.x).rw (nReads h))) with hy
      have h24 : (body.take ((S.atS I.x).rw (nReads h))).length = (S.atS I.x).rw (nReads h) := by simp; omega
      have hBn : ¬ K.B I.x (h ++ [Ev.read y]) := K.B_read y hr ha (hgB hB)
      refine ih y st (buf ++ body.take ((S.atS I.x).rw (nReads h))) caps
        (body.drop ((S.atS I.x).rw (nReads h))) (h ++ [Ev.read y])
        (h ++ [Ev.read y]) j I hf hN rfl hst ?_ ?_ hBn ?_ ?_ hrun
      · have h1 := (S.atS _).steps_append_msg hsteps (body.take ((S.atS I.x).rw (nReads h)))
        simp only [List.nil_append] at h1
        refine h1.tail ?_
        have := Step.read (S := S.atS I.x) (W := wordOfT S (isTrunc I.x) L) (k := k) (h := h) (hb := hbc) (caps := caps)
          (msg := body.take ((S.atS I.x).rw (nReads h))) (by omega)
        rwa [List.take_take, min_self, List.drop_eq_nil_of_le (by rw [h24])] at this
      · intro h' hp' hbd' hD'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hD'
        · exact (K.cert I.x).read y hr ha (hgD (hD h' hp'' hbd' hD'))
      · intro h' hp' hbd'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hBn
        · exact hB' h' hp'' hbd'
      · unfold AlignT at hal ⊢
        rw [commits_append, hal]; simp [commits]
  | sample k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trunT, atS_capBytes, atS_capI, atS_wordOfT, atS_openAllT, atS_chal, atS_decE] at hrun
    by_cases hcap : 32 + buf.length ≤ queryCap
    · rw [ite_eq_left hcap] at hrun
      cases hf' : L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rw [hf'] at hrun; simp at hrun
      | some e =>
        rw [hf', Option.bind_some] at hrun
        obtain ⟨hpe, j', hj', hLj', -⟩ := List.find?_eq_some_iff_getElem.mp hf'
        have he1 : e.1 = toQ (st.toList ++ buf) := by simpa using hpe
        have hgj' : L[j']? = some (toQ (st.toList ++ buf), e.2) := by
          rw [List.getElem?_eq_some_iff]; exact ⟨hj', by rw [hLj', ← he1]⟩
        obtain ⟨e₀, he₀, hst₀⟩ := hst
        have hjj : j < j' := by
          by_contra hle
          refine not_inWins_of_not_bad hbF (i := j') (j := j) (by omega) hgj' he₀ ?_
          refine ⟨by rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap, 0,
            by rw [size_toQ, List.length_append, Vector.length_toList]; omega, ?_⟩
          unfold win; rw [qb_toQ, List.drop_zero, dg_toList_append]; exact hst₀
        have hN' : IsNodeT isTrunc L j' (S.childNI I.x k h hbc caps e.2) :=
          IsNodeT.child hN hjj (by rw [he₀]) (by rw [hgj', ← hst₀]) hcap (by rw [hx]; exact hsteps)
        refine ih (S.chal e.2) e.2 [] caps body (h ++ [Ev.sample (S.chal e.2)]) hbc j'
          (S.childNI I.x k h hbc caps e.2) hf hN' hx ⟨_, hgj', rfl⟩ Relation.ReflTransGen.refl
          ?_ hB ?_ ?_ hrun
        · intro h' hp' hbd' hD'
          rcases List.prefix_concat_iff.mp hp' with rfl | hp''
          · exact absurd hbd' (not_boundary_snoc_sample _ _)
          · exact hD h' hp'' hbd' hD'
        · intro h' hp' hbd'
          rcases List.prefix_concat_iff.mp hp' with rfl | hp''
          · exact absurd hbd' (not_boundary_snoc_sample _ _)
          · exact hB' h' hp'' hbd'
        · unfold AlignT at hal ⊢
          rw [commits_append, hal]; simp [commits]
    · rw [ite_eq_right hcap] at hrun; simp at hrun
  | commit ht w k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trunT, atS_capBytes, atS_capI, atS_wordOfT, atS_openAllT, atS_chal, atS_decE] at hrun
    by_cases hl : body.length < S.capBytes ht w
    · simp only [hl, ↓reduceIte] at hrun; simp at hrun
    · simp only [hl, ↓reduceIte] at hrun
      subst hx
      obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfT S (isTrunc I.x) L) (nodeT_inv isTrunc hN) _ hsteps
      obtain ⟨hgD, hgB⟩ := group_endT isTrunc K hb hS hN hsteps (Or.inr (Or.inl ⟨ht, w, k, rfl⟩))
      set ci := S.capI ht w body with hci
      have hcb : (body.take (S.capBytes ht w)).length = S.capBytes ht w := by simp; omega
      have hci' : S.capI ht w (body.take (S.capBytes ht w)) = ci := by
        rw [hci]; unfold capI; rw [List.take_take, min_self]
      have hws : WellShaped w (wordOfT S (isTrunc I.x) L ci) := wellShaped_wordOfT S (isTrunc I.x) L ci
      have hBn : ¬ K.B I.x (h ++ [Ev.commit ht w (wordOfT S (isTrunc I.x) L ci)]) := K.B_commit _ hr ha hws (hgB hB)
      refine ih st (buf ++ body.take (S.capBytes ht w)) (caps ++ [ci]) (body.drop (S.capBytes ht w))
        (h ++ [Ev.commit ht w (wordOfT S (isTrunc I.x) L ci)])
        (h ++ [Ev.commit ht w (wordOfT S (isTrunc I.x) L ci)]) j I hf hN rfl hst ?_ ?_ hBn ?_ ?_ hrun
      · have h1 := (S.atS _).steps_append_msg hsteps (body.take (S.capBytes ht w))
        simp only [List.nil_append] at h1
        refine h1.tail ?_
        have := Step.commit (S := S.atS I.x) (W := wordOfT S (isTrunc I.x) L) (ht := ht) (w := w) (k := k)
          (h := h) (hb := hbc) (caps := caps) (msg := body.take (S.capBytes ht w))
          (by simp only [atS_capBytes]; omega)
        simp only [atS_capBytes, atS_capI] at this
        rwa [hci', List.drop_eq_nil_of_le (by omega)] at this
      · intro h' hp' hbd' hD'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hD'
        · exact (K.cert I.x).commit _ hr ha hws (hgD (hD h' hp'' hbd' hD'))
      · intro h' hp' hbd'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hBn
        · exact hB' h' hp'' hbd'
      · unfold AlignT at hal ⊢
        rw [commits_append, hal]; simp [commits, hci, capI]
  | query i ps k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trunT, atS_capBytes, atS_capI, atS_wordOfT, atS_openAllT, atS_chal, atS_decE] at hrun
    cases hci : caps[i]? with
    | none => rw [hci] at hrun; simp at hrun
    | some ci =>
      rw [hci] at hrun; simp only at hrun
      cases ho : (openAllT S (isTrunc x) ci ps body).runLog L with
      | none => rw [ho] at hrun; simp at hrun
      | some r =>
        rw [ho, Option.bind_some] at hrun
        rcases r with _ | ⟨rows, rest⟩
        · simp at hrun
        · simp only at hrun
          have hrows := openAllT_rows S (isTrunc x) (nodup_snd_of_not_bad hbF)
            (nodup_logical_of_not_badT hb) ci ps body rest rows ho
          have hans : answer h i ps = some rows := by
            unfold answer
            rw [hal, List.getElem?_map, hci, Option.map_some, Option.map_some, hrows]
          refine ih rows st buf caps rest (h ++ [Ev.query rows]) hbc j I hf hN hx hst ?_ ?_ hB ?_ ?_ hrun
          · exact hsteps.tail (Step.open hans)
          · intro h' hp' hbd' hD'
            rcases List.prefix_concat_iff.mp hp' with rfl | hp''
            · exact absurd hbd' (not_boundary_snoc_query _ _)
            · exact hD h' hp'' hbd' hD'
          · intro h' hp' hbd'
            rcases List.prefix_concat_iff.mp hp' with rfl | hp''
            · exact absurd hbd' (not_boundary_snoc_query _ _)
            · exact hB' h' hp'' hbd'
          · unfold AlignT at hal ⊢
            rw [commits_append, hal]; simp [commits]

theorem final_goodT (K : KCert S R) (L : Log) (c : Digest) (π : Proof)
    (hμ : μT isTrunc K L < 1) (hacc : (VT S isTrunc c π).runLog L = some true) :
    ∃ x h, S.ok c x = true ∧ (S.P x).Reachable h ∧ (S.P x).after h = some (.ret true) ∧
      ¬ K.B x h ∧ (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') ∧
      (∀ h', h' <+: h → Boundary h' → ¬ (K.cert x).D h') ∧
      ∀ {W' : Type} (f : Digest → S.Stmt → List Ev → W'), ExT S isTrunc f c π L = some (f c x h) := by
  obtain ⟨hb, hS⟩ := muT_lt_one isTrunc hμ
  have hbF := not_fullBad_of_not_badT hb
  rw [runLog_VT] at hacc
  rcases hhdr : S.hdr π with _ | ⟨x, body⟩
  · rw [hhdr] at hacc; simp at hacc
  · rw [hhdr] at hacc; simp only at hacc
    by_cases hpre : S.preOk c x
    · rw [ite_eq_left hpre] at hacc
      have hok : S.ok c x = true := by unfold preOk at hpre; simp at hpre; exact hpre.1
      have hcap : 32 + (S.enc x).length ≤ queryCap := by unfold preOk at hpre; simp at hpre; exact hpre.2
      cases h0 : L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rw [h0] at hacc; simp at hacc
      | some e₀ =>
        rw [h0, Option.bind_some] at hacc
        cases h1 : L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rw [h1] at hacc; simp at hacc
        | some e₁ =>
          rw [h1, Option.bind_some] at hacc
          cases hr : trunT (S.atS x) (isTrunc x) L (S.P x) e₁.2 [] [] body [] with
          | none => rw [hr] at hacc; simp at hacc
          | some res =>
            rw [hr] at hacc
            obtain ⟨b, hf⟩ := res
            simp only [Option.map_some, Option.some.injEq] at hacc
            subst hacc
            obtain ⟨hp0, r, hrL, hLr, -⟩ := List.find?_eq_some_iff_getElem.mp h0
            obtain ⟨hp1, j₁, hj₁, hLj₁, -⟩ := List.find?_eq_some_iff_getElem.mp h1
            have he0 : e₀.1 = toQ S.q0 := by simpa using hp0
            have he1 : e₁.1 = S.seedQ e₀.2 x := by simpa using hp1
            have hgr : L[r]? = some (toQ S.q0, e₀.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hrL, by rw [hLr, ← he0]⟩
            have hgj : L[j₁]? = some (S.seedQ e₀.2 x, e₁.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj₁, by rw [hLj₁, ← he1]⟩
            have hrj : r < j₁ := by
              by_contra hle
              refine not_inWins_of_not_bad hbF (i := j₁) (j := r) (by omega) hgj hgr ?_
              refine ⟨by rw [seedQ_size]; exact hcap, 0, by rw [seedQ_size]; omega, ?_⟩
              unfold win seedQ; rw [qb_toQ, List.drop_zero, dg_toList_append]
            have hN : IsNodeT isTrunc L j₁ (S.seedNI x) := IsNodeT.seed x hrj hgr hgj hcap
            obtain ⟨hr', ha', hB', hBp, hD'⟩ := trunT_accept isTrunc K hb hS x (S.P x) e₁.2 [] [] body []
              [] j₁ (S.seedNI x) hf hN rfl ⟨_, hgj, rfl⟩ Relation.ReflTransGen.refl
              (fun h' hp' _ hD => by rw [List.prefix_nil.mp hp'] at hD; exact hD) (K.B_nil x)
              (fun h' hp' _ => by rw [List.prefix_nil.mp hp']; exact K.B_nil x)
              (by unfold AlignT; rfl) hr
            refine ⟨x, hf, hok, hr', ha', hB', hBp, hD', fun f => ?_⟩
            unfold ExT
            rw [hhdr]; dsimp only; rw [ite_eq_left hpre, h0, Option.bind_some, h1, Option.bind_some, hr]
            rfl
    · rw [ite_eq_right hpre] at hacc; simp at hacc

theorem final_lawT (K : KCert S R) (L : Log) (c : Digest) (π : Proof)
    (hμ : μT isTrunc K L < 1) (hacc : (VT S isTrunc c π).runLog L = some true) :
    ∃ w, ExT S isTrunc K.ext c π L = some w ∧ R c w := by
  obtain ⟨x, h, hok, hr, ha, hB, hBp, hD, hEx⟩ := final_goodT isTrunc K L c π hμ hacc
  exact ⟨K.ext c x h, hEx K.ext, K.extract hok hr ha hB hBp hD⟩

set_option maxRecDepth 4000 in
/-- **Hybrid Fiat-Shamir compiler theorem**: lifts any `Lvm.FS.KCert S R` to a `KState` for
`(VT S isTrunc, ExT S isTrunc K.ext)` at error `εFST K = K.ε + K.εB + (badCount + (3 * logCap + 1) * 2^27) / 2^256`. -/
noncomputable def kstate_of_kcertT (K : KCert S R) :
    KState R (VT S isTrunc) (ExT S isTrunc K.ext) (εFST K) where
  μ := μAdjustedT isTrunc K
  empty := by simp [μAdjustedT, muT_empty, projectionReserve]
  step L q hl hμ hq := muAdjustedT_step isTrunc K L q hl hμ hq
  final L c π _ hμ hacc :=
    final_lawT isTrunc K L c π ((muT_le_adjusted isTrunc K L).trans_lt hμ) hacc

end Forest

end Lvm.FST
