import ExtractOpening76Tape
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
def offsets (i : Nat) : List Prim :=
  [.const 211 59,.op .sub 210 210 211,.const 211 8,.op .mul 210 211 210,
   .const 211 (toWord i),.op .add 210 210 211,.const 211 64,
   .op .divu 212 210 211,.op .remu 213 210 211,.const 211 5,.op .add 212 211 212,
   .const 211 1,.op .add 214 212 211,.const 211 63,.op .sub 215 211 213]
def location (i : Nat) : XIR := .seq (readAt 210 4) (.blk (offsets i))
theorem location_static (i : Nat) :
    WF (location i) ∧ NoLoopT (location i) ∧ hasOut (location i) = false ∧
    LoK (location i) ∧ sizeIR (location i) ≤ 80 ∧ ∀ t, cost (location i) t ≤ 150 := by
  simp +decide [location,offsets,readAt,WF,NoLoopT,hasOut,LoK,sizeIR,cost,blkSteps,Prim.dst,regs,rA]
private theorem subW (x y : Nat) (le : y ≤ x) (hi : x < 2^64) :
    toWord x - toWord y = toWord (x-y) := by
  have b := lt_of_le_of_lt le hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,toNat_toWord b,toNat_toWord hi]; exact le),
    toNat_toWord b,toNat_toWord hi,toNat_toWord (by omega)]
private theorem mulW (x y : Nat) : toWord x * toWord y = toWord (x*y) := by
  apply BitVec.eq_of_toNat_eq
  simp [toWord,Nat.mul_mod]
theorem location_read (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (len : 19638 ≤ p.size) (cap : p.size ≤ 8*outCap) (i : Nat) (hi : i ≤ 472) :
    let a := 8*(p.size-59)+i
    let u := semXIR (extractorInput c p L).toArray (location i) s
    (rd u.M 212).toNat = 5+a/64 ∧ (rd u.M 214).toNat = 5+a/64+1 ∧
    (rd u.M 213).toNat = a%64 ∧ (rd u.M 215).toNat = 63-a%64 := by
  let I := (extractorInput c p L).toArray
  let u := semXIR I (readAt 210 4) s
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs.1
  have read : rd u.M 210 = toWord p.size :=
    (rd_readAt I s hs (by decide : 210 < regs) (by decide : 4 < 2^64)).trans
      ((getD_toArray _ _).trans (tape_getD4 c p L))
  let a := 8*(p.size-59)+i
  unfold outCap at cap
  have lim : a < 2^64 := by unfold a; omega
  have div : toWord a / 64 = toWord (a/64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv,toNat_toWord lim,toNat_toWord (by omega)]
    rfl
  have rem : toWord a % 64 = toWord (a%64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod,toNat_toWord lim,toNat_toWord (by omega)]
    rfl
  have sub : toWord p.size - 59 = toWord (p.size-59) := subW p.size 59 (by omega) (by omega)
  have diff : 63 - toWord (a%64) = toWord (63-a%64) := subW 63 (a%64) (by omega) (by omega)
  have mul : 8 * toWord (p.size-59) + toWord i = toWord a :=
    (congrArg (· + toWord i) (mulW 8 (p.size-59))).trans (toWord_add _ _)
  have add : 5 + toWord (a/64) = toWord (5+a/64) := toWord_add 5 _
  have inc : toWord (5+a/64) + 1 = toWord (5+a/64+1) := toWord_add _ 1
  have room : 256 ≤ u.M.size := hu
  change (rd (semXIR I (.blk (offsets i)) u).M 212).toNat = 5+a/64 ∧
    (rd (semXIR I (.blk (offsets i)) u).M 214).toNat = 5+a/64+1 ∧
    (rd (semXIR I (.blk (offsets i)) u).M 213).toNat = a%64 ∧
    (rd (semXIR I (.blk (offsets i)) u).M 215).toNat = 63-a%64
  simp only [offsets,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only
    [true_and,rd_set_self,rd_set_ne,XOp.eval,read,sub,mul,div,rem,add,inc,diff,
    toNat_toWord (show 5+a/64 < 2^64 by omega),toNat_toWord (show 5+a/64+1 < 2^64 by omega),
    toNat_toWord (show a%64 < 2^64 by omega),toNat_toWord (show 63-a%64 < 2^64 by omega)]
end Packed674.Columns14.PublicPrefix
