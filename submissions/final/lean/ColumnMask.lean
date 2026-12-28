import ColumnPacking

namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- Process the most significant bits first by returning through a
little-endian list. The third (greater) state is implicit. -/
def compareBits {F : Type} [Field F] : List F → Nat → F × F
  | [], _ => (0,1)
  | r :: rs, c =>
    let (lt,eq) := compareBits rs (c/2)
    if c%2 = 1 then (lt+(1+r)*eq,r*eq) else (lt,(1+r)*eq)

def below {F : Type} [Field F] (c : Nat) (p : List F) := (compareBits p c).1

theorem equal_state {F : Type} [Field F] (p : List F) (c : Nat) :
    (compareBits p c).2 = eqAtF p c := by
  induction p generalizing c with
  | nil => rfl
  | cons r rs ih => simp only [compareBits,eqAtF]; split <;> simp [ih]

theorem below_step {F : Type} [Field F] (r : F) (rs : List F) (c : Nat) :
    below c (r::rs) = below (c/2) rs +
      (if c%2 = 1 then (1+r)*eqAtF rs (c/2) else 0) := by
  simp only [below,compareBits]; split <;> simp [equal_state]

theorem below_cube {F : Type} [Field F] [CharP F 2] (n i c : Nat)
    (hi : i < 2^n) (hc : c < 2^n) :
    below c (bitsF i n : List F) = if i < c then 1 else 0 := by
  induction n generalizing i c with
  | zero => have : ¬ i < c := by omega
            rw [ite_eq_right this]; rfl
  | succ n ih =>
    rw [pow_succ] at hi hc
    have hu : i/2 < 2^n := by omega
    have hv : c/2 < 2^n := by omega
    rw [bitsF,below_step,ih _ _ hu hv,eqAtF_bitsF_lt hu hv]
    split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]

theorem below_ma (n c : Nat) : IsMA n (below c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    have h := (ih (c/2)).mul_split 1 (isMA_const 1 1)
    rw [Nat.add_comm] at h
    let d := fun p : List E2 => below (c/2) (p.drop 1)
    have hd : IsMA (n+1) d := h.congr (by intro p _; simp [d])
    by_cases hc : c%2 = 1
    · refine (hd.add (isMA_eqAtF (n+1) (2*(c/2)))).congr ?_
      rintro (_|⟨r,rs⟩) hp
      · simp at hp
      simp [below_step,d,hc,eqAtF]
    · refine hd.congr ?_
      rintro (_|⟨r,rs⟩) hp
      · simp at hp
      simp [below_step,d,hc]

/-- Mask in the polynomial order (four lane bits, then fifteen row
bits). The last 256 rows are live only in lanes zero through seven. -/
def supportMask {F : Type} [Field F] (p : List F) :=
  let l := p.take 4
  let r := p.drop 4
  below 14 l * below 24576 r + below 8 l * (below 24832 r + below 24576 r)

theorem support_ma : IsMA 19 supportMask :=
  ((below_ma 15 24576).mul_split 4 (below_ma 4 14)).add
    (((below_ma 15 24832).add (below_ma 15 24576)).mul_split 4 (below_ma 4 8))

def occupied (i : Nat) : Prop :=
  i%16 < 14 ∧ (i/16 < 24576 ∨ (i/16 < 24832 ∧ i%16 < 8))

instance (i : Nat) : Decidable (occupied i) := by unfold occupied; infer_instance

theorem support_cube {F : Type} [Field F] [CharP F 2] (i : Nat) (hi : i < 2^19) :
    supportMask (bitsF i 19 : List F) = if occupied i then 1 else 0 := by
  have split : (bitsF i 19 : List F) = bitsF (i%16) 4 ++ bitsF (i/16) 15 := by
    have h := replaceBits (F:=F) (i%16) (i/16) 4 15
    rw [show (2:Nat)^4=16 by decide,Nat.mod_mod,Nat.mod_add_div] at h
    exact h.symm
  have hl : i%16 < 2^4 := by omega
  have hr : i/16 < 2^15 := by omega
  rw [supportMask,split]
  simp only [List.take_left' (bitsF_length _ _),List.drop_left' (bitsF_length _ _),
    below_cube 4 _ 14 hl (by decide),below_cube 4 _ 8 hl (by decide),
    below_cube 15 _ 24576 hr (by decide),below_cube 15 _ 24832 hr (by decide)]
  unfold occupied
  split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]

theorem support_mle (p : List E2) (hp : p.length = 19) :
    supportMask p = ∑ i : Fin (2^19), (if occupied i then 1 else 0) * eqPt (boolPt 19 i) p := by
  rw [support_ma.sum_eq p hp]
  refine sum_congr rfl fun i _ => ?_
  rw [Ty.boolPt_eq_bitsF,support_cube _ i.isLt]

theorem occupied_iff (i : Idx) (a : Fin 4) :
    occupied i ↔ used ((layout (i,a)).val / 1024) := by
  have hi : i.val < 524288 := i.isLt
  have h := coords (i.val%16) (i.val/16) a (by omega) (by omega) a.isLt
  change occupied i.val ↔ used (addr (i.val%16) (i.val/16) a.val / 1024)
  unfold occupied used
  rw [h.2.2.1]
  have hb := h.2.2.2
  omega

end Packed674.Columns14
