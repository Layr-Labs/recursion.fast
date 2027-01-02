import S2JointBinding
import S2TrialDraw
import S2TrialReader
import PackedBundle0359

/-! ## S2SharedLate: 2-layer (`Layer2L`) retroactive Merkle-binding pool, `RetroLaw`, and `pricedDraw`.
Closes the full 2-layer adaptive sub-byte Merkle binding + mean-bank soundness loop (`S2JointBinding` + `S2TrialDraw`). -/
section ScopeS2LateBad

namespace Packed674.S2.JointLate2L
open RecursionFast Lvm Lvm6.Balanced Finset Packed674.S2 LeanVM.Parameters Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def paidLimit (l : Layer2L) : Nat := l.ticket
def paid (l : Layer2L) (d : Digest) : Prop := Packed674.Wire.ticket d < paidLimit l

theorem paid_card (l : Layer2L) : (satisfying (paid l)).card ≤ 2^192 * paidLimit l := by
  let enc : ↥(satisfying (paid l)) → (E2 × Fin (paidLimit l)) × LatePoint.Coordinate := fun d =>
    ((Packed674.Wire.fieldOf d, ⟨Packed674.Wire.ticket d, (mem_satisfying (paid l) d.val).mp d.property⟩),
      LatePoint.lanes d 3)
  have he : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    exact Packed674.Wire.fields_inj (congrArg (fun p => p.1.1) h)
      (congrArg (fun p => p.1.2.val) h) (congrArg Prod.snd h)
  have h := Fintype.card_le_of_injective enc he
  simp only [Fintype.card_coe, Fintype.card_prod, LatePoint.Coordinate, Fintype.card_fin, card_E2] at h
  exact h.trans (by cases l <;> decide)

def passing (l : Layer2L) : Nat := 33 * 2^51 * paidLimit l + 4440
abbrev Active := Log → ByteArray → Prop
def always : Active := fun _ _ => True
def counter (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) :=
  boundedCount test (fun _ _ => h) n L

variable {α : Type}

theorem tail (G : OProg α) (test : Active) (h : Digest → Prop) (n a : Nat)
    (step : 33 * n * (satisfying h).card ≤ 32 * a * 2^256) :
    prob (fun _ L => a + 4440 < counter test h n L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  refine prob_boundedCount_gt_le test (fun _ _ => h) n a _ ((satisfying h).card / (2 : ℝ≥0)^256)
    (fun _ _ _ => le_rfl) ?_ le_rfl G
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast step

theorem paid_tail (l : Layer2L) (G : OProg α) :
    prob (fun _ L => passing l < counter always (paid l) logCap L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  apply tail
  exact (Nat.mul_le_mul_left _ (paid_card l)).trans (by cases l <;> decide +kernel)

def layers : Finset Layer2L := {.first, .last}
theorem layer_mem (l : Layer2L) : l ∈ layers := by cases l <;> decide

def Bad (L : Log) : Prop := ∃ l ∈ layers, passing l < counter always (paid l) logCap L

theorem not_bad_nil : ¬ Bad [] := by
  rintro ⟨l, _, h⟩
  simp [counter, boundedCount_nil] at h

theorem bad_mono {L R : Log} (h : Bad L) : Bad (L ++ R) := by
  obtain ⟨l, hl, h⟩ := h
  exact ⟨l, hl, h.trans_le (boundedCount_mono _ _ _)⟩

theorem prob_bad_le (G : OProg α) :
    prob (fun _ L => Bad L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 150 := by
  unfold Bad
  refine (prob_exists_le layers _ G []).trans ?_
  apply (sum_le_sum (fun l _ => paid_tail l G)).trans
  rw [sum_const, nsmul_eq_mul, show layers.card = 2 by decide, ← NNReal.coe_le_coe]
  push_cast
  norm_num

end
end Packed674.S2.JointLate2L
end ScopeS2LateBad

section ScopeS2LatePrice
namespace Packed674.S2.JointLate2L
open RecursionFast Finset Packed674.S2 Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def band (l : Layer2L) : Finset Nat :=
  (range (2 * l.sites)).filter fun i => 0 < i ∧ i.log2 ≤ l.depth ∧ l.width i < 31

theorem band_mem {l : Layer2L} {i : Nat} (hi : 0 < i) (top : i < 2 * l.sites) (short : l.width i < 31) :
    i ∈ band l := by
  refine mem_filter.mpr ⟨mem_range.mpr top, hi, ?_, short⟩
  have p := ((Nat.log2_eq_iff hi.ne').mp rfl).1
  by_contra! h
  have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (show l.depth + 1 ≤ i.log2 by omega)
  have hc : 2 * l.sites ≤ 2^(l.depth + 1) := by cases l <;> decide
  omega

def load (l : Layer2L) (_ : Nat) : Nat := passing l

theorem load_price {l : Layer2L} {i : Nat} (_hi : i ∈ band l) :
    load l i.log2 * 2^139 ≤ 295 * 2^(mchgBitWidth (l.width i)) := by
  let floor : Layer2L → Nat := fun t => if t = .first then 229 else 230
  have hw : floor l ≤ mchgBitWidth (l.width i) := by
    unfold Layer2L.width
    dsimp only
    split
    · cases l <;> decide
    · by_cases hr : l.depth - i.log2 < 16
      · have bounds (t : Layer2L) : ∀ r : Fin 16, floor t ≤ mchgBitWidth (BitGrade2L.grade t.idx r) := by
          cases t <;> decide +kernel
        exact bounds l ⟨_, hr⟩
      · rw [BitGrade2L.grade, ite_eq_right (by omega)]
        cases l <;> decide
  have h : passing l * 2^139 ≤ 295 * 2^(floor l) := by cases l <;> decide +kernel
  exact h.trans (Nat.mul_le_mul_left 295 (Nat.pow_le_pow_right (by decide) hw))

theorem fiber_price {l : Layer2L} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    (satisfying fun a => trimMchg (l.width i) a ∈ s).card * 2^139 ≤ 295 * 2^256 := by
  obtain ⟨hw, _, hiw⟩ := BitGrade2L.limits (l.width_ok i)
  have h := card_filter_mem_le (trimMchg (l.width i)) s _ (card_trimMchg_any_fiber hw)
  have he : mchgBitWidth (l.width i) + mchgDropBits (l.width i) = 256 := by
    unfold mchgDropBits
    omega
  apply (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ bound))).trans
  rw [Nat.mul_right_comm]
  apply (Nat.mul_le_mul_right _ (load_price hi)).trans
  rw [Nat.mul_assoc, ← pow_add, he]

theorem fiber_rate {l : Layer2L} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    ((satisfying fun a => trimMchg (l.width i) a ∈ s).card : ℝ≥0) ≤
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast fiber_price hi s bound

end
end Packed674.S2.JointLate2L
end ScopeS2LatePrice

section ScopeS2LatePool
namespace Packed674.S2.JointLate2L
open RecursionFast Lvm.Bip Lvm.FS Multiproof.TruncatedMerkle Finset Packed674.Machine Packed674.Machine.Chain Packed674.S2
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

def layerOf : Fin 2 → Layer2L | 0 => .first | 1 => .last

abbrev Target := Log → Digest → Nat → Option Digest

def indices (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) : Finset Nat :=
  (range L.length).filter fun t =>
    match L[t]? with
    | some (q, a) => test (L.take t) q ∧ activeCount test (L.take t) < n ∧ h a
    | none => false

def charges (l : Layer2L) (L : Log) : Finset Nat := indices always (paid l) logCap L

def obligation (rootOf : Fin 2 → Log → Nat → Digest) (k : Fin 2) (target : Target) (L : Log) (i j : Nat) : Option Digest :=
  if j < L.length then
    let root := rootOf k L j
    target (frozenPrefix L root) root i
  else none

def pool (rootOf : Fin 2 → Log → Nat → Digest) (k : Fin 2) (target : Target) (L : Log) (i : Nat) : Finset Digest :=
  if Bad L then ∅ else
    (charges (layerOf k) L).biUnion fun j => (obligation rootOf k target L i j).toFinset

theorem charge_bound {L : Log} (safe : ¬ Bad L) (l : Layer2L) :
    (charges l L).card ≤ passing l :=
  le_of_not_gt fun h => safe ⟨l, layer_mem l, h⟩

theorem pool_bound (rootOf : Fin 2 → Log → Nat → Digest) (k : Fin 2) (target : Target)
    {L : Log} {i : Nat} (_hi : i ∈ band (layerOf k)) :
    (pool rootOf k target L i).card ≤ load (layerOf k) i.log2 := by
  unfold pool
  split
  next => simp
  next safe =>
    refine card_biUnion_le.trans (le_trans ?_ (charge_bound safe (layerOf k)))
    have one (j : Nat) : (obligation rootOf k target L i j).toFinset.card ≤ 1 := by
      cases obligation rootOf k target L i j <;> simp
    simpa using sum_le_sum (s := charges (layerOf k) L) (fun j _ => one j)

theorem pool_rate (rootOf : Fin 2 → Log → Nat → Digest) (k : Fin 2) (target : Target)
    {L : Log} {i : Nat} (hi : i ∈ band (layerOf k)) :
    ((satisfying fun a => trimMchg ((layerOf k).width i) a ∈ pool rootOf k target L i).card : ℝ≥0) ≤
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
  fiber_rate hi _ (pool_bound rootOf k target hi)

end
end Packed674.S2.JointLate2L
end ScopeS2LatePool

section ScopeS2Retro
namespace Packed674.S2.JointBinding2L
open Packed674.S2.JointLedger2L Packed674.S2.JointLate2L Packed674.S2
open RecursionFast Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

inductive Linked2L (l : Layer2L) (root : Digest) (L : Log) : Nat → Digest → Prop
  | top : Linked2L l root L 1 root
  | left {i a b h} : (l.pair i a b, h) ∈ L → Linked2L l root L i h → Linked2L l root L (2 * i) a
  | right {i a b h} : (l.pair i a b, h) ∈ L → Linked2L l root L i h → Linked2L l root L (2 * i + 1) b

def canonical2L (l : Layer2L) (pre : Log) (root : Digest) (i : Nat) : Option Digest :=
  if h : ∃ d, Linked2L l root pre i d then some (trimMchg (l.width i) h.choose) else none

def charge2L (rootOf : Fin 2 → Log → Nat → Digest) (L : Log) (q : ByteArray) : Finset Digest :=
  match classify q with
  | some (_, t, d, j, w) =>
    if h : t < 2 ∧ w < 31 then
      let k : Fin 2 := ⟨t, h.1⟩
      let i := 2^d + j
      if i ∈ band (layerOf k) then
        satisfying fun a => trimMchg ((layerOf k).width i) a ∈ pool rootOf k (canonical2L (layerOf k)) L i
      else ∅
    else ∅
  | none => ∅

def retro2L (rootOf : Fin 2 → Log → Nat → Digest) (L : Log) : Prop :=
  ∃ t, ∃ h : t < L.length, 0 < t ∧ L[t].2 ∈ charge2L rootOf (L.take t) L[t].1

theorem retro2L_last {rootOf : Fin 2 → Log → Nat → Digest} {L : Log} {q : ByteArray} {a : Digest}
    (safe : ¬ retro2L rootOf L) (bad : retro2L rootOf (L ++ [(q, a)])) : a ∈ charge2L rootOf L q := by
  obtain ⟨t, ht, pos, mem⟩ := bad
  have len : (L ++ [(q, a)]).length = L.length + 1 := by simp
  by_cases lt : t < L.length
  · rw [List.take_append_of_le_length lt.le, List.getElem_append_left lt] at mem
    exact (safe ⟨t, lt, pos, mem⟩).elim
  have : t = L.length := by omega
  subst t
  rwa [List.take_left, List.getElem_concat_length rfl] at mem

theorem retro2L_bound {rootOf : Fin 2 → Log → Nat → Digest} {L : Log} {q : ByteArray}
    (safe : ¬ retro2L rootOf L) :
    ((satisfying fun a => retro2L rootOf (L ++ [(q, a)])).card : ℝ≥0) ≤
      ((charge2L rootOf L q).card : ℝ≥0) :=
  Nat.cast_le.mpr (card_le_card fun a ha => retro2L_last safe ((mem_satisfying _ a).mp ha))

theorem retro2L_law (rootOf : Fin 2 → Log → Nat → Digest) :
    JointLedger2L.RetroLaw (retro2L rootOf) where
  empty := by rintro ⟨t, h, _⟩; simp at h
  first := by
    rintro q a ⟨t, h, pos, _⟩
    simp only [List.length_singleton] at h
    omega
  step := by
    intro L q _ _ _ safe _
    refine (retro2L_bound safe).trans ?_
    unfold charge2L JointLedger2L.retroUnits
    cases he : classify q with
    | none => simp
    | some info =>
      obtain ⟨b, t, d, j, w⟩ := info
      simp only
      split
      next h =>
        rw [ite_eq_left h.2]
        split
        next hi =>
          simpa only [Nat.cast_ofNat] using
            (pool_rate rootOf ⟨t, h.1⟩ (canonical2L (layerOf ⟨t, h.1⟩)) (L := L) hi)
        next => simp
      next => simp

end
end Packed674.S2.JointBinding2L
end ScopeS2Retro

section ScopeS2PricedDraw
namespace Packed674.S2.TrialDraw2L
open RecursionFast Packed674.S2 Packed674.S2.JointBinding2L Packed674.S2.JointLedger2L Packed674.Machine
open scoped NNReal Classical
noncomputable section

theorem depth_eq (l : Layer2L) : l.depth = height l.idx := by cases l <;> decide

theorem label_eq (l : Layer2L) (i : Nat) : l.width i = bytes l.idx i.log2 := by
  cases l <;> (unfold Layer2L.width bytes Layer2L.idx Layer2L.depth height; dsimp only; split <;> rfl)

theorem allowance_eq (l : Layer2L) : allowance l = baseAllow l.idx := by cases l <;> decide

theorem count_eq (l : Layer2L) : l.draws = drawsOf l.idx := by cases l <;> decide

theorem charge_eq (l : Layer2L) (L : Log) :
    charge l (truncHitWeight l.idx L) = treeExcess l.idx L := by
  unfold charge multiplier treeExcess bankMult
  rw [allowance_eq, count_eq]
  rfl

def drawSet (l : Layer2L) (L : Log) (S : Finset Nat) : Finset Nat :=
  if S.card ≤ allowance l + truncHitWeight l.idx L then S else ∅

theorem drawSet_bound (l : Layer2L) (L : Log) (S : Finset Nat) :
    (drawSet l L S).card ≤ allowance l + truncHitWeight l.idx L := by
  unfold drawSet
  split <;> [assumption; simp]

def pricedDraw (l : Layer2L) (L : Log) (S : Finset Nat) : Test :=
  drawTest l _ _ (drawSet_bound l L S)

theorem pricedDraw_excess (l : Layer2L) (L : Log) (S : Finset Nat) :
    (pricedDraw l L S).excess ≤ logExcess L := by
  unfold pricedDraw drawTest
  dsimp only
  rw [charge_eq]
  exact treeExcess_le_logExcess (by cases l <;> decide) L

end
end Packed674.S2.TrialDraw2L
end ScopeS2PricedDraw
