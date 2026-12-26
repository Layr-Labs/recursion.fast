import PackedBundle0318
import PackedDigest
import LvmE2QFieldCorrect
import PackedJoint

section ScopePackedGroup





namespace Packed674.Wire
open RecursionFast Lvm Lvm.X Lvm.Bip Lvm6.Balanced LeanVM.Parameters Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 350000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def fieldOf (d : Digest) := (readE ⟨d.toArray⟩ 0).toE2
def ticket (d : Digest) := Layer.little ⟨d.toArray⟩ 16 8

theorem packed_word (d : Digest) (i : Fin 4) :
    LatePoint.lanes d i = (Layer.little ⟨d.toArray⟩ (8*i.val) 8).toUInt64.toBitVec.toFin := by
  let b := ByteArray.mk d.toArray
  have hb : 8*i.val + 8 ≤ b.size := by
    have sz : b.size = 32 := d.size_toArray
    omega
  unfold LatePoint.lanes
  rw [cr_pk_getD',Layer.row_le _ _ hb,DomainLog.le8 _ _ hb]
  rfl

theorem fields_inj {a b : Digest} (h : fieldOf a = fieldOf b) (t : ticket a = ticket b)
    (tail : LatePoint.lanes a 3 = LatePoint.lanes b 3) : a = b := by
  have eq := FE2.toE2_injective h
  apply LatePoint.lanes_injective
  funext i
  fin_cases i
  · rw [packed_word,packed_word]
    exact congrArg (fun w : FE2 => w.re.val.toBitVec.toFin) eq
  · rw [packed_word,packed_word]
    exact congrArg (fun w : FE2 => w.im.val.toBitVec.toFin) eq
  · rw [packed_word,packed_word]
    exact congrArg (fun w : Nat => w.toUInt64.toBitVec.toFin) t
  · exact tail

def charged (price : Nat) (bad : Finset E2) :=
  univ.filter fun d : Digest => ticket d < fee price ∧ fieldOf d ∈ bad

theorem charged_card (price : Nat) (bad : Finset E2) :
    (charged price bad).card ≤ bad.card * fee price * 2^64 := by
  let enc : ↥(charged price bad) → (↥bad × Fin (fee price)) × LatePoint.Coordinate := fun d =>
    ((⟨fieldOf d,(mem_filter.mp d.property).2.2⟩,⟨ticket d,(mem_filter.mp d.property).2.1⟩),
      LatePoint.lanes d 3)
  have he : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    exact fields_inj (congrArg (fun p => p.1.1.val) h)
      (congrArg (fun p => p.1.2.val) h) (congrArg Prod.snd h)
  simpa only [Fintype.card_coe,Fintype.card_prod,LatePoint.Coordinate,Fintype.card_fin] using
    Fintype.card_le_of_injective enc he

theorem charged_budget (price : Nat) (bad : Finset E2) (h : bad.card ≤ price) :
    (charged price bad).card * 2^139 ≤ 1895 * 2^256 := by
  have hf : price * fee price ≤ 1895 * 2^53 := Nat.mul_div_le _ _
  have small := (Nat.mul_le_mul_right (fee price) h).trans hf
  exact (Nat.mul_le_mul_right _ ((charged_card price bad).trans
    (Nat.mul_le_mul_right _ small))).trans (by decide)

theorem group_success {L : Log} {c t : Cursor} {x : FE2} {price : Nat}
    (h : Success L (group price) c x t) :
    ∃ b u d, Success L (takeBytes 8) c b u ∧ Success L advance u d t ∧
      ticket d < fee price ∧ fieldOf d = x.toE2 := by
  unfold group at h
  obtain ⟨b,u,hb,h⟩ := success_bind h
  obtain ⟨d,v,hd,h⟩ := success_bind h
  obtain ⟨a,w,hg,h⟩ := success_bind h
  by_cases ok : ticket d < fee price
  · unfold ticket at ok
    simp only [guard,ok,ite_true] at hg
    change some (some PUnit.unit,v) = some (some a,w) at hg
    cases hg
    change some (some (readE ⟨d.toArray⟩ 0),v) = some (some x,t) at h
    cases h
    exact ⟨b,u,d,hb,hd,ok,rfl⟩
  · unfold ticket at ok
    simp only [guard,ite_eq_right ok] at hg
    change some (none,v) = some (some a,w) at hg
    cases hg


open scoped NNReal
open Packed674.Machine Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext

theorem charged_nn (price : Nat) (bad : Finset E2) (h : bad.card ≤ price) :
    ((charged price bad).card : ℝ≥0) ≤ ε4_nn * 2^256 := by
  have aux (n : Nat) (hn : n * 2^139 ≤ 1895 * 2^256) : (n : ℝ≥0) ≤ ε4_nn * 2^256 := by
    have hu : (n : ℝ) * 2^139 ≤ 1895 * 2^256 := by exact_mod_cast hn
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    push_cast
    norm_num [epsIBNum4_120]
    linarith
  exact aux _ (charged_budget price bad h)

-- One query can increase the clean potential by at most one on a
-- charged answer. Every other answer has nonpositive drift.
theorem group_drift (f : Log → ℝ≥0) (L : Log) (q : ByteArray) (hq : Quiet L q)
    (price : Nat) (bad : Finset E2) (h : bad.card ≤ price)
    (bound : ∀ a, clean f (L ++ [(q,a)]) ≤ f L + 1)
    (rise : ∀ a, f L < clean f (L ++ [(q,a)]) → ticket a < fee price ∧ fieldOf a ∈ bad) :
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then ε4_nn else 0) * 2^256 := by
  apply le_trans (b := ∑ a : Digest, (f L + if a ∈ charged price bad then 1 else 0))
  · refine sum_le_sum fun a _ => ?_
    split
    · exact bound a
    next ha =>
      rw [add_zero]
      exact le_of_not_gt fun e => ha (mem_filter.mpr ⟨mem_univ _,rise _ e⟩)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,fintype_card_digest,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,ite_eq_left hq,add_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_comm _ (f L)]
  exact add_le_add le_rfl (charged_nn price bad h)

end
end Packed674.Wire

end ScopePackedGroup

section ScopePackedTable

namespace Lvm6.Balanced.Table
open RecursionFast Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- A fixed finite subfamily of oracle inputs, such as the public domain
requests. The actual program need never ask for the whole family. -/
abbrev Assignment (D : Finset ByteArray) := ↥D → Digest
variable {D : Finset ByteArray} {α : Type}

def answer (L : Log) (q : ByteArray) := L.find? fun e => e.1 = q

def complete (L : Log) (u : Assignment D) : Assignment D :=
  fun i => ((answer L i.val).map Prod.snd).getD (u i)

def rest (D : Finset ByteArray) (L : Log) := L.filter fun e => e.1 ∉ D

def frozen (u : Assignment D) : OProg α → OProg α
  | .ret x => .ret x
  | .query q k =>
    if h : q ∈ D then frozen u (k (u ⟨q,h⟩))
    else .query q fun d => frozen u (k d)

theorem frozen_queries (u : Assignment D) (H : ByteArray → Digest) (p : OProg α) :
    ((frozen u p).queries H).length ≤
      (p.queries (fun q => if h : q ∈ D then u ⟨q,h⟩ else H q)).length := by
  induction p with
  | ret => simp [frozen,OProg.queries]
  | query q k ih =>
    rw [frozen,OProg.queries,List.length_cons]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · rw [OProg.queries,List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem answer_rest (L : Log) {q : ByteArray} (hq : q ∉ D) :
    answer (rest D L) q = answer L q := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases h : e.1 ∈ D
    · have he : e.1 ≠ q := by intro eq; exact hq (eq ▸ h)
      simpa [answer,rest,List.filter_cons,h,List.find?_cons,he] using ih
    · simp only [rest,List.filter_cons,decide_eq_true_eq,h,not_false_eq_true,ite_true,
        answer,List.find?_cons] at *
      rw [ih]

theorem complete_other (L : Log) (u : Assignment D) {q : ByteArray} (d : Digest) (hq : q ∉ D) :
    complete (L ++ [(q,d)]) u = complete L u := by
  funext i
  have hn : q ≠ i.val := by intro e; exact hq (e.symm ▸ i.property)
  simp [complete,answer,List.find?_append,hn]

theorem complete_fresh (L : Log) (u : Assignment D) (i : ↥D) (d : Digest)
    (fresh : answer L i.val = none) :
    complete (L ++ [(i.val,d)]) u = complete L (Function.update u i d) := by
  funext j
  by_cases eq : j = i
  · subst j
    unfold answer at fresh
    simp [complete,answer,List.find?_append,fresh]
  · have ne : i.val ≠ j.val := fun h => eq (Subtype.ext h.symm)
    simp [complete,answer,List.find?_append,ne,Function.update_of_ne eq]

def exchange (i : ↥D) : (Assignment D × Digest) ≃ (Assignment D × Digest) where
  toFun x := (Function.update x.1 i x.2,x.1 i)
  invFun x := (Function.update x.1 i x.2,x.1 i)
  left_inv x := by simp
  right_inv x := by simp

theorem swap_average (i : ↥D) (f : Assignment D → ℝ≥0) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, ∑ u : Assignment D, f (Function.update u i d) = ∑ u, f u := by
  rw [sum_comm]
  have hs := Fintype.sum_equiv (exchange i) (fun x => f (Function.update x.1 i x.2))
    (fun x => f x.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  rw [hs,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  exact avg_const (f u)

end
end Lvm6.Balanced.Table

namespace Lvm6.Balanced.PackedTable
open RecursionFast Lvm.X Finset LatePoint Table Adaptive.DensePruning
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
def keys : Finset ByteArray :=
  univ.biUnion fun l : Fin 3 =>
    (range (domainSize l / 4)).image (DomainLog.request l.val)

theorem mem_keys (l : Fin 3) (g : Nat) (hg : g < domainSize l / 4) :
    DomainLog.request l.val g ∈ keys :=
  mem_biUnion.mpr ⟨l,mem_univ _,mem_image.mpr ⟨g,mem_range.mpr hg,rfl⟩⟩

theorem key_size {q : ByteArray} (hq : q ∈ keys) : q.size = 16 := by
  obtain ⟨l,_,h⟩ := mem_biUnion.mp hq
  obtain ⟨g,_,rfl⟩ := mem_image.mp h
  exact DomainLog.length_request _ _
abbrev Missing (L : Log) := HiddenGroup 0 L ⊕ HiddenGroup 1 L ⊕ HiddenGroup 2 L

def groupKey {l : Fin 3} {L : Log} (g : HiddenGroup l L) : ↥keys :=
  ⟨hiddenKey g,mem_keys l _ g.val.isLt⟩

theorem group_level {l m : Fin 3} {L : Log} {g : HiddenGroup l L} {h : HiddenGroup m L}
    (e : groupKey g = groupKey h) : l = m := by
  have t := congrArg (fun q : ↥keys => (packBytes q.val.data.toList).getD 0 0) e
  dsimp only [groupKey,hiddenKey] at t
  rw [(DomainLog.request_words _ _).1,(DomainLog.request_words _ _).1] at t
  fin_cases l <;> fin_cases m <;> first | rfl | exact absurd t (by decide)

def missingKey (L : Log) : Missing L → ↥keys :=
  Sum.elim groupKey (Sum.elim groupKey groupKey)

theorem missing_inj (L : Log) : Function.Injective (missingKey L) := by
  rintro (a|a|a) (b|b|b) h <;> dsimp only [missingKey,Sum.elim] at h
  all_goals first
    | exact absurd (group_level h) (by decide)
    | have he := hiddenKey_injective (congrArg Subtype.val h)
      subst b
      rfl

theorem complete_group {l : Fin 3} {L : Log} (g : HiddenGroup l L) (u : Assignment keys) :
    Table.complete L u (groupKey g) = u (groupKey g) := by
  have e : answer L (groupKey g).val = none := by
    apply List.find?_eq_none.mpr
    intro x hx h
    exact hiddenKey_missing g (List.mem_map.mpr ⟨x,hx,of_decide_eq_true h⟩)
  simp [Table.complete,e]

def takeMissing (L : Log) (u : Assignment keys) : Missing L → Digest := u ∘ missingKey L

theorem take_complete (L : Log) (u : Assignment keys) :
    takeMissing L (Table.complete L u) = takeMissing L u := by
  funext i
  rcases i with a|a|a <;> exact complete_group a u


def toBlocks (L : Log) : (Missing L → Digest) ≃ Completion L where
  toFun v := (fun i => v (.inl i), fun i => v (.inr (.inl i)), fun i => v (.inr (.inr i)))
  invFun z := Sum.elim z.1 (Sum.elim z.2.1 z.2.2)
  left_inv v := by funext i; rcases i with a|a|a <;> rfl
  right_inv z := rfl
def overlay {I K : Type} (e : I → K) (u : K → Digest) (v : I → Digest) (k : K) :=
  if h : ∃ i, e i = k then v h.choose else u k

theorem overlay_apply {I K : Type} (e : I → K) (he : Function.Injective e)
    (u : K → Digest) (v : I → Digest) : (overlay e u v) ∘ e = v := by
  funext i
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  simp only [Function.comp_apply,overlay,dite_eq_left h]
  exact congrArg v (he h.choose_spec)

def replaceMissing (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    Assignment keys := overlay (missingKey L) u v

theorem restrict_replace (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    takeMissing L (replaceMissing L u v) = v :=
  overlay_apply _ (missing_inj L) u v

theorem replace_twice (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    replaceMissing L (replaceMissing L u v) (takeMissing L u) = u := by
  funext k
  by_cases h : ∃ i, missingKey L i = k
  · simp only [replaceMissing,overlay,dite_eq_left h,takeMissing,Function.comp_apply,h.choose_spec]
  · simp only [replaceMissing,overlay,dite_eq_right h]

abbrev Pairing (L : Log) := Assignment keys × (Missing L → Digest)

def swapMissing (L : Log) : Pairing L ≃ Pairing L where
  toFun x := (replaceMissing L x.1 x.2,takeMissing L x.1)
  invFun x := (replaceMissing L x.1 x.2,takeMissing L x.1)
  left_inv x := by simp [replace_twice,restrict_replace]
  right_inv x := by simp [replace_twice,restrict_replace]

def projected (L : Log) (u : Assignment keys) : Completion L :=
  toBlocks L (takeMissing L (complete L u))

theorem uniform_projection (L : Log) (f : Completion L → ℝ≥0) :
    (∑ u : Assignment keys, f (projected L u)) / Fintype.card (Assignment keys) =
    (∑ z, f z) / Fintype.card (Completion L) := by
  have hs := Fintype.sum_equiv (swapMissing L) (fun x => f (toBlocks L x.2))
    (fun x => f (projected L x.1)) (by
      intro x
      simp only [projected,take_complete,swapMissing,Equiv.coe_fn_mk,restrict_replace])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  have ht := Fintype.sum_equiv (toBlocks L) (fun z => f (toBlocks L z)) f (fun _ => rfl)
  simp only [ht,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,
    Fintype.card_congr (toBlocks L)] at hs
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero),mul_comm,mul_comm (∑ z, f z)]
  exact hs.symm

end
end Lvm6.Balanced.PackedTable

end ScopePackedTable

section ScopePackedLateBad


namespace Packed674.Late
open RecursionFast Lvm Lvm6.Balanced Finset Layer LeanVM.Parameters Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def paid (l : Layer) (d : Digest) := Wire.ticket d < l.threshold

theorem paid_card (l : Layer) : (satisfying (paid l)).card ≤ 2^192 * l.threshold := by
  let enc : ↥(satisfying (paid l)) → (E2 × Fin l.threshold) × LatePoint.Coordinate := fun d =>
    ((Wire.fieldOf d,⟨Wire.ticket d,(mem_satisfying (paid l) d.val).mp d.property⟩),LatePoint.lanes d 3)
  have he : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    exact Wire.fields_inj (congrArg (fun p => p.1.1) h)
      (congrArg (fun p => p.1.2.val) h) (congrArg Prod.snd h)
  have h := Fintype.card_le_of_injective enc he
  simp only [Fintype.card_coe,Fintype.card_prod,LatePoint.Coordinate,Fintype.card_fin,card_E2] at h
  exact h.trans (by cases l <;> decide)

def passing (l : Layer) := 33*2^51*l.threshold + 4440
abbrev Active := Log → ByteArray → Prop
def always : Active := fun _ _ => True
def counter (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) :=
  boundedCount test (fun _ _ => h) n L

variable {α : Type}

theorem tail (G : OProg α) (test : Active) (h : Digest → Prop) (n a : Nat)
    (step : 33*n*(satisfying h).card ≤ 32*a*2^256) :
    prob (fun _ L => a+4440 < counter test h n L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  refine prob_boundedCount_gt_le test (fun _ _ => h) n a _ ((satisfying h).card / (2 : ℝ≥0)^256)
    (fun _ _ _ => le_rfl) ?_ le_rfl G
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast step

theorem paid_tail (l : Layer) (G : OProg α) :
    prob (fun _ L => passing l < counter always (paid l) logCap L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  apply tail
  exact (Nat.mul_le_mul_left _ (paid_card l)).trans (by cases l <;> decide +kernel)

def layers : Finset Layer := {.first,.middle,.last}
theorem layer_mem (l : Layer) : l ∈ layers := by cases l <;> decide


def Bad (L : Log) := ∃ l ∈ layers, passing l < counter always (paid l) logCap L

theorem not_bad_nil : ¬Bad [] := by
  rintro ⟨l,_,h⟩
  simp [counter,boundedCount_nil] at h

theorem bad_mono {L R : Log} (h : Bad L) : Bad (L ++ R) := by
  obtain ⟨l,hl,h⟩ := h
  exact ⟨l,hl,h.trans_le (boundedCount_mono _ _ _)⟩

theorem prob_bad_le (G : OProg α) :
    prob (fun _ L => Bad L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 150 := by
  unfold Bad
  refine (prob_exists_le layers _ G []).trans ?_
  apply (sum_le_sum (fun l _ => paid_tail l G)).trans
  rw [sum_const,nsmul_eq_mul,show layers.card = 3 by decide,← NNReal.coe_le_coe]
  push_cast
  norm_num

end
end Packed674.Late

end ScopePackedLateBad

section ScopePackedLatePrice


namespace Packed674.Late
open RecursionFast Finset Layer Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def band (l : Layer) :=
  (range (2*l.count)).filter fun i => 0 < i ∧ i.log2 ≤ l.height ∧ l.width i < 31

theorem band_mem {l : Layer} {i : Nat} (hi : 0 < i) (top : i < 2*l.count) (short : l.width i < 31) :
    i ∈ band l := by
  refine mem_filter.mpr ⟨mem_range.mpr top,hi,?_,short⟩
  have p := ((Nat.log2_eq_iff hi.ne').mp rfl).1
  by_contra! h
  have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (show l.height+1 ≤ i.log2 by omega)
  have hc : 2*l.count ≤ 2^(l.height+1) := by cases l <;> decide
  omega


-- Charging every passing ground request covers raw queries between continuation
-- answers. Even the shortest label supports this entire pool.
def load (l : Layer) (_ : Nat) := passing l

def minBit : Layer → Nat
  | .first => 229
  | .middle => 230
  | .last => 232

theorem load_price {l : Layer} {i : Nat} (_hi : i ∈ band l) :
    load l i.log2 * 2^139 ≤ 312 * 2^(mchgBitWidth (l.width i)) := by
  have hbit : minBit l ≤ mchgBitWidth (l.width i) := by
    unfold width; dsimp only; split
    · cases l <;> decide
    · have htab : (List.range 26).all (fun r => decide (minBit l ≤ mchgBitWidth (widthByRem l.idx r))) = true := by
        cases l <;> decide
      have hr : l.height - i.log2 < 26 := by cases l <;> simp [height] <;> omega
      exact of_decide_eq_true (List.all_eq_true.mp htab _ (List.mem_range.mpr hr))
  have h : passing l * 2^139 ≤ 312 * 2^(minBit l) := by cases l <;> decide +kernel
  exact h.trans (Nat.mul_le_mul_left 312 (Nat.pow_le_pow_right (by decide) hbit))

theorem fiber_price {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    (satisfying fun a => trimMchg (l.width i) a ∈ s).card * 2^139 ≤ 312 * 2^256 := by
  have hw : l.width i ≤ 32 ∧ mchgBitWidth (l.width i) ≤ 256 := by
    have : l.width i < 23 ∨ l.width i = 31 ∨ l.width i = 32 := by
      unfold width widthByRem; dsimp only; split_ifs <;> omega
    unfold mchgBitWidth; split_ifs <;> omega
  have h := card_filter_mem_le (trimMchg (l.width i)) s _ (card_trimMchg_any_fiber hw.1)
  have he : mchgBitWidth (l.width i) + mchgDropBits (l.width i) = 256 := by
    unfold mchgDropBits; omega
  apply (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ bound))).trans
  rw [Nat.mul_right_comm]
  apply (Nat.mul_le_mul_right _ (load_price hi)).trans
  rw [Nat.mul_assoc,←pow_add,he]

theorem fiber_rate {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    ((satisfying fun a => trimMchg (l.width i) a ∈ s).card : ℝ≥0) ≤
      (312 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast fiber_price hi s bound

end
end Packed674.Late

end ScopePackedLatePrice
