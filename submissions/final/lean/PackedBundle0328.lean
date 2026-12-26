import PackedPairCharge
import PackedDigits
import PackedExtBasis
import PackedBundle0318
import PackedRisk
import Batteries.Tactic.OpenPrivate

section ScopePackedCredit


namespace Packed674.Wire
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext LeanVM.Parameters Finset Packed674.Machine
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024

-- After the first digest is known, reserve the exact fraction of
-- second digests that would complete a bad pair.
def credit (S : Finset (Digest × Digest)) (a : Digest) : ℝ≥0 :=
  (∑ b : Digest, if (a,b) ∈ S then (1 : ℝ≥0) else 0) / 2^256

theorem credit_total (S : Finset (Digest × Digest)) :
    ∑ a : Digest, credit S a = (S.card : ℝ≥0) / 2^256 := by
  let f := fun p : Digest × Digest => if p ∈ S then (1 : ℝ≥0) else 0
  unfold credit
  rw [← sum_div]
  have e := Fintype.sum_prod_type f
  change (∑ a : Digest, ∑ b : Digest, f (a,b)) / _ = _
  rw [← e]
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]

theorem credit_nn (n : Nat) (h : n * 2^139 ≤ 1895 * 2^512) :
    (n : ℝ≥0) / 2^256 ≤ ε4_nn * 2^256 := by
  have hn : (n : ℝ) * 2^139 ≤ 1895 * 2^512 := by exact_mod_cast h
  rw [← NNReal.coe_le_coe]
  unfold ε4_nn
  push_cast
  norm_num [epsIBNum4_120]
  linarith

theorem first_charge (price : Nat) (bad : Finset (E2 × E2))
    (h : bad.card ≤ price * 2^128) :
    ∑ a : Digest, credit (pairCharge price bad) a ≤ ε4_nn * 2^256 := by
  rw [credit_total]
  exact credit_nn _ (pair_budget price bad h)

theorem second_charge (S : Finset (Digest × Digest)) (a : Digest) :
    (∑ b : Digest, if (a,b) ∈ S then (1 : ℝ≥0) else 0) = credit S a * 2^256 := by
  rw [credit,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]

theorem charge_step (f : Log → ℝ≥0) (L : Log) (q : ByteArray)
    (prior next : Digest → ℝ≥0)
    (rise : ∀ a, clean f (L ++ [(q,a)]) + prior a ≤ f L + next a)
    (cost : ∑ a, next a ≤ (∑ a, prior a) + (if Quiet L q then ε4_nn else 0) * 2^256) :
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then ε4_nn else 0) * 2^256 := by
  have hs := sum_le_sum (s := univ) (fun a _ => rise a)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,fintype_card_digest,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ (f L)] at hs
  rw [add_mul]
  exact le_of_add_le_add_right ((hs.trans (add_le_add le_rfl cost)).trans
    (by rw [add_comm (∑ a, prior a),← add_assoc]))

end
end Packed674.Wire

end ScopePackedCredit

section ScopePackedBucket


namespace Packed674.Layer
open RecursionFast Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

def bucket (l : Layer) := (2^40 + l.count - 1)/l.count

def digits (l : Layer) (S : Finset Nat) :=
  univ.filter fun k : Fin (2^40) => k.val * l.count / 2^40 ∈ S

theorem digits_card (l : Layer) (S : Finset Nat) : (l.digits S).card ≤ S.card * l.bucket := by
  have pos : 0 < l.bucket := by cases l <;> decide
  let f : ↥(l.digits S) → ↥S × Fin l.bucket := fun x =>
    (⟨x.val.val * l.count / 2^40,(mem_filter.mp x.property).2⟩,
      ⟨x.val.val % l.bucket,Nat.mod_lt _ pos⟩)
  have inj : Function.Injective f := by
    intro x y he
    have same := congrArg (fun p => p.1.val) he
    have low := congrArg (fun p => p.2.val) he
    simp only [f] at same low
    apply Subtype.ext
    apply Fin.ext
    generalize x.val.val = a at same low ⊢
    generalize y.val.val = b at same low ⊢
    cases l <;> norm_num [bucket,count] at same low <;> omega
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj

def block (l : Layer) (S : Finset Nat) (n : Nat) :=
  univ.filter fun d : Digest => ∀ j < n, digit40 ⟨d.toArray⟩ j * l.count / 2^40 ∈ S

def digitAt (b : ByteArray) (j : Nat) : Fin (2^40) := ⟨digit40 b j,Nat.mod_lt _ (by decide)⟩

theorem block_card (l : Layer) (S : Finset Nat) (n : Nat) (fit : 5*n ≤ 32) :
    (l.block S n).card ≤ (S.card*l.bucket)^n * 256^(32-5*n) := by
  let f : ↥(l.block S n) → (Fin n → ↥(l.digits S)) × (Fin (32-5*n) → Fin 256) := fun d =>
    (fun j => ⟨digitAt ⟨d.val.toArray⟩ j.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp d.property).2 _ j.isLt⟩⟩,
      fun j => (d.val[5*n+j.val]'(by omega)).toFin)
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Vector.ext
    intro k hk
    by_cases small : k < 5*n
    · have eq : ∀ j < n, digit40 ⟨x.val.toArray⟩ j = digit40 ⟨y.val.toArray⟩ j :=
        fun j hj => congrArg (fun p => (p.1 ⟨j,hj⟩).val.val) he
      have hw := digits_inj eq k small
      rw [getElem!_pos _ _ (by simpa [ByteArray.size] using hk),getElem!_pos _ _ (by simpa [ByteArray.size] using hk)] at hw
      exact hw
    · have hw := congrArg (fun p => p.2 ⟨k-5*n,by omega⟩) he
      apply UInt8.toFin_inj.mp
      simpa only [f,Nat.add_sub_of_le (Nat.le_of_not_gt small)] using hw
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (digits_card l S) n))

end
end Packed674.Layer

end ScopePackedBucket

section ScopePackedExtTransform


-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir
open Samples (degree width)
open Decoder (destination)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def bits (l : Fin 3) : Nat := if l = 0 then 15 else if l = 1 then 11 else 7
def dim (l : Fin 3) := 2^bits l
def buffer (l : Fin 3) := 2^33+2^28+l.val*2^20
def slot (l : Fin 3) (k : Nat) := buffer l+k*dim l
def HasTable (M : Mem) := ∀ v < 16, ∀ i < 16,
  rdK M (tableBase+16*v+i) = (wRow Lvm6.Subfield32.point 16 v).getD i 0

theorem limits (l : Fin 3) :
    bits l ≤ 16 ∧ dim l ≤ degree l+1 ∧ degree l+1 < 2^64 ∧
    regs ≤ destination l 0 ∧ destination l (width l) ≤ tableBase ∧
    tableBase+256 ≤ buffer l ∧ slot l (width l) < XB.mem6B := by
  fin_cases l <;> decide

theorem slot_mono (l : Fin 3) {i j : Nat} (h : i ≤ j) :
    slot l i ≤ slot l j := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem slot_step (l : Fin 3) (k : Nat) : slot l (k+1) = slot l k + dim l := by
  unfold slot; rw [Nat.succ_mul,Nat.add_assoc]

def convert (l : Fin 3) (k : Nat) : XIR :=
  .seq (grid (destination l k) (degree l+1) (slot l k) (dim l))
    (butterfly (bits l) tableBase (slot l k))

def conversionCost (l : Fin 3) :=
  31+dim l*(1902+24*(degree l+1))+bits l*(291*2^(bits l-1)+23)

theorem convert_static (l : Fin 3) (k : Nat) :
    WF (convert l k) ∧ NoLoopT (convert l k) ∧ hasOut (convert l k) = false ∧
    sizeIR (convert l k) = 2064 ∧ (∀ t, cost (convert l k) t = conversionCost l) ∧
    ∀ z, 202 < z → ¬ Writes (convert l k) z := by
  obtain ⟨hl,hm,hn,_⟩ := limits l
  obtain ⟨aw,al,ao,az,ac,af⟩ := grid_static (destination l k) _ (slot l k) _ hn (hm.trans_lt hn)
  obtain ⟨hw,hh,ho,hz,hc,hf⟩ := butterfly_static _ tableBase (slot l k) hl
  refine ⟨⟨aw,hw⟩,⟨al,hh⟩,?_,?_,?_,?_⟩
  · simp [convert,hasOut,ao,ho]
  · rw [convert,sizeIR,az,hz]
  · intro t; rw [convert,cost,ac,hc,conversionCost]; omega
  · intro z h; exact not_or.mpr ⟨af z (by omega),hf z h⟩

theorem convert_sem (l : Fin 3) (k : Nat) (hk : k < width l)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hw : HasTable s.M) (P : K[X]) (hd : P.natDegree ≤ degree l)
    (hc : ∀ j ≤ degree l, rdK s.M (destination l k+j) = P.coeff j) :
    let t := semXIR I (convert l k) s
    Inv t.M ∧ (∀ i < dim l, rdK t.M (slot l k+i) =
      coeffsAt Lvm6.Subfield32.point 16 (bits l) 0 (fun j => P.eval (Lvm6.Subfield32.point j)) i) ∧
    (∀ z, regs ≤ z → (z < slot l k ∨ slot l (k+1) ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨hl,_,_,hp,hq,ht,he⟩ := limits l
  have ha := hp.trans (Decoder.dest_mono l (Nat.zero_le k))
  have hb := (Decoder.dest_mono l (Nat.succ_le_of_lt hk)).trans hq
  rw [Decoder.dest_step] at hb
  have hbase : buffer l ≤ slot l k := Nat.le_add_right _ _
  have bound := (slot_mono l (Nat.succ_le_of_lt hk)).trans_lt he
  rw [slot_step] at bound
  have lim : XB.mem6B < 2^64 := by decide
  let a := semXIR I (grid (destination l k) (degree l+1) (slot l k) (dim l)) s
  obtain ⟨hi,hy,hf⟩ := grid_sem (destination l k) (degree l+1) (slot l k) (dim l)
    I s hs ha (by omega) (by omega) (by omega) P (by omega) (fun j hj => hc j (by omega))
  have wa : HasTable a.M := by
    intro v hv i hi'
    have low : 189 < tableBase := by decide
    exact (congrArg wK (hf (tableBase+16*v+i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hu,ho,hg,hr⟩ := butterfly_sem (bits l) tableBase (slot l k) I a hi
    (Y := fun j => P.eval (Lvm6.Subfield32.point j)) hl (by decide) (by omega) bound.le size wa hy
  refine ⟨hu,ho,?_,hr.trans (hf 209 (by decide) (.inl (by have := (show 209 < tableBase by decide); omega)))⟩
  intro z hz' h
  rw [slot_step] at h
  exact (hg z hz' h).trans (hf z (by unfold regs at hz'; omega) h)

def transform (l : Fin 3) : Nat → XIR
  | 0 => table
  | k+1 => .seq (transform l k) (convert l k)

theorem transform_static (l : Fin 3) (k : Nat) :
    WF (transform l k) ∧ NoLoopT (transform l k) ∧ hasOut (transform l k) = false ∧
    sizeIR (transform l k) = 3040+2065*k ∧
    (∀ t, cost (transform l k) t = 57176+k*(conversionCost l+1)) ∧
    ∀ z, 202 < z → ¬ Writes (transform l k) z := by
  induction k with
  | zero => simpa [transform] using table_static
  | succ k ih =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := ih
    obtain ⟨aw,al,ao,az,ac,af⟩ := convert_static l k
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
    · simp [transform,hasOut,ho,ao]
    · rw [transform,sizeIR,hz,az]; omega
    · intro t; rw [transform,cost,hc,ac,Nat.succ_mul]; omega
    · intro z hh; exact not_or.mpr ⟨hf z hh,af z hh⟩

open RowFold (rounds)
open Decoder (Recovered)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

def Normalized (l : Fin 3) (P : Nat → K[X]) (M : Mem) (k : Nat) :=
  ∀ i, i < k → ∀ hi : i < width l, ∀ j < dim l, rdK M (slot l i+j) =
    coeffsAt Lvm6.Subfield32.point 16 (bits l) 0 (fun z => (P i).eval (Lvm6.Subfield32.point z)) j

theorem transform_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (P : Nat → K[X]) (hd : ∀ a < width l, (P a).natDegree ≤ degree l)
    (h : Recovered l P s.M (width l)) (k : Nat) (hk : k ≤ width l) :
    let t := semXIR I (transform l k) s
    Inv t.M ∧ HasTable t.M ∧ Normalized l P t.M k ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (z < tableBase ∨ slot l k ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨_,_,_,hp,hq,ht,_⟩ := limits l
  induction k with
  | zero =>
    obtain ⟨hi,hw,hf,hr⟩ := table_sem I s hs hz
    refine ⟨hi,hw,fun _ hj => False.elim (by omega),hr,?_⟩
    intro z hz' ho
    simp [slot] at ho
    exact hf z hz' (by omega)
  | succ k ih =>
    let a := semXIR I (transform l k) s
    obtain ⟨hi,hw,he,hr,hf⟩ := ih (by omega)
    have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
    have low := hp.trans (Decoder.dest_mono l (Nat.zero_le k))
    have high := (Decoder.dest_mono l hk).trans hq
    rw [Decoder.dest_step] at high
    have coeff (j : Nat) (hj : j ≤ degree l) :
        rdK a.M (destination l k+j) = (P k).coeff j :=
      (congrArg wK (hf (destination l k+j) (by omega) (.inl (by omega)))).trans (h k hk hk j hj)
    have deg : (P k).natDegree ≤ degree l :=
      hd k hk
    obtain ⟨hu,ho,hg,hx⟩ := convert_sem l k hk I a hi size hw _ deg coeff
    have hb : buffer l ≤ slot l k := Nat.le_add_right _ _
    rw [transform,semXIR_seq]
    refine ⟨hu,?_,?_,hx.trans hr,?_⟩
    · intro v hv i hi'
      have hl : regs ≤ tableBase := by decide
      exact (congrArg wK (hg (tableBase+16*v+i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
    · intro i hik hi' j hj
      by_cases eq : i = k
      · subst i; exact ho j hj
      · have prior := slot_mono l (show i+1 ≤ k by omega)
        rw [slot_step] at prior
        have lo : regs ≤ buffer l := by fin_cases l <;> decide
        have hl : buffer l ≤ slot l i := Nat.le_add_right _ _
        exact (congrArg wK (hg (slot l i+j) (by omega) (.inl (by omega)))).trans
          (he i (by omega) hi' j hj)
    · intro z hz' h'
      have hstep : slot l k ≤ slot l (k+1) := slot_mono l (Nat.le_succ k)
      exact (hg z hz' (by omega)).trans (hf z hz' (by omega))

end Lvm6.Balanced.Basis

end ScopePackedExtTransform

section ScopePackedDrift





open private Lvm6.UnifiedPot.isNode4_parent_of_ne_seed from Lvm6UnifiedPot

namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024

-- Pay the initial risk only once, on the very first query. Subsequent
-- domain reveals are martingale steps, including adaptive selections.
def withDomain (risk f : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  f L + if L = [] then 0 else risk L

theorem quiet_first (q : ByteArray) : Quiet [] q := by
  intro a I h
  rcases Lvm6.UnifiedPot.isNode4_parent_of_ne_seed h with ⟨i,hi,_⟩ | ⟨i,hi,_⟩ <;> cases hi

theorem initial_fits : risk [] ≤ ε4_nn := by
  refine risk_initial.trans ?_
  rw [← NNReal.coe_le_coe]
  unfold ε4_nn
  norm_num [Inner4Ary.epsIBNum4_120]

structure RemainingLaw (risk f : Log → ℝ≥0) : Prop where
  empty : f [] = 0
  first : ∀ q, ∑ a : Digest, clean f [(q,a)] ≤ (ε4_nn - risk []) * 2^256
  step : ∀ L q, L ≠ [] → L.length < logCap → ¬ FullBad L → f L + risk L < 1 →
    q ∉ L.map Prod.fst →
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then ε4_nn else 0) * 2^256

theorem domain_law_aux (risk : Log → ℝ≥0) (initial_fits : risk [] ≤ ε4_nn)
    (risk_step : ∀ L q, q ∉ L.map Prod.fst → (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, risk (L ++ [(q,d)]) = risk L)
    {f : Log → ℝ≥0} (h : RemainingLaw risk f) : TerminalLaw (withDomain risk f) where
  empty := by simp [withDomain,h.empty]
  step := by
    intro L q hl hb hs hf
    have hr : ∑ d : Digest, risk (L ++ [(q,d)]) = risk L * 2^256 := by
      rw [← risk_step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    apply le_trans (b := ∑ d : Digest, (clean f (L ++ [(q,d)]) + risk (L ++ [(q,d)])))
    · apply Finset.sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [withDomain]
    rw [Finset.sum_add_distrib,hr]
    by_cases hn : L = []
    · subst L
      simp only [List.nil_append,withDomain,h.empty,ite_true,quiet_first,zero_add]
      exact (add_le_add (h.first q) (le_refl _)).trans (by rw [← add_mul,tsub_add_cancel_of_le initial_fits])
    · unfold withDomain at hs ⊢
      rw [ite_eq_right hn] at hs ⊢
      have hbnd := h.step L q hn hl hb
      specialize hbnd hs hf
      apply le_trans (add_le_add hbnd (le_refl (risk L * 2^256)))
      rw [← add_mul,add_right_comm]

theorem domain_law {f : Log → ℝ≥0} (h : RemainingLaw risk f) : TerminalLaw (withDomain risk f) :=
  domain_law_aux risk initial_fits risk_step h

theorem certificate_with_domain (loadRows : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR (loadRows 2) + sizeIR finish ≤ 753292)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost (loadRows 2) t + cost finish t ≤
      272981392768776 + 309*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, RemainingLaw risk (pot vk))
    (extract : ∀ vk, TerminalExtraction (indexed loadRows finish) (withDomain risk (pot vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed loadRows finish)) := by
  exact certificate_of_indexed loadRows finish hi hf ho hout hz hc
    (fun vk => withDomain risk (pot vk)) (fun vk => domain_law (law vk)) extract

end
end Packed674.Machine

end ScopePackedDrift

section ScopePackedDrawHead


namespace Packed674.Layer
open RecursionFast Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

def firstBytes (d : Digest) :=
  let b := ByteArray.mk d.toArray
  b.extract 0 16 ++ b.extract 24 32

def firstBlock (l : Layer) (S : Finset Nat) :=
  univ.filter fun d : Digest => Wire.ticket d < l.threshold ∧
    ∀ j < 4, digit40 (firstBytes d) j * l.count / 2^40 ∈ S

theorem first_get (d : Digest) (i : Nat) (hi : i < 16) :
    (firstBytes d)[i]! = d[i]'(by omega) := by
  let b := ByteArray.mk d.toArray
  have hb : b.size = 32 := d.size_toArray
  have len : (b.extract 0 16).size = 16 := by rw [ByteArray.size_extract,hb]; decide
  change (b.extract 0 16 ++ b.extract 24 32)[i]! = _
  rw [getElem!_pos _ _ (by rw [ByteArray.size_append,len]; omega),
    ByteArray.getElem_append_left (by omega),ByteArray.getElem_extract]
  simp only [Nat.zero_add]
  rfl

theorem first_tail (d : Digest) (i : Nat) (lo : 24 ≤ i) (hi : i < 28) :
    (firstBytes d)[i-8]! = d[i]'(by omega) := by
  let b := ByteArray.mk d.toArray
  have hb : b.size = 32 := d.size_toArray
  have len : (b.extract 0 16).size = 16 := by rw [ByteArray.size_extract,hb]; decide
  change (b.extract 0 16 ++ b.extract 24 32)[i-8]! = _
  rw [getElem!_pos _ _ (by rw [ByteArray.size_append,len,ByteArray.size_extract,hb]; omega),
    ByteArray.getElem_append_right (by omega),ByteArray.getElem_extract]
  simp only [len,show 24+(i-8-16) = i by omega]
  rfl

theorem first_card (l : Layer) (S : Finset Nat) :
    (l.firstBlock S).card ≤ (S.card*l.bucket)^4 * l.threshold * 256^4 := by
  let f : ↥(l.firstBlock S) → ((Fin 4 → ↥(l.digits S)) × Fin l.threshold) × (Fin 4 → Fin 256) :=
    fun d => ((fun j => ⟨digitAt (firstBytes d.val) j.val,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp d.property).2.2 _ j.isLt⟩⟩,
      ⟨Wire.ticket d.val,(mem_filter.mp d.property).2.1⟩),fun j => (d.val[28+j.val]'(by omega)).toFin)
  have inj : Function.Injective f := by
    intro x y he
    have eq : ∀ j < 4, digit40 (firstBytes x.val) j = digit40 (firstBytes y.val) j :=
      fun j hj => congrArg (fun p => (p.1.1 ⟨j,hj⟩).val.val) he
    have ticket : Wire.ticket x.val = Wire.ticket y.val := congrArg (fun p => p.1.2.val) he
    apply Subtype.ext
    apply Vector.ext
    intro k hk
    by_cases small : k < 16
    · simpa only [first_get _ _ small] using digits_inj eq k (by omega)
    by_cases fee : k < 24
    · have hw := little_inj _ _ 16 8 ticket (k-16) (by omega)
      rw [show 16+(k-16) = k by omega,getElem!_pos _ _ (by simpa [ByteArray.size] using hk),
        getElem!_pos _ _ (by simpa [ByteArray.size] using hk)] at hw
      exact hw
    by_cases tail : k < 28
    · simpa only [first_tail _ _ (by omega : 24 ≤ k) tail] using digits_inj eq (k-8) (by omega)
    have hw := congrArg (fun p => p.2 ⟨k-28,by omega⟩) he
    apply UInt8.toFin_inj.mp
    simpa only [f,show 28+(k-28) = k by omega] using hw
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (digits_card l S) 4)))

end
end Packed674.Layer

end ScopePackedDrawHead
