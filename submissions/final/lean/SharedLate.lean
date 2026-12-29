import JointBinding
import JointDraw
import PackedBundle0359

section ScopePackedLateBad

namespace Packed674.JointLate
open RecursionFast Lvm Lvm6.Balanced Finset Layer LeanVM.Parameters Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def paidLimit (l : Layer) := Columns14.Trial.ticket l

def paid (l : Layer) (d : Digest) := Wire.ticket d < (paidLimit l)

theorem paid_card (l : Layer) : (satisfying (paid l)).card ≤ 2^192 * (paidLimit l) := by
  let enc : ↥(satisfying (paid l)) → (E2 × Fin (paidLimit l)) × LatePoint.Coordinate := fun d =>
    ((Wire.fieldOf d,⟨Wire.ticket d,(mem_satisfying (paid l) d.val).mp d.property⟩),LatePoint.lanes d 3)
  have he : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    exact Wire.fields_inj (congrArg (fun p => p.1.1) h)
      (congrArg (fun p => p.1.2.val) h) (congrArg Prod.snd h)
  have h := Fintype.card_le_of_injective enc he
  simp only [Fintype.card_coe,Fintype.card_prod,LatePoint.Coordinate,Fintype.card_fin,card_E2] at h
  exact h.trans (by cases l <;> decide)

def passing (l : Layer) := 33*2^51*(paidLimit l) + 4440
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
end Packed674.JointLate

end ScopePackedLateBad

section ScopePackedLatePrice

namespace Packed674.JointLate
open RecursionFast Finset Layer Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def band (l : Layer) :=
  (range (2*(Columns14.Trial.sites l))).filter fun i => 0 < i ∧ i.log2 ≤ (Columns14.Trial.depth l) ∧ Columns14.Trial.width l i < 31

theorem band_mem {l : Layer} {i : Nat} (hi : 0 < i) (top : i < 2*(Columns14.Trial.sites l)) (short : Columns14.Trial.width l i < 31) :
    i ∈ band l := by
  refine mem_filter.mpr ⟨mem_range.mpr top,hi,?_,short⟩
  have p := ((Nat.log2_eq_iff hi.ne').mp rfl).1
  by_contra! h
  have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (show (Columns14.Trial.depth l)+1 ≤ i.log2 by omega)
  have hc : 2*(Columns14.Trial.sites l) ≤ 2^((Columns14.Trial.depth l)+1) := by cases l <;> decide
  omega

-- Charging every passing ground request covers raw queries between continuation
-- answers. Even the shortest label supports this entire pool.
def load (l : Layer) (_ : Nat) := passing l

theorem load_price {l : Layer} {i : Nat} (hi : i ∈ band l) :
    load l i.log2 * 2^139 ≤
      BitLabels.retroShare l.idx (Columns14.Trial.depth l - i.log2) *
        2^(mchgBitWidth (Columns14.Trial.width l i)) := by
  have hmem := (mem_filter.mp hi).2
  have hlt : Columns14.Trial.width l i < 31 := hmem.2.2
  have hpos : i.log2 ≠ 0 := by
    intro h0
    simp [Columns14.Trial.width, h0] at hlt
  have hdef : Columns14.Trial.width l i = BitGrade.grade l.idx (Columns14.Trial.depth l - i.log2) := by
    unfold Columns14.Trial.width
    dsimp only
    rw [ite_eq_right hpos]
  rw [hdef] at hlt ⊢
  have hr : Columns14.Trial.depth l - i.log2 < 16 := by
    by_contra! hge
    simp [BitGrade.grade, not_lt.mpr hge] at hlt
  have all : ∀ r : Fin 16, BitGrade.grade l.idx r.val < 31 →
      passing l * 2^139 ≤ BitLabels.retroShare l.idx r.val * 2^(mchgBitWidth (BitGrade.grade l.idx r.val)) := by
    cases l <;> decide +kernel
  exact all ⟨Columns14.Trial.depth l - i.log2, hr⟩ hlt

theorem fiber_price {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    (satisfying fun a => trimMchg (Columns14.Trial.width l i) a ∈ s).card * 2^139 ≤
      BitLabels.retroShare l.idx (Columns14.Trial.depth l - i.log2) * 2^256 := by
  obtain ⟨hw,_,hiw⟩ := BitGrade.limits (Columns14.Trial.width_ok l i)
  have h := card_filter_mem_le (trimMchg (Columns14.Trial.width l i)) s _ (card_trimMchg_any_fiber hw)
  have he : mchgBitWidth (Columns14.Trial.width l i) + mchgDropBits (Columns14.Trial.width l i) = 256 := by
    unfold mchgDropBits
    omega
  apply (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ bound))).trans
  rw [Nat.mul_right_comm]
  apply (Nat.mul_le_mul_right _ (load_price hi)).trans
  rw [Nat.mul_assoc,←pow_add,he]

theorem fiber_rate {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    ((satisfying fun a => trimMchg (Columns14.Trial.width l i) a ∈ s).card : ℝ≥0) ≤
      ((BitLabels.retroShare l.idx (Columns14.Trial.depth l - i.log2) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast fiber_price hi s bound

end
end Packed674.JointLate

end ScopePackedLatePrice
section ScopePackedLatePool

namespace Packed674.JointLate
open RecursionFast Lvm.Bip Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

abbrev Target := Log → Digest → Nat → Option Digest

def indices (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) : Finset Nat :=
  (range L.length).filter fun t =>
    match L[t]? with
    | some (q,a) => test (L.take t) q ∧ activeCount test (L.take t) < n ∧ h a
    | none => false

variable {L : Log} {i n : Nat} {test : Active} {h : Digest → Prop}

theorem mem_indices (hi : i < L.length) :
    i ∈ indices test h n L ↔ test (L.take i) L[i].1 ∧ activeCount test (L.take i) < n ∧ h L[i].2 := by
  simp [indices,hi]

theorem active_mono (test : Active) (L R : Log) :
    activeCount test L ≤ activeCount test (L ++ R) := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R e ih => rw [←List.append_assoc,activeCount_snoc]; omega

theorem active_lt (hi : i < L.length) (ht : test (L.take i) L[i].1) :
    activeCount test (L.take i) < activeCount test L := by
  have hm := active_mono test (L.take i ++ [L[i]]) (L.drop (i+1))
  rw [←List.take_succ_eq_append_getElem hi,List.take_append_drop] at hm
  rw [List.take_succ_eq_append_getElem hi,← Prod.eta (p := L[i]),activeCount_snoc,ite_eq_left ht] at hm
  exact hm

theorem ordinary_mem (cap : L.length ≤ logCap) (hi : i < L.length) (ha : h L[i].2) :
    i ∈ indices always h logCap L := by
  refine (mem_indices hi).mpr ⟨trivial,?_,ha⟩
  apply lt_of_lt_of_le (active_lt hi (show always (L.take i) L[i].1 from trivial))
  exact (card_filter_le _ _).trans ((card_range _).le.trans cap)

def charges (l : Layer) (L : Log) := indices always (paid l) logCap L

/-- Recover the committed root from the shared seed query for each layer. -/
def chargedRoot (k : Fin 3) (t : Log) : Digest :=
  let q := queryAt (drawPast k t) (![2,167,219] k)
  win q (q.size-40)

def obligation (k : Fin 3) (target : Target) (L : Log) (i j : Nat) : Option Digest :=
  if hj : j < L.length then
    let root := chargedRoot k (history L L[j].1)
    target (frozenPrefix L root) root i
  else none

def pool (k : Fin 3) (target : Target) (L : Log) (i : Nat) : Finset Digest :=
  if Bad L then ∅ else
    (charges (tree k) L).biUnion fun j => (obligation k target L i j).toFinset

variable {l : Layer} {k : Fin 3} {target : Target}

theorem charge_bound (safe : ¬Bad L) (l : Layer) :
    (charges l L).card ≤ passing l :=
  le_of_not_gt fun h => safe ⟨l,layer_mem l,h⟩

theorem pool_bound (target : Target) (hi : i ∈ band (tree k)) :
    (pool k target L i).card ≤ load (tree k) i.log2 := by
  unfold pool
  split
  next => simp
  next safe =>
    refine card_biUnion_le.trans (le_trans ?_ (charge_bound safe (tree k)))
    have one (j : Nat) : (obligation k target L i j).toFinset.card ≤ 1 := by
      cases obligation k target L i j <;> simp
    simpa using sum_le_sum (s := charges (tree k) L) (fun j _ => one j)

open Lvm.Bip Multiproof.TruncatedMerkle
open scoped NNReal
theorem pool_rate (target : Target) (hi : i ∈ band (tree k)) :
    ((satisfying fun a => trimMchg (Columns14.Trial.width (tree k) i) a ∈ pool k target L i).card : ℝ≥0) ≤
      ((BitLabels.retroShare (tree k).idx (Columns14.Trial.depth (tree k) - i.log2) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
  fiber_rate hi _ (pool_bound target hi)

end
end Packed674.JointLate

end ScopePackedLatePool

section ScopePackedRetro

namespace Packed674.JointBinding
open JointLedger
open RecursionFast Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

inductive Linked (l : Layer) (root : Digest) (L : Log) : Nat → Digest → Prop
  | top : Linked l root L 1 root
  | left {i a b h} : (Columns14.Trial.pair l i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i) a
  | right {i a b h} : (Columns14.Trial.pair l i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i+1) b

def canonical (l : Layer) (pre : Log) (root : Digest) (i : Nat) : Option Digest :=
  if h : ∃ d, Linked l root pre i d then some (trimMchg (Columns14.Trial.width l i) h.choose) else none

def charge (L : Log) (q : ByteArray) : Finset Digest :=
  match classify q with
  | some (_,t,d,j,w) =>
    if h : t < 3 ∧ w < 31 then
      let k : Fin 3 := ⟨t,h.1⟩
      let i := 2^d+j
      if i ∈ Packed674.JointLate.band (tree k) then
        satisfying fun a => trimMchg (Columns14.Trial.width (tree k) i) a ∈ Packed674.JointLate.pool k (canonical (tree k)) L i
      else ∅
    else ∅
  | none => ∅

def retro (L : Log) : Prop :=
  ∃ t, ∃ h : t < L.length, 0 < t ∧ L[t].2 ∈ charge (L.take t) L[t].1

variable {L pre tail : Log} {q : ByteArray} {a : Digest}

theorem retro_of_charge (eq : L = (pre ++ [(q,a)]) ++ tail) (ne : pre ≠ [])
    (mem : a ∈ charge pre q) : retro L := by
  subst L
  have ht : pre.length < (pre ++ [(q,a)]).length := by simp
  refine ⟨pre.length,by simp,List.length_pos_iff.mpr ne,?_⟩
  rwa [List.take_append_of_le_length ht.le,List.getElem_append_left ht,
    List.take_left,List.getElem_concat_length rfl]

theorem retro_last (safe : ¬retro L) (bad : retro (L ++ [(q,a)])) : a ∈ charge L q := by
  obtain ⟨t,ht,pos,mem⟩ := bad
  have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
  by_cases lt : t < L.length
  · rw [List.take_append_of_le_length lt.le,List.getElem_append_left lt] at mem
    exact (safe ⟨t,lt,pos,mem⟩).elim
  have : t = L.length := by omega
  subst t
  rwa [List.take_left,List.getElem_concat_length rfl] at mem

theorem retro_bound (safe : ¬retro L) :
    ((satisfying fun a => retro (L ++ [(q,a)])).card : ℝ≥0) ≤ ((charge L q).card : ℝ≥0) := by
  exact Nat.cast_le.mpr (card_le_card fun a ha => retro_last safe ((mem_satisfying _ a).mp ha))

end
end Packed674.JointBinding

end ScopePackedRetro

section ScopePackedRetroLaw

namespace Packed674.JointBinding
open JointLedger
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

theorem retro_law : JointLedger.RetroLaw retro where
  empty := by rintro ⟨t,h,_⟩; simp at h
  first := by
    rintro q a ⟨t,h,pos,_⟩
    simp only [List.length_singleton] at h
    omega
  step := by
    intro L q _ _ _ safe _
    refine (retro_bound safe).trans ?_
    unfold charge JointLedger.retroUnits
    cases he : classify q with
    | none => simp
    | some info =>
      obtain ⟨b,t,d,j,w⟩ := info
      simp only
      split
      next h =>
        rw [ite_eq_left h.2]
        split
        next hi =>
          have hlog : (2^d + j).log2 = d := by
            have hj := (classify_bounds he).2.2.1
            exact (Nat.log2_eq_iff (by positivity)).mpr ⟨Nat.le_add_right _ _, by rw [Nat.pow_succ]; omega⟩
          have hidx : (tree ⟨t,h.1⟩).idx = t := by
            match t, h.1 with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          have hdep : Columns14.Trial.depth (tree ⟨t,h.1⟩) = height t := by
            match t, h.1 with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          have hr := Packed674.JointLate.pool_rate (L := L) (JointBinding.canonical (tree ⟨t,h.1⟩)) hi
          rw [hlog, hidx, hdep] at hr
          exact hr
        next => simp
      next => simp

end
end Packed674.JointBinding

end ScopePackedRetroLaw



namespace Packed674.Columns14.Trial
open RecursionFast JointBinding JointLedger Machine
open scoped NNReal Classical
noncomputable section

theorem depth_eq (l : Layer) : depth l = height l.idx := by cases l <;> decide

theorem label_eq (l : Layer) (i : Nat) :
    width l i = bytes l.idx i.log2 := by
  cases l <;> simp [width,bytes,Layer.idx,depth,height] <;> repeat' first | rfl | split | omega

theorem allowance_eq (l : Layer) : allowance l = baseAllow l.idx := by cases l <;> decide

theorem count_eq (l : Layer) : queries l = drawsOf l.idx := by cases l <;> decide

theorem charge_le (l : Layer) (L : Log) :
    charge l (truncHitWeight l.idx L) ≤ treeExcess l.idx L := by
  unfold charge multiplier treeExcess
  rw [allowance_eq,count_eq]
  refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) zero_le
  rw [show ((((baseAllow l.idx + truncHitWeight l.idx L : Nat) : ℝ≥0) / (baseAllow l.idx : ℝ≥0)) ^ drawsOf l.idx) =
      bankMult l.idx (truncHitWeight l.idx L) from rfl, bankMult_eq_bankMultR]
  exact bankMultR_mono l.idx (truncHitWeight_le_smoothWeight l.idx L)

def drawSet (l : Layer) (L : Log) (S : Finset Nat) :=
  if S.card ≤ allowance l + truncHitWeight l.idx L then S else ∅

theorem drawSet_bound (l : Layer) (L : Log) (S : Finset Nat) :
    (drawSet l L S).card ≤ allowance l + truncHitWeight l.idx L := by
  unfold drawSet
  split <;> [assumption; simp]

def pricedDraw (l : Layer) (L : Log) (S : Finset Nat) : Test :=
  drawTest l _ _ (drawSet_bound l L S)

theorem pricedDraw_excess (l : Layer) (L : Log) (S : Finset Nat) :
    (pricedDraw l L S).excess ≤ logExcess L := by
  unfold pricedDraw drawTest
  dsimp only
  exact (charge_le l L).trans (treeExcess_le_logExcess (by cases l <;> decide) L)

theorem pricedDraw_live {l : Layer} {L pre tail : Log} {S : Finset Nat}
    {out : List Nat} {last state a : Digest} {q nonce : ByteArray}
    (size : S.card ≤ allowance l + truncHitWeight l.idx L)
    (clean : ¬ Lvm.FS.FullBad ((pre ++ [(q,a)]) ++ tail))
    (hq : q = Lvm.digestBytes state ++ nonce)
    (h : (trialDraw l state nonce).runLog ((pre ++ [(q,a)]) ++ tail) = some (some (out,last))) :
    Future.run ((pricedDraw l L S).run a) tail = .done (decide (Future.inside S out)) := by
  change Future.run (drawFuture l (drawSet l L S) a) tail = _
  rw [drawSet,ite_eq_left size]
  exact draw_run S clean hq h

end
end Packed674.Columns14.Trial
