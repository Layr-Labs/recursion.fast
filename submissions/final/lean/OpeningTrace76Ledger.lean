import OpeningTrace76BankStep
import OpeningTrace76Prefix
section
section BroadPackedBundle0304
section ScopePackedJointCharge
namespace Packed674.Opening76Ledger
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS Opening76Bank Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ
def retroUnits (q : ByteArray) : Nat :=
  match classify q with
  | some (_,_,_,_,w) => if w < 31 then 295 else 0
  | none => 0
structure RetroLaw (retro : Log → Prop) : Prop where
  empty : ¬retro []
  first : ∀ q a, ¬retro [(q,a)]
  step : ∀ {L : Log} {q : ByteArray}, L.length < logCap → ¬FullBad L →
    ¬ragBadTop28 L → ¬retro L → q ∉ L.map Prod.fst →
    ((satisfying fun a => retro (L ++ [(q,a)])).card : ℝ≥0) ≤
      ((retroUnits q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256
def bindingCost (retro : Log → Prop) (L : Log) : ℝ≥0 :=
  if ragBadTop28 L ∨ retro L then 1 else PTop (ragMTop L) + bankMchg L
def topUnits (q : ByteArray) : Nat := if ragIsTopMchg q then 1024 else 0
def jointUnits (L : Log) (q : ByteArray) :=
  topUnits q + bankUnits L q + (if L = [] then 0 else retroUnits q)
theorem jointUnits_le (L : Log) (q : ByteArray) :
    jointUnits L q ≤ (if L = [] then 1026 else 1895) := by
  unfold jointUnits topUnits ragIsTopMchg bankUnits retroUnits
  cases h : classify q with
  | none => split_ifs <;> simp
  | some v =>
    obtain ⟨b,t,d,j,w⟩ := v
    simp only [show mchgTopBytes = 31 by decide,decide_eq_true_eq]
    split_ifs <;> omega
theorem jointUnits_none (L : Log) {q : ByteArray} (h : classify q = none) :
    jointUnits L q = 0 := by
  by_cases hL : L = [] <;> simp [jointUnits, topUnits, ragIsTopMchg, bankUnits, retroUnits, h, hL]
end
end Packed674.Opening76Ledger
end ScopePackedJointCharge
section ScopePackedJointChargeStep
namespace Packed674.Opening76Ledger
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS Opening76Bank Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ
theorem top_charge {L : Log} {q : ByteArray} (hl : L.length < logCap) (old : ¬ragBadTop28 L) :
    (∑ a : Digest, ((if ragBadTop28 (L ++ [(q,a)]) then 1 else 0 : ℝ≥0) +
      PTop (ragMTop (L ++ [(q,a)])))) ≤
      (PTop (ragMTop L) + (topUnits q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  let m := ragMTop L
  have bound : (satisfying fun a => ragBadTop28 (L ++ [(q,a)])).card ≤
      if ragIsTopMchg q then m * 2 ^ (8 * (32 - mchgTopBytes)) else 0 := by
    apply (ragCard_badTop28_snoc old).trans
    unfold ragIsTopMchg
    cases hm : classify q with
    | none => exact le_rfl
    | some v =>
      obtain ⟨b,t,d,j,w⟩ := v
      by_cases hw : w = mchgTopBytes ∧ 1 ≤ d
      · simp [hw,m]
      · simp [hw]
  rw [sum_add_distrib,sum_boole]
  simp only [ragMTop_snoc,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (add_le_add (Nat.cast_le.mpr bound) le_rfl)
  unfold topUnits
  cases h : ragIsTopMchg q with
  | false => simp [mul_comm]
  | true =>
    have step := PTop_step_real (m := m) ((ragMTop_le_length L).trans_lt hl)
    rw [← NNReal.coe_le_coe]
    simp only [ite_true]
    push_cast
    change _ + _ * (PTop (m + 1) : ℝ) ≤ ((PTop m : ℝ) + _) * _
    norm_num [show mchgTopBytes = 31 by decide,logCap] at step ⊢
    linarith only [step]
variable {retro : Log → Prop} {L : Log} {q : ByteArray}
attribute [local irreducible] bankMchg logExcess PTop
theorem retro_charge (hr : RetroLaw retro) (hl : L.length < logCap) (hb : ¬FullBad L)
    (ht : ¬ragBadTop28 L) (hn : ¬retro L) (hf : q ∉ L.map Prod.fst) :
    (∑ a : Digest, (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)) ≤
      (((if L = [] then 0 else retroUnits q : Nat) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  by_cases e : L = []
  · subst L; simp [hr.first]
  rw [sum_boole,ite_eq_right e]
  exact hr.step hl hb ht hn hf
theorem binding_step (hr : RetroLaw retro) (hl : L.length < logCap) (hb : ¬FullBad L)
    (hs : bindingCost retro L < 1) (hf : q ∉ L.map Prod.fst) :
    (∑ a : Digest, bindingCost retro (L ++ [(q,a)])) ≤
      (bindingCost retro L + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  have clean : ¬(ragBadTop28 L ∨ retro L) := by
    intro h; rw [bindingCost,ite_eq_left h] at hs; exact lt_irrefl _ hs
  obtain ⟨ht,hn⟩ := not_or.mp clean
  rw [bindingCost,ite_eq_right clean] at hs
  let top := fun X : Log => (if ragBadTop28 X then 1 else 0 : ℝ≥0) + PTop (ragMTop X)
  apply le_trans (b := ∑ a : Digest, (top (L ++ [(q,a)]) + bankMchg (L ++ [(q,a)]) +
    (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)))
  · apply sum_le_sum
    intro a _
    unfold bindingCost top
    split
    next bad =>
      rcases bad with bad|bad
      · rw [ite_eq_left bad]
        exact le_trans (le_trans le_self_add le_self_add) le_self_add
      · rw [ite_eq_left bad]
        exact le_add_self
    next good =>
      rw [ite_eq_right (not_or.mp good).1,ite_eq_right (not_or.mp good).2,zero_add,add_zero]
  rw [sum_add_distrib,sum_add_distrib]
  apply le_trans (add_le_add (add_le_add (top_charge hl ht) (bankMchg_step hl))
    (retro_charge hr hl hb ht hn hf))
  rw [bindingCost,ite_eq_right clean,jointUnits,Nat.cast_add,Nat.cast_add]
  generalize (2 : ℝ≥0)⁻¹ ^ 139 = u, (2 : ℝ≥0) ^ 256 = M
  exact le_of_eq (by ring)
theorem binding_step_release (hr : RetroLaw retro) (hl : L.length < logCap) (hb : ¬FullBad L)
    (hs : bindingCost retro L < 1) (hf : q ∉ L.map Prod.fst) (hm : classify q = none) :
    (∑ a : Digest, bindingCost retro (L ++ [(q,a)])) + logExcess L * 2^256 ≤
      bindingCost retro L * 2^256 := by
  have clean : ¬(ragBadTop28 L ∨ retro L) := by
    intro h; rw [bindingCost,ite_eq_left h] at hs; exact lt_irrefl _ hs
  obtain ⟨ht,hn⟩ := not_or.mp clean
  have htop0 : topUnits q = 0 := by simp [topUnits, ragIsTopMchg, hm]
  have hret0 : retroUnits q = 0 := by simp [retroUnits, hm]
  let top := fun X : Log => (if ragBadTop28 X then 1 else 0 : ℝ≥0) + PTop (ragMTop X)
  have h1 : ∑ a : Digest, bindingCost retro (L ++ [(q,a)]) ≤
      ∑ a : Digest, (top (L ++ [(q,a)]) + bankMchg (L ++ [(q,a)]) +
        (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)) := by
    refine sum_le_sum fun a _ => ?_
    unfold bindingCost top
    split
    next bad =>
      rcases bad with bad|bad
      · rw [ite_eq_left bad]; exact le_trans (le_trans le_self_add le_self_add) le_self_add
      · rw [ite_eq_left bad]; exact le_add_self
    next good =>
      rw [ite_eq_right (not_or.mp good).1,ite_eq_right (not_or.mp good).2,zero_add,add_zero]
  have hbank_rel : (∑ a : Digest, bankMchg (L ++ [(q,a)])) + logExcess L * 2^256 =
      bankMchg L * 2^256 := bankMchg_sum_release hl hm
  have htc := top_charge (q := q) hl ht
  rw [htop0, Nat.cast_zero, zero_mul, add_zero] at htc
  have hrc := retro_charge (L := L) (q := q) hr hl hb ht hn hf
  rw [hret0, ite_self, Nat.cast_zero, zero_mul, zero_mul] at hrc
  calc (∑ a : Digest, bindingCost retro (L ++ [(q,a)])) + logExcess L * 2^256
      ≤ (∑ a : Digest, top (L ++ [(q,a)]) + ∑ a : Digest, bankMchg (L ++ [(q,a)]) +
          ∑ a : Digest, (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)) + logExcess L * 2^256 := by
        rw [← sum_add_distrib, ← sum_add_distrib]; exact add_le_add h1 le_rfl
    _ ≤ (PTop (ragMTop L) * 2^256 + ∑ a : Digest, bankMchg (L ++ [(q,a)]) + 0) + logExcess L * 2^256 :=
        add_le_add (add_le_add (add_le_add htc le_rfl) hrc) le_rfl
    _ = PTop (ragMTop L) * 2^256 + ((∑ a : Digest, bankMchg (L ++ [(q,a)])) + logExcess L * 2^256) := by
        rw [add_zero, add_assoc]
    _ = (PTop (ragMTop L) + bankMchg L) * 2^256 := by rw [hbank_rel, add_mul]
    _ = bindingCost retro L * 2^256 := by rw [bindingCost, ite_eq_right clean]
end
end Packed674.Opening76Ledger
end ScopePackedJointChargeStep
end BroadPackedBundle0304
end
section
section ScopeRecoveredExceptions
namespace Packed674.Opening76Bank
open RecursionFast Lvm.Bip Lvm6.Params17BS Finset
open Trial.Entry.Opening Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}
theorem leaf_depth (l : Layer) (p : Nat) (hp : p < (sites l)) :
    ((leaf l) p).log2 = if p < (deep l) then (depth l) else (depth l)-1 := by
  have hpos := (leaf_range l p hp).1
  apply (Nat.log2_eq_iff (by cases l <;> simp [sites,Recovered.domains,Layer.idx] at hpos <;> omega)).mpr
  unfold leaf
  split <;> cases l <;> simp [deep,sites,depth,Recovered.domains,Layer.idx] at * <;> omega
theorem label_eq (l : Layer) (i : Nat) : bytes l.idx i.log2 = width l i := by
  have limits (t : Layer) : ∀ r : Fin (depth t),
      let bits := ((Recovered.grades true)[t.idx]!)[r.val]!
      Grade.code t.idx r.val = if bits = 248 then 31 else bits - 225 := by
    cases t <;> decide +kernel
  rw [bytes,width,show height l.idx = depth l by cases l <;> rfl]
  split
  · rfl
  next h =>
    have hr : depth l - i.log2 < depth l := by
      have hd : 0 < depth l := by cases l <;> decide
      omega
    exact limits l ⟨_,hr⟩
theorem merkleSize (l : Layer) (i : Nat) :
    IsMerkleSize ((if i < sites l then 64 else payloadSize l) + 5) := by
  split <;> cases l <;> decide
theorem IsMerkleSize.gt_request {n : Nat} (h : IsMerkleSize n) : 40 < n := by
  rcases h with rfl | rfl | rfl <;> decide
theorem index_keys (l : Layer) (i : Nat) (hi : i < 2*(sites l)) (q : ByteArray) :
    mchgHdr5OfQuery (q ++ header l i) = hdr5Word (nodeTag l i) (l.idx * 2^29 + i) ∧
    mchgWidthOfQuery (q ++ header l i) = width l i := by
  delta mchgWidthOfQuery
  rw [mchgHdr5OfQuery,index_parts l i hi]
  refine ⟨rfl,?_⟩
  have hw := Trial.Entry.Opening.Trace.Late.width_ok l i
  dsimp only
  unfold nodeTag
  generalize width l i = w at hw ⊢
  rcases hw with ⟨lo,hi⟩ | rfl | rfl
  · interval_cases w <;> split <;> decide
  · split <;> decide
  · split <;> decide
def offset (i : Nat) := i - 2^i.log2
theorem node_level (l : Layer) (i : Nat) (pos : 0 < i) (hi : i < 2*(sites l)) :
    i.log2 ≤ height l.idx ∧ offset i < 2^i.log2 := by
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have bound : i < 2^(height l.idx+1) := by
    cases l <;> simp [sites,height,Layer.idx,Recovered.domains] at * <;> omega
  rw [pow_succ] at lt
  unfold offset
  exact ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt bound)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans le))),by omega⟩
def Hit (l : Layer) (L : Log) (i : Nat) :=
  offset i ∈ ragMchgHitNodes l.idx i.log2 L
def slot (l : Layer) (p : Nat) := if p < (deep l) then (leaf l) p else 2*(leaf l) p
theorem slot_inj (l : Layer) : Function.Injective (slot l) := by
  intro p q eq
  unfold slot leaf at eq
  split_ifs at eq <;> cases l <;> simp [deep,sites,depth,Recovered.domains,Layer.idx] at * <;> omega
theorem depth_div {n i s : Nat} (h : n / 2^s = i) (hi : 0 < i) :
    n.log2 = i.log2 + s := by
  have pos : 0 < 2^s := by positivity
  have hn : n ≠ 0 := by intro e; rw [e,Nat.zero_div] at h; omega
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt hi)).mp rfl
  apply (Nat.log2_eq_iff hn).mpr
  rw [show i.log2+s+1 = i.log2+1+s by omega,pow_add,pow_add]
  exact ⟨(Nat.le_div_iff_mul_le pos).mp (by rwa [h]),(Nat.div_lt_iff_lt_mul pos).mp (by rwa [h])⟩
theorem slot_div {s : Nat} (hp : p < (sites l)) (h : (leaf l) p / 2^s = i) (hi : 0 < i) :
    slot l p / 2^(height l.idx - i.log2) = i := by
  have dep := depth_div h hi
  rw [leaf_depth l p hp] at dep
  have lev : height l.idx = (depth l) := by cases l <;> rfl
  unfold slot
  split_ifs at dep ⊢
  · rw [show height l.idx - i.log2 = s by omega]; exact h
  · have large : 1 ≤ (depth l) := by cases l <;> decide
    rw [show height l.idx - i.log2 = 1+s by omega,pow_add,pow_one,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),h]
def expandedHits (l : Layer) (L : Log) : Finset Nat :=
  (range (height l.idx)).biUnion fun k =>
    (ragMchgHitNodes l.idx (k+1) L).biUnion fun j =>
      (range (2^(height l.idx-(k+1)))).image fun r =>
        (2^(k+1)+j)*2^(height l.idx-(k+1)) + r
def exceptions (l : Layer) (L : Log) : Finset Nat :=
  (range (sites l)).filter fun p => slot l p ∈ expandedHits l L
theorem except_hit {s : Nat} (hp : p < (sites l)) (h : (leaf l) p / 2^s = i)
    (hi : 1 < i) (hit : Hit l L i) : p ∈ exceptions l L := by
  have pos : 0 < i := by omega
  have bound : i < 2*(sites l) := by
    rw [← h]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (leaf_range l p hp).2
  have lev := (node_level l i pos bound).1
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have nonzero : i.log2 ≠ 0 := by intro e; rw [e] at lt; omega
  refine mem_filter.mpr ⟨mem_range.mpr hp,mem_biUnion.mpr
    ⟨i.log2-1,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i.log2)]
  let n := 2^(height l.idx-i.log2)
  refine mem_biUnion.mpr ⟨offset i,hit,mem_image.mpr
    ⟨slot l p % n,mem_range.mpr (Nat.mod_lt _ (by unfold n; positivity)),?_⟩⟩
  rw [show 2^i.log2 + offset i = i by unfold offset; omega]
  have eq := Nat.div_add_mod (slot l p) n
  rw [show slot l p / n = i from slot_div hp h pos,mul_comm n] at eq
  exact eq
theorem exceptions_le_truncHitWeight (l : Layer) (top : ¬ragBadTop28 L) :
    (exceptions l L).card ≤ truncHitWeight l.idx L := by
  have sub : (exceptions l L).image (slot l) ⊆ expandedHits l L := by
    intro x h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2
  rw [← card_image_of_injective _ (slot_inj l)]
  refine (card_le_card sub).trans ?_
  have ht : l.idx < 3 := by cases l <;> decide
  have htop_zero : ∀ k ∈ range (height l.idx), ¬ bytes l.idx (k + 1) < 31 →
      ragMchgNodeHits l.idx (k + 1) L = 0 := by
    intro k hk hge
    have lt := mem_range.mp hk
    have h28eq : bytes l.idx (k + 1) = mchgTopBytes := by
      have hle : bytes l.idx (k + 1) ≤ mchgTopBytes := by
        have hcheck : (List.range 3).all (fun t =>
            (List.range (height t)).all (fun r => decide (bytes t (r + 1) ≤ mchgTopBytes))) = true := by decide +kernel
        have h1 := List.all_eq_true.mp hcheck l.idx (List.mem_range.mpr ht)
        exact of_decide_eq_true (List.all_eq_true.mp h1 k (List.mem_range.mpr lt))
      change ¬ bytes l.idx (k + 1) < 31 at hge
      have hm : mchgTopBytes = 31 := by decide
      omega
    have hempty : ragMchgHitNodes l.idx (k + 1) L = ∅ := by
      unfold ragMchgHitNodes
      rw [Finset.filter_eq_empty_iff]
      intro j _ ⟨t, htl, hm⟩
      rw [List.getElem?_eq_getElem htl] at hm
      obtain ⟨isInt, hmq, hmem⟩ := hm
      exact top ⟨t, htl, l.idx, k + 1, by omega, h28eq, isInt, j, hmq, hmem⟩
    simp [ragMchgNodeHits, hempty]
  unfold expandedHits truncHitWeight
  have hz : ∑ k ∈ (range (height l.idx)).filter (fun k => ¬ bytes l.idx (k + 1) < 31),
      ((ragMchgHitNodes l.idx (k+1) L).biUnion fun j =>
        (range (2^(height l.idx-(k+1)))).image fun r =>
          (2^(k+1)+j)*2^(height l.idx-(k+1)) + r).card = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk_r, hk_nb⟩ := Finset.mem_filter.mp hk
    have h0 := htop_zero k hk_r hk_nb
    have hemp : ragMchgHitNodes l.idx (k + 1) L = ∅ := Finset.card_eq_zero.mp h0
    simp [hemp]
  refine card_biUnion_le.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (range (height l.idx)) (fun k => bytes l.idx (k + 1) < 31)]
  rw [hz, add_zero]
  refine Finset.sum_le_sum fun k hk => ?_
  refine (card_biUnion_le_card_mul _ _ (2^(height l.idx-(k+1))) fun _ _ => ?_).trans le_rfl
  exact card_image_le.trans (by rw [card_range])
end
end Packed674.Opening76Bank
end ScopeRecoveredExceptions
end
