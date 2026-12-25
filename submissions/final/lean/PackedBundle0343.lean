import PackedBundle0342
import PackedBundle0328
import PackedBundle0335
import PackedBundle0304
import Batteries.Tactic.OpenPrivate

section ScopePackedDrawRun


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

def more (l : Layer) (bad : List Nat → Prop) : Nat → Digest → List Nat → Future
  | 0,_,ps => .done (decide (bad (ps.take l.draws)))
  | n+1,d,ps => .ask (digestBytes d) fun b =>
      more l bad n b (ps ++ l.positions ⟨b.toArray⟩ 6)

def draw (l : Layer) (bad : List Nat → Prop) (d : Digest) : Future :=
  let a := ByteArray.mk d.toArray
  if Wire.ticket d < l.threshold then
    more l bad l.extra d (l.positions (a.extract 0 16 ++ a.extract 24 32) 4)
  else .done false

variable {l : Layer} {pre tail : Log} {q : ByteArray} {a : Digest}

theorem more_run (bad : List Nat → Prop) (n : Nat) (ps : List Nat) {out : List Nat} {last : Digest}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (h : (l.expand n a ps).runLog ((pre ++ [(q,a)]) ++ tail) = some (out,last)) :
    run (more l bad n a ps) tail = .done (decide (bad out)) := by
  induction n generalizing pre tail q a ps with
  | zero =>
    rw [Layer.expand,OProg.runLog] at h
    cases h
    rw [more,run_done]
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have later := answer_later clean (b := b) (by rw [ByteArray.append_empty]; exact mem)
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem later
    have unique : (((pre ++ [(q,a)]) ++ (xs ++ (digestBytes a ++ ByteArray.empty,b)::ys)).map Prod.fst).Nodup :=
      Classical.byContradiction fun e => clean (.inl e)
    rw [List.map_append,List.nodup_append] at unique
    rw [more,ByteArray.append_empty,run_answer _ _ _ _ _ (by simpa only [ByteArray.append_empty] using unique.2.1)]
    rw [← List.append_assoc,show (digestBytes a ++ ByteArray.empty,b)::ys =
      [(digestBytes a ++ ByteArray.empty,b)] ++ ys from rfl,← List.append_assoc] at clean hb
    exact ih _ clean hb

theorem draw_run (bad : List Nat → Prop) {out : List Nat} {last state : Digest} {nonce : ByteArray}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (hq : q = digestBytes state ++ nonce)
    (h : (l.draw state nonce).runLog ((pre ++ [(q,a)]) ++ tail) = some (some (out,last))) :
    run (draw l bad a) tail = .done (decide (bad out)) := by
  subst q
  unfold Layer.draw at h
  split at h
  next =>
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have equal : a = b := by
      have uniq : (((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail).map Prod.fst).Nodup :=
        Classical.byContradiction fun e => clean (.inl e)
      have m : (digestBytes state ++ nonce,a) ∈ (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail := by simp
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp m
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mem
      let log := (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail
      have same : (log.map Prod.fst)[i]'(by simpa [log] using hi) =
          (log.map Prod.fst)[j]'(by simpa [log] using hj) := by
        unfold log
        rw [List.getElem_map,List.getElem_map,ei,ej]; rfl
      have ij := uniq.getElem_inj_iff.mp same
      subst j
      rw [ei] at ej
      exact (Prod.mk.inj ej).2
    subst b
    dsimp only at hb
    split at hb
    next paid =>
      obtain ⟨v,hv,ret⟩ := Wire.bind_inv hb
      change some (some v) = some (some (out,last)) at ret
      cases ret
      unfold draw
      dsimp only
      rw [ite_eq_left (show Wire.ticket a < l.threshold from paid)]
      exact more_run bad _ _ clean hv
    next => cases hb
  next => cases h

end
end Packed674.Machine.Future

end ScopePackedDrawRun

section ScopePackedFutureTotal


namespace Packed674.Machine.Future
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

-- Do not stop an individual table's process at one. Some tables may
-- already have failed while their conditional mean is still small.
def totalRisk (xs : List Future) := (xs.map risk).sum

theorem total_live (xs : List Future) (h : totalRisk xs < 1) : (ledger xs).failed = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show totalRisk (x::xs) = x.risk + totalRisk xs from by simp [totalRisk]] at h
    have a : x.risk < 1 := lt_of_le_of_lt le_self_add h
    have b := ih (lt_of_le_of_lt le_add_self h)
    have hx : x.hit = false := by
      cases x with
      | ask => rfl
      | done v => cases v <;> simp_all only [risk,ite_true,lt_self_iff_false,hit]
    change xs.any hit = false at b
    simp [ledger,hx,b]

theorem advance_mean (x : Future) (q : ByteArray) :
    ∑ a : Digest, (advance q a x).risk = x.risk * 2^256 := by
  have constant (v : ℝ≥0) : ∑ _ : Digest, v = v * 2^256 := by
    simp only [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ v]
  cases x with
  | done b => exact constant _
  | ask k f =>
    by_cases h : q = k
    · simp only [advance,ite_eq_left h,risk,div_mul_cancel₀ _ (by positivity : (2:ℝ≥0)^256 ≠ 0)]
    · simp only [advance,ite_eq_right h]; exact constant _

theorem total_mean (xs : List Future) (q : ByteArray) :
    ∑ a : Digest, totalRisk (xs.map (advance q a)) = totalRisk xs * 2^256 := by
  induction xs with
  | nil => simp [totalRisk]
  | cons x xs ih =>
    simp only [List.map_cons,show ∀ x xs, totalRisk (x::xs) = x.risk + totalRisk xs from fun _ _ => by simp [totalRisk],
      sum_add_distrib,advance_mean,ih,add_mul]

def capital (p : Plan) (L : Log) := totalRisk (track p L)

theorem capital_step (p : Plan) {L : Log} (q : ByteArray) (ne : L ≠ []) (cleanL : ¬FullBad L) :
    ∑ a : Digest, capital p (L ++ [(q,a)]) ≤
      (capital p L + if Quiet L q then ε4_nn + p.excess L q else 0) * 2^256 := by
  simp only [capital,track_add,ite_eq_right ne,
    show ∀ x xs, totalRisk (x::xs) = x.risk + totalRisk xs from fun _ _ => by simp [totalRisk],
    sum_add_distrib,total_mean,add_mul]
  rw [add_comm]
  exact add_le_add le_rfl (p.cost L q cleanL)

-- Plans using a completed domain table may read it as auxiliary input,
-- but never charge a domain reveal or use it to settle a pending test.
def Separate (p : Plan) : Prop :=
  ∀ L q a, q ∈ keys → capital p (L ++ [(q,a)]) ≤ capital p L

end
end Packed674.Machine.Future

end ScopePackedFutureTotal

section ScopePackedDrawMass



namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Layer
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 370000

def inside (S : Finset Nat) (ps : List Nat) := ∀ p ∈ ps, p ∈ S

def capacity (l : Layer) (m : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,k =>
    let used := min 6 (l.draws-k)
    (m*l.bucket)^used * 256^(32-5*used) * capacity l m n (k+6)

theorem supported_sum (S : Finset Digest) (f : Digest → ℝ≥0) (v : ℝ≥0)
    (h : ∀ a, f a ≤ if a ∈ S then v else 0) :
    ∑ a, f a ≤ S.card * v := by
  apply (sum_le_sum (s := univ) (fun a _ => h a)).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter]

theorem position_mem {l : Layer} {S : Finset Nat} {b : ByteArray} {n k : Nat}
    (h : inside S ((l.positions b n).take k)) :
    ∀ j < min n k, digit40 b j * l.count / 2^40 ∈ S := by
  intro j hj
  apply h
  have len : (l.positions b n).length = n := by simp [positions]
  refine List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take,len]; omega,?_⟩
  simp [List.getElem_take,positions,digit40]

theorem more_mass (l : Layer) (S : Finset Nat) (n : Nat) (d : Digest) (ps : List Nat) :
    (more l (inside S) n d ps).risk * (2^256)^n ≤
      if inside S (ps.take l.draws) then (capacity l S.card n ps.length : ℝ≥0) else 0 := by
  induction n generalizing d ps with
  | zero => simp only [more,risk,decide_eq_true_eq,pow_zero,mul_one,capacity,Nat.cast_one,le_refl]
  | succ n ih =>
    rw [more,risk,pow_succ _ n,mul_comm ((2^256 : ℝ≥0)^n),← mul_assoc,div_mul_cancel₀ _ (by norm_num),sum_mul]
    let r := min 6 (l.draws-ps.length)
    let T := l.block S r
    let C : ℝ≥0 := capacity l S.card n (ps.length+6)
    have step (b : Digest) :
        (more l (inside S) n b (ps ++ l.positions ⟨b.toArray⟩ 6)).risk * (2^256)^n ≤
        if inside S (ps.take l.draws) ∧ b ∈ T then C else 0 := by
      apply (ih b _).trans
      rw [List.take_append]
      split
      next h =>
        have left : inside S (ps.take l.draws) := fun p hp => h _ (List.mem_append_left _ hp)
        have right : inside S ((l.positions ⟨b.toArray⟩ 6).take (l.draws-ps.length)) :=
          fun p hp => h _ (List.mem_append_right _ hp)
        have hb : b ∈ T := mem_filter.mpr ⟨mem_univ _,position_mem right⟩
        rw [ite_eq_left (And.intro left hb)]
        simp [C,positions]
      next => exact zero_le
    split
    next yes =>
      apply (supported_sum T _ C (by simpa only [yes,true_and] using step)).trans
      have card := block_card l S r (by unfold r; omega)
      rw [capacity,Nat.cast_mul]
      exact mul_le_mul_left (by exact_mod_cast card : (T.card : ℝ≥0) ≤
        ((S.card*l.bucket)^r * 256^(32-5*r) : Nat)) C
    next no =>
      apply (sum_le_sum (s := univ) (fun b _ => step b)).trans
      simp [no]

end
end Packed674.Machine.Future

end ScopePackedDrawMass

section ScopePackedAverage


namespace Packed674.Machine.Future
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

-- The assignment drawn here is shared by the tests and the list bound.
abbrev Family := Assignment keys → Plan

def average (p : Family) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, capital (p (complete L u)) L) / Fintype.card (Assignment keys)

theorem reveal (p : Family) (sep : ∀ u, Separate (p u)) (L : Log) (q : ByteArray)
    (fresh : q ∉ L.map Prod.fst) (hq : q ∈ keys) :
    ∑ d : Digest, average p (L ++ [(q,d)]) ≤ average p L * 2^256 := by
  have none : answer L q = none := by
    apply List.find?_eq_none.mpr
    intro e he hm
    exact fresh (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
  let f := fun u : Assignment keys => capital (p (complete L u)) L
  have swap : (∑ d : Digest, ∑ u, f (Function.update u ⟨q,hq⟩ d)) =
      (∑ u, f u) * 2^256 := by
    rw [← swap_average ⟨q,hq⟩ f,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
  unfold average
  rw [← sum_div,div_mul_eq_mul_div,← swap]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine sum_le_sum fun d _ => sum_le_sum fun u _ => ?_
  rw [show complete (L ++ [(q,d)]) u = complete L (Function.update u ⟨q,hq⟩ d) from
    complete_fresh L u ⟨q,hq⟩ d none]
  exact sep _ L q d hq

theorem outside (p : Family) (hz : ∀ u L q, (p u).excess L q = 0) {L : Log} {q : ByteArray} (ne : L ≠ [])
    (valid : ¬FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, average p (L ++ [(q,d)]) ≤
      (average p L + if Quiet L q then ε4_nn else 0) * 2^256 := by
  let N := Fintype.card (Assignment keys)
  have hn : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold average
  simp only [complete_other L _ _ hq]
  rw [← sum_div,sum_comm]
  have hstep (u : Assignment keys) :
      ∑ d : Digest, capital (p (complete L u)) (L ++ [(q,d)]) ≤
        (capital (p (complete L u)) L + if Quiet L q then ε4_nn else 0) * 2^256 := by
    simpa only [hz, add_zero] using capital_step (p (complete L u)) q ne valid
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun u _ => hstep u)) zero_le)
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_right_comm,
    add_div,mul_div_cancel_left₀ _ hn]

attribute [local irreducible] Lvm6.Balanced.PackedTable.risk
theorem averaged_law (p : Family) (sep : ∀ u, Separate (p u))
    (hz : ∀ u L q, (p u).excess L q = 0) :
    RemainingLaw Lvm6.Balanced.PackedTable.risk (average p) where
  empty := by
    unfold average
    rw [sum_eq_zero (fun u _ => show capital _ [] = 0 from by simp [capital,totalRisk,track,List.reverseRecOn]),zero_div]
  first := by
    intro q
    have single (d : Digest) : average p [(q,d)] = 0 := by
      have e (b : Plan) : track b [(q,d)] = [] := by simpa using track_add b [] q d
      unfold average
      rw [sum_eq_zero (fun u _ => show capital _ [(q,d)] = 0 from by simp only [capital,e,totalRisk,List.map_nil,List.sum_nil]),zero_div]
    simp [clean,single]
  step := by
    intro L q ne _ valid _ fresh
    apply le_trans (b := ∑ d : Digest, average p (L ++ [(q,d)]))
    · apply sum_le_sum
      intro d _
      unfold clean
      split <;> simp
    by_cases hq : q ∈ keys
    · exact (reveal p sep L q fresh hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact outside p hz ne valid hq

end
end Packed674.Machine.Future

end ScopePackedAverage

section ScopePackedDrawPrice


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Layer Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 370000
set_option exponentiation.threshold 2048

def allowance : Layer → Nat | .first => 130020 | .middle => 12020 | .last => 1020

def total (l : Layer) (m : Nat) :=
  (m*l.bucket)^4 * l.threshold * 256^4 * capacity l m l.extra 4

theorem total_limit (l : Layer) :
    total l (allowance l) * 2^139 ≤ 1895 * 2^256 * (2^256)^l.extra := by cases l <;> decide

theorem total_homog (l : Layer) (m : Nat) :
    total l m * (allowance l) ^ l.draws = total l (allowance l) * m ^ l.draws := by
  cases l <;>
    simp only [total, capacity, Layer.extra, Layer.draws,
      show min 6 13 = 6 by decide, show min 6 7 = 6 by decide,
      show min 6 1 = 1 by decide, show min 6 5 = 5 by decide] <;>
    ring

theorem total_mono (l : Layer) {m n : Nat} (h : m ≤ n) : total l m ≤ total l n := by
  have cap (j k : Nat) : capacity l m j k ≤ capacity l n j k := by
    induction j generalizing k with
    | zero => exact le_rfl
    | succ j ih =>
      rw [capacity,capacity]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _)) (ih _)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 4))) (cap _ _)

theorem draw_mass (l : Layer) (S : Finset Nat) :
    (∑ a : Digest, (draw l (inside S) a).risk) * (2^256)^l.extra ≤ (total l S.card : ℝ≥0) := by
  rw [sum_mul]
  let C : ℝ≥0 := capacity l S.card l.extra 4
  apply le_trans (b := ((l.firstBlock S).card : ℝ≥0)*C)
  · apply supported_sum
    intro a
    unfold draw
    dsimp only
    split
    next paid =>
      apply (more_mass l S l.extra a (l.positions (firstBytes a) 4)).trans
      split
      next h =>
        have r : min 4 l.draws = 4 := by cases l <;> decide
        have h₄ := position_mem h
        rw [r] at h₄
        have ha : a ∈ l.firstBlock S := mem_filter.mpr ⟨mem_univ _,paid,h₄⟩
        rw [ite_eq_left ha]
        simp [positions,C]
      next => exact zero_le
    next => simp [risk]
  · rw [total,Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast first_card l S :
      ((l.firstBlock S).card : ℝ≥0) ≤ ((S.card*l.bucket)^4*l.threshold*256^4 : Nat)) C

theorem draw_price (l : Layer) (S : Finset Nat) (size : S.card ≤ allowance l) :
    ∑ a : Digest, (draw l (inside S) a).risk ≤ (1895 : ℝ≥0) / 2^139 * 2^256 := by
  have bd := (Nat.mul_le_mul_right (2^139) (total_mono l size)).trans (total_limit l)
  have lim : (total l S.card : ℝ≥0) * 2^139 ≤ 1895 * 2^256 * (2^256)^l.extra := by exact_mod_cast bd
  have mass := draw_mass l S
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256)^l.extra by positivity)
  apply mass.trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact lim

theorem draw_cost {L : Log} {q : ByteArray} (hq : Quiet L q) (l : Layer) (S : Finset Nat)
    (size : S.card ≤ allowance l) : Issued L q (fun a => (draw l (inside S) a).risk) := by
  apply Issued.bounded hq
  apply (draw_price l S size).trans
  apply mul_le_mul_left
  unfold ε4_nn
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [epsIBNum4_120]

theorem draw_price_mc (l : Layer) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    ∑ a : Digest, (draw l (inside S) a).risk ≤
      (Binding.εDraw + Binding.treeExcess l.idx []) * 0 +
      (Binding.εDraw * Binding.bankMult l.idx H) * 2^256 := by
  rw [mul_zero, zero_add]
  have hbase_eq : Binding.baseAllow l.idx = allowance l := by cases l <;> decide
  have hdraws_eq : Binding.drawsOf l.idx = l.draws := by cases l <;> decide
  have hbase_pos : (0 : ℝ≥0) < (allowance l : ℝ≥0) ^ l.draws := by
    have : 0 < allowance l := by cases l <;> decide
    exact_mod_cast Nat.pow_pos this
  have htot : (total l S.card : ℝ≥0) * 2^139 * (allowance l : ℝ≥0) ^ l.draws ≤
      1895 * ((allowance l + H : Nat) : ℝ≥0) ^ l.draws * 2^256 * (2^256)^l.extra := by
    have hm := total_mono l size
    have hh := total_homog l (allowance l + H)
    have hlim := total_limit l
    have hnat : total l S.card * 2^139 * (allowance l)^l.draws ≤
        1895 * (allowance l + H)^l.draws * 2^256 * (2^256)^l.extra := by
      calc total l S.card * 2^139 * (allowance l)^l.draws
          ≤ total l (allowance l + H) * 2^139 * (allowance l)^l.draws :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
        _ = (total l (allowance l + H) * (allowance l)^l.draws) * 2^139 := by ring
        _ = (total l (allowance l) * (allowance l + H)^l.draws) * 2^139 := by rw [hh]
        _ = (total l (allowance l) * 2^139) * (allowance l + H)^l.draws := by ring
        _ ≤ (1895 * 2^256 * (2^256)^l.extra) * (allowance l + H)^l.draws :=
            Nat.mul_le_mul_right _ hlim
        _ = 1895 * (allowance l + H)^l.draws * 2^256 * (2^256)^l.extra := by ring
    exact_mod_cast hnat
  have mass := draw_mass l S
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256 : ℝ≥0)^l.extra by positivity)
  refine mass.trans ?_
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < 2^139 * (allowance l : ℝ≥0)^l.draws by positivity)
  have hrhs : (Binding.εDraw * Binding.bankMult l.idx H * 2^256 * (2^256)^l.extra) *
      (2^139 * (allowance l : ℝ≥0)^l.draws) =
      1895 * ((allowance l + H : Nat) : ℝ≥0)^l.draws * 2^256 * (2^256)^l.extra := by
    unfold Binding.εDraw Binding.bankMult
    rw [hbase_eq, hdraws_eq, div_pow, inv_pow]
    have h2 : ((2 : ℝ≥0)^139) ≠ 0 := by positivity
    field_simp [hbase_pos.ne', h2]
  rw [hrhs, ← mul_assoc]
  exact htot

end
end Packed674.Machine.Future

end ScopePackedDrawPrice

section ScopePackedJointPlan




open private Lvm6.Balanced.PackedTable.outside from PackedCompletion

namespace Lvm6.Balanced.PackedTable
open RecursionFast Finset LatePoint Table Adaptive.DensePruning
open scoped NNReal Classical
set_option maxRecDepth 10000
attribute [local irreducible] three projected
set_option linter.constructorNameAsVariable false
theorem unmarked_table (z : Completion []) (hu : z ∉
    (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪
     three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2))) (k : Fin 3) :
    ¬ MarkedFamily (iid k (block k z)) ∧ ¬ Repeats 16 (iid k (block k z)) := by
  constructor
  · intro hm
    exact Lvm6.Balanced.PackedTable.outside z markedSet (fun e => hu (mem_union_left _ e)) k
      (mem_filter.mpr ⟨mem_univ _,hm⟩)
  · intro hr
    exact Lvm6.Balanced.PackedTable.outside z repeatedSet (fun e => hu (mem_union_right _ e)) k
      (mem_filter.mpr ⟨mem_univ _,hr⟩)

end Lvm6.Balanced.PackedTable

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced Lvm6.Balanced.PackedTable Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset Table LatePoint
open Lvm.T Lvm.Nb Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys PackedTable.projected Table.complete Future.average

def coordinates (u : Assignment keys) (k : Fin 3) : Position k → Word :=
  iid k (block k (PackedTable.projected [] u))

set_option linter.constructorNameAsVariable false in
theorem common_table (p : Future.Family) (L : Log)
    (h : Future.average p L + risk L < 1) :
    ∃ u : Assignment keys, (Future.book (p (Table.complete L u)) L).failed = false ∧
      ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k) := by
  unfold Future.average risk at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1:ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u,Future.total_live _ hf,unmarked_table (PackedTable.projected [] (Table.complete L u)) hu⟩

attribute [local irreducible] risk
def JointRecovery (terminal : XIR) (p : Future.Family) (vk : Digest) : Prop :=
  ∀ L c pi (u : Assignment keys),
    LiveTranscript (Future.book (p (Table.complete L u))) L vk c pi →
    (∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
      ¬ Repeats 16 (coordinates (Table.complete L u) k)) →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray terminal
          (initStFinal (extractorInput c pi L))).o.toList = some w)

theorem JointRecovery.extract {terminal : XIR} {p : Future.Family} {vk : Digest}
    (h : JointRecovery terminal p vk) :
    TerminalExtraction terminal (withDomain risk (Future.average p)) vk := by
  intro L c pi hl hb hf hs hS hB flag hv
  have front := Front.accepted hv
  have ne : L ≠ [] := by
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := front.start
    intro he
    rw [he] at hm
    cases hm
  rw [withDomain,ite_eq_right ne] at hs
  refine Exists.elim (common_table p L hs) ?_
  rintro u ⟨live,good⟩
  have hu : (L.map Prod.fst).Nodup := by
    by_contra e
    exact hf (.inl e)
  exact h L c pi u ⟨hl,hb,hf,hu,live,front,⟨hS,hB,flag⟩,
    coordinates (Table.complete L u),fun k => (good k).2,fun k => (good k).1,
    fun l k hk => logged_coordinate l k hk L u,
    fun k => packed_list (good k).1 (good k).2⟩ good

theorem certificate_of_family (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 250000000000000 + 309*t)
    (p : Digest → Future.Family) (sep : ∀ vk u, Future.Separate (p vk u))
    (hex : ∀ vk u L q, (p vk u).excess L q = 0)
    (recover : ∀ vk, JointRecovery (indexed (ingest setup) finish) (p vk) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) :=
  certificate_of_probe setup finish hs ho hf hout hz hc
    (fun vk => Future.average (p vk))
    (fun vk => Future.averaged_law (p vk) (sep vk) (hex vk))
    (fun vk => (recover vk).extract)

end
end Packed674.Machine

end ScopePackedJointPlan

section ScopePackedEscape


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm.X Lvm6 Lvm6.CompactB Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

theorem escape {p : Plan} {pre tail : Log} {a state last : Digest} {nonce : ByteArray}
    {l : Layer} {ps : List Nat} (S : Finset Nat) (ne : pre ≠ [])
    (clean : ¬FullBad ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail))
    (live : (book p ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)).failed = false)
    (runDraw : (l.draw state nonce).runLog ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
      = some (some (ps,last)))
    (selected : p.issue pre (digestBytes state ++ nonce) = draw l (inside S)) :
    ∃ j ∈ ps, j ∉ S := by
  have good := safe ne live
  rw [selected,draw_run _ clean rfl runDraw,hit] at good
  by_contra! h
  exact of_decide_eq_false good h

theorem checked_escape {p : Plan} {L : Log} {root : Digest} {l : Layer} {cs poly}
    (clean : ¬FullBad L) (live : (book p L).failed = false)
    (h : Wire.Checked L l root cs poly) :
    ∃ pre q a tail ps u rows, L = (pre ++ [(q,a)]) ++ tail ∧ Chain L q ∧
      ps.length = l.draws ∧ Wire.Evidence l root L cs poly ps u #[] rows ∧
      ∀ S : Finset Nat, pre ≠ [] → p.issue pre q = draw l (inside S) →
        ∃ j ∈ ps, j ∉ S := by
  obtain ⟨d,nonce,ps,last,u,rows,anchor,hd,len,ev⟩ := h.samples
  have mem : ∃ a, (digestBytes d ++ nonce,a) ∈ L := by
    unfold Layer.draw at hd
    split at hd
    · obtain ⟨a,ma,_⟩ := Layer.query_inv hd
      exact ⟨a,ma⟩
    · cases hd
  obtain ⟨a,ma⟩ := mem
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem ma
  rw [show (digestBytes d ++ nonce,a)::tail = [(digestBytes d ++ nonce,a)] ++ tail from rfl,
    ← List.append_assoc] at eq
  subst L
  exact ⟨pre,_,a,tail,ps,u,rows,rfl,anchor.extend _,len,ev,fun S ne => escape S ne clean live hd⟩

theorem pair_avoided {p : Plan} {pre tail : Log} {q : ByteArray} {a b : Digest}
    {price : Nat} {bad : Finset (E2 × E2)} (ne : pre ≠ [])
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (live : (book p ((pre ++ [(q,a)]) ++ tail)).failed = false)
    (seen : (digestBytes a ++ ByteArray.empty,b) ∈ (pre ++ [(q,a)]) ++ tail)
    (paid : Wire.ticket a < Wire.fee price)
    (selected : p.issue pre q = pair price bad) :
    (Wire.fieldOf a,Wire.fieldOf b) ∉ bad := by
  have good := safe ne live
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem (answer_later clean seen)
  have unique : (((pre ++ [(q,a)]) ++ (xs ++ (digestBytes a ++ ByteArray.empty,b)::ys)).map Prod.fst).Nodup :=
    Classical.byContradiction fun e => clean (.inl e)
  rw [List.map_append,List.nodup_append] at unique
  rw [selected,pair,run_answer _ _ _ _ _ unique.2.1,run_done,hit] at good
  intro hit'
  exact of_decide_eq_false good (by simp [Wire.pairCharge,paid,hit'])

theorem certificate_of_plan (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 250000000000000 + 309*t)
    (plan : Digest → Plan)
    (hp : ∀ vk L q, Issued L q (fun a => ((plan vk).issue L q a).risk))
    (recover : ∀ vk, Recovers (indexed (ingest setup) finish) (book (plan vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) :=
  certificate_of_ledger setup finish hs ho hf hout hz hc (fun vk => book (plan vk))
    (fun vk => accounted (plan vk) (hp vk)) recover

end
end Packed674.Machine.Future

end ScopePackedEscape

section ScopePackedMultiplicity

open private Lvm6.Balanced.PackedTable.outside from PackedCompletion

namespace Packed674.Machine
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table PackedTable LatePoint Adaptive.DensePruning Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
set_option linter.constructorNameAsVariable false
attribute [local irreducible] three PackedTable.projected keys

-- #901 BalancedProof0, using the three ragged domain equivalences.
theorem repeat_scale (n r : Nat) (hn : n ≤ 2^23) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Repeats r w} * 2^(18*r) ≤ Fintype.card S ^ n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(46*r) by positivity)
  rw [Nat.mul_assoc, show (2:Nat)^(18*r) * 2^(46*r) = Fintype.card S ^ r by
    rw [hs, ← pow_add, ← pow_mul, ← Nat.add_mul]]
  apply (repeat_count n r S).trans
  rw [Nat.mul_comm (Fintype.card S ^ n)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.pow_le_pow_left hn r)
    (Nat.pow_le_pow_left hn r)).trans (by rw [← pow_mul, ← pow_add, ← Nat.add_mul]))

def multiSetAt (r : Nat) (l : Fin 3) : Finset (Block l []) :=
  univ.filter fun z => Repeats r (iid l z)

theorem multi_count (r : Nat) (l : Fin 3) :
    (multiSetAt r l).card * 2^(18*r) ≤ Fintype.card (Block l []) := by
  let eqv : Word ≃ Coordinate := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  let _ : Fintype Word := Fintype.ofEquiv Coordinate eqv.symm
  have hw : Fintype.card Word = 2^64 := (Fintype.card_congr eqv).trans (Fintype.card_fin _)
  have h := repeat_scale (domainSize l) r (by fin_cases l <;> decide) Word hw
  have e := Equiv.subtypeEquiv (iid l)
    (p := fun z => Repeats r (iid l z)) (q := fun w => Repeats r w) (fun _ => Iff.rfl)
  rw [multiSetAt,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (iid l),
    Fintype.card_fun,Fintype.card_fin]
  exact h

theorem three_scale (r : Nat) (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L))
    (ha : a.card * 2^(18*r) ≤ Fintype.card (Block 0 L))
    (hb : b.card * 2^(18*r) ≤ Fintype.card (Block 1 L))
    (hc : c.card * 2^(18*r) ≤ Fintype.card (Block 2 L)) :
    (three L a b c).card * 2^(18*r) ≤ 3 * Fintype.card (Completion L) := by
  unfold three
  refine le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have z := Nat.mul_le_mul_right (Fintype.card (Block 1 L) * Fintype.card (Block 2 L)) ha
  have o := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 2 L)) hb
  have t := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 1 L)) hc
  convert Nat.add_le_add (Nat.add_le_add z o) t using 1 <;> ring

theorem rare_scale (r : Nat) {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^(18*r) ≤ 3 * Fintype.card α) :
    (∑ z, if z ∈ s then (1:ℝ≥0) else 0) / Fintype.card α ≤ (3 / 2^(18*r)) := by
  have hq : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
    div_le_div_iff₀ hq (by positivity)]
  exact_mod_cast h

theorem projected_scale (r : Nat) (L : Log) (s : Finset (Completion L))
    (h : s.card * 2^(18*r) ≤ 3 * Fintype.card (Completion L)) :
    (∑ u : Assignment keys, if PackedTable.projected L u ∈ s then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (3 / 2^(18*r)) := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm,← div_le_iff₀ hp]
  have hh := uniform_projection L (fun z => if z ∈ s then 1 else 0)
  exact hh.le.trans (rare_scale r s h)

def multi (r : Nat) (u : Assignment keys) : Prop :=
  PackedTable.projected [] u ∈ three [] (multiSetAt r 0) (multiSetAt r 1) (multiSetAt r 2)

theorem fewer (r : Nat) {u : Assignment keys} (h : ¬ multi r u) (l : Fin 3) :
    ¬ Repeats r (coordinates u l) := by
  intro hr
  exact Lvm6.Balanced.PackedTable.outside (PackedTable.projected [] u) (multiSetAt r) h l
    (mem_filter.mpr ⟨mem_univ _,hr⟩)

theorem multi_bound (r : Nat) :
    (∑ u : Assignment keys, if multi r u then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (3 / 2^(18*r)) := by
  have h := three_scale r [] (multiSetAt r 0) (multiSetAt r 1) (multiSetAt r 2)
    (multi_count r 0) (multi_count r 1) (multi_count r 2)
  refine le_trans ?_ (projected_scale r [] _ h)
  apply sum_le_sum
  intro u _
  by_cases hu : multi r u
  · rw [ite_eq_left hu,ite_eq_left (show PackedTable.projected [] u ∈ _ from hu)]
  · rw [ite_eq_right hu,ite_eq_right (show PackedTable.projected [] u ∉ _ from hu)]


theorem few_redundant {n r : Nat} {S : Type} (x : Fin n → S) (h : ¬ Repeats r x) :
    (redundant x).card < r := by
  by_contra! hlarge
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥(redundant x) by
      simpa only [Fintype.card_fin,Fintype.card_coe] using hlarge)
  have ex (i : Fin r) := (mem_filter.mp (a i).property).2
  choose b hb using ex
  exact h ⟨fun i => (a i).val,b,fun _ _ he => a.injective (Subtype.ext he),hb⟩

theorem fewer_card (r : Nat) {u : Assignment keys} (h : ¬ multi r u) (l : Fin 3) :
    (redundant (coordinates u l)).card < r := by
  exact few_redundant _ (fewer r h l)

def maskLimit (u : Assignment keys) : Nat := if multi 2 u then 32768 else if multi 1 u then 2 else 1

theorem choices_le {u : Assignment keys} (l : Fin 3) (hr : ¬ Repeats 16 (coordinates u l)) :
    (Charts.choices (coordinates u l)).card ≤ maskLimit u := by
  unfold maskLimit
  split
  · exact Charts.bound _ hr
  next h2 =>
    rw [Charts.choices,card_powerset]
    split
    · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (fewer_card 2 h2 l))
    next h1 => rw [show (redundant (coordinates u l)).card = 0 by
                    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (fewer_card 1 h1 l)),pow_zero]

end
end Packed674.Machine

end ScopePackedMultiplicity

section ScopePackedHiddenCount


namespace Packed674.Machine.HiddenCount
open RecursionFast Lvm.X Lvm6.Balanced Table PackedTable LatePoint Adaptive.DensePruning Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

-- #901 CombinedCert, with the full packed layer as the source of coordinates.
/-- Count completions by a witness set of b distinct positions. Different
positions can have different sets of accepting values. -/
theorem completion_count {ι : Type} [Fintype ι] (S : ι → Finset Coordinate)
    (b d : Nat) (hs : ∀ i, (S i).card ≤ d) (A : Finset (ι → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card) :
    A.card ≤ (Fintype.card ι).choose b * (d^b * (2^64)^(Fintype.card ι-b)) := by
  let T (J : Finset ι) (i : ι) := if i ∈ J then S i else univ
  let B (J : Finset ι) := Fintype.piFinset (T J)
  have cover : A ⊆ (powersetCard b univ).biUnion B := by
    intro x hx
    obtain ⟨J,hJ,hb⟩ := exists_subset_card_eq (ha x hx)
    refine mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hb⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ J
    · simpa only [T,ite_eq_left hi] using (mem_filter.mp (hJ hi)).2
    · simp [T,hi]
  have bound (J : Finset ι) (hj : J ∈ powersetCard b univ) :
      (B J).card ≤ d^b * (2^64)^(Fintype.card ι-b) := by
    have hc := (mem_powersetCard.mp hj).2
    unfold B
    rw [Fintype.card_piFinset]
    refine (prod_le_prod (g := fun i => if i ∈ J then d else 2^64) ?_).trans ?_
    · intro i _
      by_cases hi : i ∈ J
      · simpa only [T,ite_eq_left hi] using hs i
      · simp [T,hi,Coordinate]
    · rw [prod_ite,prod_const,prod_const]
      have h := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ J)
      simp only [filter_mem_eq_inter,univ_inter,card_univ,hc] at h ⊢
      rw [show (univ.filter fun i => i ∉ J).card = Fintype.card ι-b by omega]
  have hu := sum_le_card_nsmul _ (fun J => (B J).card) _ bound
  rw [card_powersetCard,card_univ,smul_eq_mul] at hu
  exact (card_le_card cover).trans (card_biUnion_le.trans hu)

theorem tail (k : Fin 3) (S : Position k → Finset Coordinate) (b : Nat)
    (hs : ∀ i, (S i).card ≤ 2^17) (A : Finset (Position k → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card) :
    A.card * 2^(24*b) ≤ Fintype.card (Position k → Coordinate) := by
  let n := Fintype.card (Position k)
  have hn : n ≤ 2^23 := by
    unfold n Position
    rw [Fintype.card_fin]
    fin_cases k <;> decide
  have h := completion_count S b (2^17) hs A ha
  rw [Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  change n.choose b * ((2^17)^b * (2^64)^(n-b)) * 2^(24*b) ≤ (2^64)^n
  by_cases hb : b ≤ n
  · have hc := (Nat.choose_le_pow n b).trans (Nat.pow_le_pow_left hn b)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans ?_
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul,zero_mul]
    exact Nat.zero_le _

attribute [local irreducible] keys PackedTable.projected
def uniform (k : Fin 3) : Block k [] ≃ (Position k → Coordinate) :=
  (iid k).trans ((Equiv.refl _).arrowCongr wordEquiv)

theorem lift (k : Fin 3) (A : Finset (Assignment keys)) (B : Finset (Position k → Coordinate))
    (b : Nat) (hb : B.card * b ≤ Fintype.card (Position k → Coordinate))
    (h : ∀ u ∈ A, (fun i => (coordinates u k i).toFin) ∈ B) :
    A.card * b ≤ Fintype.card (Assignment keys) := by
  let key : HiddenGroup k [] → ↥keys := groupKey
  have hinj : Function.Injective key := fun _ _ he => hiddenKey_injective (congrArg Subtype.val he)
  let f : (↥A × Block k []) → Assignment keys × ↥B :=
    fun p => (overlay key p.1.val p.2,⟨fun i => (coordinates p.1.val k i).toFin,h _ p.1.property⟩)
  have fi : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨v,hv⟩,y⟩ he
    have q : overlay key u x = overlay key v y := congrArg Prod.fst he
    have e : uniform k (block k (PackedTable.projected [] u)) = uniform k (block k (PackedTable.projected [] v)) :=
      congrArg (fun p => p.2.val) he
    have same := (uniform k).injective e
    have uv : u = v := by
      funext a
      by_cases ha : ∃ i, key i = a
      · obtain ⟨i,rfl⟩ := ha
        exact (block_projected k u i).symm.trans ((congrFun same i).trans (block_projected k v i))
      · simpa only [overlay,dite_eq_right ha] using congrFun q a
    have xy : x = y := by
      rw [← overlay_apply key hinj u x,← overlay_apply key hinj v y,q]
    subst v y
    rfl
  have cnt := Fintype.card_le_of_injective f fi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_congr (uniform k)] at cnt
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Position k → Coordinate))
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ cnt).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hb)

end
end Packed674.Machine.HiddenCount

end ScopePackedHiddenCount

section ScopePackedDrawQuota


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6 Lvm6.Balanced Adaptive.DensePruning
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

def slack : Layer → Nat | .first => 658 | .middle => 49 | .last => 21

def smallSet (l : Layer) (S : Finset Nat) :=
  if S.card ≤ allowance l then S else ∅

def test (l : Layer) (S : Finset Nat) := draw l (inside (smallSet l S))

theorem test_cost {L : Log} {q : ByteArray} (quiet : Quiet L q) (l : Layer) (S : Finset Nat) :
    Issued L q (fun a => (test l S a).risk) := by
  apply draw_cost quiet
  unfold smallSet
  split
  · assumption
  · simp

def smallSetMc (l : Layer) (H : Nat) (S : Finset Nat) :=
  if S.card ≤ allowance l + H then S else ∅

def testMc (l : Layer) (H : Nat) (S : Finset Nat) := draw l (inside (smallSetMc l H S))

theorem testMc_risk_le (l : Layer) (L : Log) (S : Finset Nat) :
    ∑ a : Digest, (testMc l (Binding.truncHitWeight l.idx L) S a).risk ≤
      (Lvm6.Inner4Ary.Whir4Ext.ε4_nn + Binding.logExcess L) * 2^256 := by
  have hsize : (smallSetMc l (Binding.truncHitWeight l.idx L) S).card ≤
      allowance l + Binding.truncHitWeight l.idx L := by
    unfold smallSetMc; split <;> [assumption; simp]
  have hp := draw_price_mc l (Binding.truncHitWeight l.idx L) _ hsize
  rw [mul_zero, zero_add] at hp
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  have h1 : Binding.εDraw * Binding.bankMult l.idx (Binding.truncHitWeight l.idx L) =
      Binding.εDraw + Binding.treeExcess l.idx L := by
    unfold Binding.treeExcess
    have hge := Binding.one_le_bankMult l.idx (Binding.truncHitWeight l.idx L)
    rw [mul_tsub, mul_one, add_tsub_cancel_of_le (le_mul_of_one_le_right zero_le hge)]
  rw [h1]
  have hε : Binding.εDraw ≤ Lvm6.Inner4Ary.Whir4Ext.ε4_nn := by
    unfold Binding.εDraw Lvm6.Inner4Ary.Whir4Ext.ε4_nn
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Lvm6.Inner4Ary.epsIBNum4_120]
  have hlt : l.idx < 3 := by cases l <;> decide
  exact add_le_add hε (Binding.treeExcess_le_logExcess hlt L)

theorem quota_bound (k : Fin 3) : Rows.quota k + 15 + slack (tree k) ≤ agreement k + 21 := by
  fin_cases k <;> decide

theorem draw_quota {p : Plan} {pre tail : Log} {a state last : Digest} {nonce : ByteArray}
    {k : Fin 3} {ps : List Nat} (S : Finset (Position k)) (exceptions : Finset Nat)
    (H : Nat) (small : exceptions.card ≤ H) (ok : Position k → Bool)
    (miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ slack (tree k))
    (ne : pre ≠ []) (clean : ¬FullBad ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail))
    (live : (book p ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)).failed = false)
    (runDraw : ((tree k).draw state nonce).runLog ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
      = some (some (ps,last)))
    (selected : p.issue pre (digestBytes state ++ nonce) =
      testMc (tree k) H (S.image Fin.val ∪ exceptions))
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ exceptions) :
    agreement k + 21 ≤ S.card ∧
    Rows.quota k + 15 + (S \ ((List.finRange _).filter ok).toFinset).card ≤ S.card := by
  have large : agreement k + 21 ≤ S.card := by
    by_contra! h
    have low : (S.image Fin.val ∪ exceptions).card ≤ allowance (tree k) + H := by
      have amount : allowance (tree k) = agreement k + 20 := by fin_cases k <;> decide
      have b := card_union_le (S.image Fin.val) exceptions
      have c : (S.image Fin.val).card ≤ S.card := card_image_le
      omega
    unfold testMc smallSetMc at selected
    rw [ite_eq_left low] at selected
    obtain ⟨j,hj,bad⟩ := escape _ ne clean live runDraw selected
    exact bad (covered j hj)
  exact ⟨large,(Nat.add_le_add_left miss _).trans ((quota_bound k).trans large)⟩

end
end Packed674.Machine.Future

end ScopePackedDrawQuota

section ScopePackedMaskPrice


namespace Packed674.Machine
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table PackedTable Finset
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys multi

theorem mask_pos (u : Assignment keys) : 1 ≤ maskLimit u := by
  unfold maskLimit
  split_ifs <;> decide

theorem mask_mean :
    (∑ u : Assignment keys, (maskLimit u : ℝ≥0)) ≤
      Fintype.card (Assignment keys) * (1 + 3 / 2^18 + (3 / 2^36) * 32768 : ℝ≥0) := by
  have h (u : Assignment keys) : (maskLimit u : ℝ≥0) ≤
      1 + (if multi 1 u then (1:ℝ≥0) else 0) +
        (if multi 2 u then (1:ℝ≥0) else 0) * 32768 := by
    unfold maskLimit
    split_ifs <;> norm_num
  apply (sum_le_sum (fun u _ => h u)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,
    mul_add,mul_add,← mul_assoc]
  exact add_le_add (add_le_add le_rfl (multi_bound 1))
    (mul_le_mul_of_nonneg_right (multi_bound 2) zero_le)

def maskRate (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, (maskLimit (Table.complete L u) : ℝ≥0) * ε4_nn) /
    Fintype.card (Assignment keys)

theorem mask_initial : maskRate [] ≤ (1895 + 1/16 : ℝ≥0) / 2^139 := by
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  have e (u : Assignment keys) : Table.complete [] u = u := by funext i; rfl
  unfold maskRate
  simp only [e]
  rw [← sum_mul,div_le_iff₀ pos,mul_comm _ (Fintype.card (Assignment keys) : ℝ≥0)]
  apply (mul_le_mul_of_nonneg_right mask_mean zero_le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← NNReal.coe_le_coe]
  unfold ε4_nn
  push_cast
  norm_num [epsIBNum4_120]

theorem mask_martingale (L : Log) (q : ByteArray) (hf : q ∉ L.map Prod.fst) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, maskRate (L ++ [(q,d)]) = maskRate L := by
  unfold maskRate
  rw [← Finset.sum_div,← mul_div_assoc]
  by_cases h : q ∈ keys
  · have fresh : answer L q = none := by
      apply List.find?_eq_none.mpr
      intro e he hm
      exact hf (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
    have eq (d : Digest) (u : Assignment keys) :
        Table.complete (L ++ [(q,d)]) u = Table.complete L (Function.update u ⟨q,h⟩ d) :=
      complete_fresh L u ⟨q,h⟩ d fresh
    simp only [eq]
    rw [swap_average (D := keys) ⟨q,h⟩ (fun u => (maskLimit (Table.complete L u) : ℝ≥0) * ε4_nn)]
  · simp only [complete_other L _ _ h,avg_const]

theorem mask_min (L : Log) : ε4_nn ≤ maskRate L := by
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [maskRate,le_div_iff₀ pos,mul_comm]
  apply le_trans (b := ∑ _u : Assignment keys, ε4_nn)
  · rw [sum_const,card_univ,nsmul_eq_mul]
  · exact sum_le_sum fun u _ => le_mul_of_one_le_left zero_le (by exact_mod_cast mask_pos _)

end
end Packed674.Machine

end ScopePackedMaskPrice

section ScopePackedDrawn




namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The finite family covers every possible selection of duplicate coordinates.
theorem recover_drawn (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (stage : Staged k r root s.M)
    (points : ∀ j : Position k, ∀ z, DomainLog.point s.M k.val j.val = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (cs : Array (FE2 × FE2)) (P : E2[X]) (tb : Tables k cs P s.M)
    (S : Finset (Position k)) (extra : Finset Nat)
    (H : Nat) (small : extra.card ≤ H)
    {plan : Future.Plan} {vk : Digest} {logical : Proof} (live : LiveTranscript (Future.book plan) L vk c logical)
    {poly : Array FE2} {state last : Digest} {nonce : ByteArray} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample}
    (hd : ((tree k).draw state nonce).runLog L = some (some (ps,last)))
    (evidence : Wire.Evidence (tree k) root L cs poly ps u #[] out)
    (assigned : ∀ pre a tail, L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail →
      pre ≠ [] ∧ plan.issue pre (digestBytes state ++ nonce) =
        Future.testMc (tree k) H (S.image Fin.val ∪ extra))
    (cover : ∀ j ∈ ps, ∀ row, (tree k).Opened root L j row → j ∈ S.image Fin.val ∪ extra)
    (matched : ∀ j ∈ S, RowFold.result (x j) cs (rawRow k r root j) = P.eval (embed (x j)))
    (hidden : (S \ S.filter (fun j => present k r root s.M j = true)).card ≤ Future.slack (tree k))
    (B : Tup E2 4 → Prop) (A : Nat → Nat)
    (good : ∀ R ∈ Charts.choices x,
      agreement k + 6 ≤ (agree (Charts.domain x) (fun _ => P)
        (foldsQ (Charts.domain x) (m := 0) 4 (cs.toList.map roundOf)
          (lanesWord (Charts.rows x (rawRow k r root) R)))).card →
      ¬ pulls (Charts.domain x) (m := 0) A (Recovery.degree k) 0 4 (cs.toList.map roundOf)
      (lanesWord (Charts.rows x (rawRow k r root) R)) B (fun _ => P)) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  have opened : ∀ j ∈ ps, ∃ row, (tree k).Opened root L j row := by
    clear hd cover
    generalize (#[] : Array Sample) = rows₀ at evidence
    induction evidence with
    | done => simp
    | @step p ps _ _ _ _ row _ _ _ op _ ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hm
      · exact ⟨row,op⟩
      · exact ih _ hm
  have pos : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra := by
    intro j hj
    obtain ⟨row,hrow⟩ := opened _ hj
    exact cover _ hj row hrow
  have mem : nonce.size = 8 ∧ ∃ a, (digestBytes state ++ nonce,a) ∈ L := by
    unfold Layer.draw at hd
    split at hd
    next hn =>
      obtain ⟨a,ma,_⟩ := Layer.query_inv hd
      exact ⟨hn,a,ma⟩
    next => cases hd
  obtain ⟨_,a,ma⟩ := mem
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem ma
  rw [show (digestBytes state ++ nonce,a)::tail = [(digestBytes state ++ nonce,a)] ++ tail from rfl,
    ← List.append_assoc] at eq
  obtain ⟨ne,issue⟩ := assigned pre a tail eq
  have clean := live.clean
  have alive := live.live
  rw [eq] at clean alive hd
  have miss : (S \ ((List.finRange _).filter
      (accepts (present k r root s.M) x (rawRow k r root) cs P)).toFinset).card ≤
      Future.slack (tree k) := by
    refine le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) ?_)) hidden
    intro j hj
    obtain ⟨mem,vis⟩ := mem_filter.mp hj
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr
      ⟨vis,decide_eq_true (matched j mem)⟩⟩
  have quota := Future.draw_quota S extra H small _ miss ne clean alive hd issue pos
  exact recover_layer k r root s hs x _ _ (coverage stage points) hr cs P tb S _ le_rfl quota.2 B A
    fun R hR => good R hR (Charts.folded_agreement x hr R S quota.1 _ cs tb.ch.1 P matched)

end
end Packed674.Machine

end ScopePackedDrawn

section ScopePackedSeparate



namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS Lvm6.Balanced PackedTable Finset LeanVM.Parameters
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

def Away : Future → Prop
  | .done _ => True
  | .ask q f => q ∉ keys ∧ ∀ a, Away (f a)

theorem key_length {q : ByteArray} (hq : q ∈ keys) : q.size = 16 := by
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hq
  obtain ⟨g,_,rfl⟩ := mem_image.mp hl
  exact DomainLog.length_request _ _

theorem digest_away (d : Digest) : digestBytes d ∉ keys := by
  intro h
  have e := key_length h
  rw [show (digestBytes d).size = 32 from d.size_toArray] at e
  exact (by decide : (32:Nat) ≠ 16) e

theorem more_away (l : Layer) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [more,Away]; trivial
  | succ n ih =>
    rw [more,Away]
    exact ⟨digest_away d,fun a => ih _ _⟩

theorem test_away (l : Layer) (S : Finset Nat) (d : Digest) : Away (test l S d) := by
  unfold test draw
  split
  · exact more_away ..
  · rw [Away]; trivial

theorem testMc_away (l : Layer) (H : Nat) (S : Finset Nat) (d : Digest) : Away (testMc l H S d) := by
  unfold testMc draw
  split
  · exact more_away ..
  · rw [Away]; trivial

theorem pair_away (price : Nat) (bad : Finset (E2 × E2)) (a : Digest) :
    Away (pair price bad a) := by
  rw [pair,Away,ByteArray.append_empty]
  exact ⟨digest_away a,fun _ => by rw [Away]; trivial⟩

theorem advance_away (q : ByteArray) (a : Digest) {x : Future} (h : Away x) :
    Away (advance q a x) := by
  cases x with
  | done => exact h
  | ask k f =>
    rw [advance]
    split
    · rw [Away] at h; exact h.2 a
    · exact h

theorem track_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a)) (L : Log) :
    ∀ x ∈ track p L, Away x := by
  induction L using List.reverseRecOn with
  | nil => simp [track,List.reverseRecOn]
  | append_singleton L e ih =>
    obtain ⟨q,a⟩ := e
    rw [track_add]
    split
    · simp
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ok ..
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact advance_away _ _ (ih _ hy)

theorem separate_of_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a))
    (skip : ∀ L q a, q ∈ keys → p.issue L q a = .done false) : Separate p := by
  intro L q a hq
  have stay : (track p L).map (advance q a) = track p L := by
    refine (List.map_congr_left (f := advance q a) (g := id) (l := track p L) ?_).trans (List.map_id _)
    intro x hx
    have away := track_away p ok L x hx
    cases x with
    | done => rfl
    | ask k f =>
      rw [Away] at away
      rw [advance,ite_eq_right (show q ≠ k from fun e => away.1 (e ▸ hq))]
      rfl
  unfold capital
  rw [track_add]
  split
  · simp [totalRisk]
  · simp [stay,skip _ _ _ hq,totalRisk,risk]

end
end Packed674.Machine.Future

end ScopePackedSeparate

section ScopePackedVariable


namespace Packed674.Machine
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
noncomputable section

local notation "N" => ((2 : ℝ≥0)^256)

-- The rate can depend on the revealed domain. Its conditional mean is
-- unchanged by a fresh query, even when the next query is adaptive.
theorem variable_bound {α : Type} (μ rate : Log → ℝ≥0) (B : α → Log → Prop)
    (step : ∀ L q, L.length < logCap → μ L < 1 → q ∉ L.map Prod.fst →
      ∑ a : Digest, μ (L ++ [(q,a)]) ≤ (μ L + rate L) * N)
    (avg : ∀ L q, q ∉ L.map Prod.fst → N⁻¹ * ∑ a : Digest, rate (L ++ [(q,a)]) = rate L)
    (final : ∀ x L, B x L → L.length ≤ logCap → 1 ≤ μ L) :
    ∀ (p : OProg α) (n : ℕ) (L : Log), (∀ H, Consistent H L → (p.queries H).length ≤ n) →
      L.length + n ≤ logCap → prob B p L ≤ μ L + n * rate L
  | .ret x, n, L, _, hlen => ind_le fun hb => (final x L hb (by omega)).trans le_self_add
  | .query q c, 0, L, h, _ => (bound_zero h).elim
  | .query q c, n+1, L, h, hlen => by
    by_cases small : μ L < 1
    · simp only [prob]
      cases hf : L.find? (fun e => decide (e.1 = q)) with
      | some e =>
        exact (variable_bound μ rate B step avg final _ _ _ (bound_found hf h) (by omega)).trans
          (by gcongr; omega)
      | none =>
        have fresh := find_none_fresh hf
        apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          variable_bound μ rate B step avg final _ n _ (bound_fresh hf h a) (by simp; omega)) zero_le)
        rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_add,mul_left_comm _ (n:ℝ≥0),avg L q fresh]
        apply (add_le_add (mul_le_mul_of_nonneg_left (step L q (by omega) small fresh) zero_le) le_rfl).trans
        rw [mul_comm _ N,inv_mul_cancel_left₀ (by positivity)]
        push_cast
        exact le_of_eq (by ring)
    · exact (prob_le_one B _ _).trans ((le_of_not_gt small).trans le_self_add)

def jointRate (L : Log) : ℝ≥0 := maskRate L + (fullBadCount : ℝ≥0) / 2^256

theorem joint_average (L : Log) (q : ByteArray) (h : q ∉ L.map Prod.fst) :
    N⁻¹ * ∑ a : Digest, jointRate (L ++ [(q,a)]) = jointRate L := by
  unfold jointRate
  rw [Finset.sum_add_distrib,mul_add,mask_martingale L q h,avg_const]

structure MaskLaw (f : Log → ℝ≥0) : Prop where
  empty : f [] = 0
  step : ∀ L q, L.length < logCap → ¬ FullBad L → f L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then maskRate L else 0) * 2^256

open Multiproof.TruncatedMerkle (satisfying)
theorem mask_step {f : Log → ℝ≥0} (law : MaskLaw f) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (h : joint f L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, joint f (L ++ [(q,a)]) ≤
      (joint f L + jointRate L) * 2^256 := by
  obtain ⟨hf,ht,_⟩ := joint_small h
  have hb : (∑ a : Digest, if FullBad (L ++ [(q,a)]) then (1 : ℝ≥0) else 0) ≤
      (fullBadCount : ℝ≥0) := by
    rw [Finset.sum_boole]
    exact_mod_cast full_bad_step_frac hf hq hl
  have hi : ∑ a : Digest, clean sumT4Opt (L ++ [(q,a)]) ≤
      (sumT4Opt L + if Quiet L q then 0 else maskRate L) * 2^256 := by
    split
    · next hu =>
      rw [add_zero]
      calc
        _ ≤ ∑ _ : Digest, sumT4Opt L := by
          refine Finset.sum_le_sum fun a _ => ?_
          unfold clean
          split
          · exact zero_le
          next ha => exact sumT4Opt_le_of_no_new hf ha hq (hu a)
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
            Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    · exact (sumT4Opt_step L q hf hq).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le)
  have eq : ∀ M, joint f M = (if FullBad M then 1 else 0) + clean f M + clean sumT4Opt M := by
    intro M; unfold joint clean; split <;> simp
  simp_rw [eq (L ++ _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine (add_le_add (add_le_add hb (law.step L q hl hf ht hq)) hi).trans ?_
  simp only [jointRate,joint,ite_eq_right hf,add_mul,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  split <;> exact le_of_eq (by ring)


end
end Packed674.Machine

end ScopePackedVariable

section ScopePackedSites



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

-- No suffix of the log, machine state or proof is an input to this set.
def sites (k : Fin 3) (pre : Log) (root : Digest) (x : Position k → Word)
    (cs : Array (FE2 × FE2)) (P : E2[X]) : Finset (Position k) :=
  univ.filter fun j => ∃ row, (tree k).prefixRow pre root j.val = some row ∧
    RowFold.result (x j) cs row = P.eval (embed (x j))

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L}
  {root : Digest} {x : Position k → Word} {cs : Array (FE2 × FE2)} {P : E2[X]}

theorem sites_hit {j : Position k}
    (mem : j ∈ sites k (L.take r.cutoff) root x cs P) :
    readable k r root j ∧ RowFold.result (x j) cs (rawRow k r root j) = P.eval (embed (x j)) := by
  obtain ⟨row,hit,eq⟩ := (mem_filter.mp mem).2
  simp [readable,rawRow,hit,eq]

theorem sites_hidden (M : Mem) :
    let S := sites k (L.take r.cutoff) root x cs P
    S \ S.filter (fun j => present k r root M j = true) =
      S.filter (fun j => DomainLog.point M k.val j.val = none) := by
  dsimp only
  ext j
  by_cases m : j ∈ sites k (L.take r.cutoff) root x cs P
  · simp [present,m,(sites_hit (r := r) m).1]
  · simp [m]

theorem sites_opened (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Position k) {row : ByteArray} (op : (tree k).Opened root (L.take r.cutoff) j.val row)
    (clear : (tree k).Clear r root j.val)
    (eq : RowFold.result (x j) cs row = P.eval (embed (x j))) :
    j ∈ sites k (L.take r.cutoff) root x cs P :=
  mem_filter.mpr ⟨mem_univ _,row,raw_eq s hs st j (reads_of_opened _ r _ _ _ op clear),eq⟩

end
end Packed674.Machine

end ScopePackedSites

section ScopePackedVector


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6.Balanced
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

abbrev Draw (n : Nat) := Fin n → Digest

def Recorded (L : Log) (q : ByteArray) : {n : Nat} → Draw n → Prop
  | 0, _ => True
  | _+1, x => (q,x 0) ∈ L ∧ Recorded L (digestBytes (x 0)) (Fin.tail x)

-- Sections of a bad event after fixing its first digest (#901 CombinedCert).
def sectionAt {n : Nat} (A : Finset (Draw (n+1))) (d : Digest) : Finset (Draw n) :=
  univ.filter fun y => Fin.cons (α := fun _ => Digest) d y ∈ A

theorem section_sum {n : Nat} (A : Finset (Draw (n+1))) :
    ∑ d, (sectionAt A d).card = A.card := by
  let e : (Digest × Draw n) ≃ Draw (n+1) := Fin.consEquiv (fun _ => Digest)
  let f := fun x : Draw (n+1) => if x ∈ A then 1 else 0
  have eq := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at eq
  simpa only [e,f,sectionAt,← sum_filter,sum_const,smul_eq_mul,mul_one,
    filter_mem_eq_inter,univ_inter,Fin.consEquiv,Equiv.coe_fn_mk] using eq

def follow : {n : Nat} → Finset (Draw n) → Digest → Future
  | 0,A,_ => .done (decide (A.Nonempty))
  | _+1,A,d => .ask (digestBytes d) fun b => follow (sectionAt A b) b

def vector {n : Nat} (A : Finset (Draw (n+1))) (a : Digest) := follow (sectionAt A a) a

theorem follow_away {n : Nat} (A : Finset (Draw n)) (d : Digest) : Away (follow A d) := by
  induction n generalizing d with
  | zero => rw [follow,Away]; trivial
  | succ n ih => rw [follow,Away]; exact ⟨digest_away _,fun a => ih _ a⟩

theorem follow_mass {n : Nat} (A : Finset (Draw n)) (d : Digest) :
    (follow A d).risk * (2^256)^n = (A.card : ℝ≥0) := by
  induction n generalizing d with
  | zero =>
    have h : A.card ≤ 1 := (card_le_univ A).trans (by simp [Draw])
    by_cases ha : A.Nonempty
    · have h' := card_pos.mpr ha
      simp [follow,risk,ha,show A.card = 1 by omega]
    · simp [follow,risk,not_nonempty_iff_eq_empty.mp ha]
  | succ n ih =>
    rw [follow,risk,pow_succ _ n,mul_comm ((2^256 : ℝ≥0)^n),← mul_assoc,
      div_mul_cancel₀ _ (by norm_num),sum_mul]
    simp only [ih,← Nat.cast_sum,section_sum]

theorem vector_mass {n : Nat} (A : Finset (Draw (n+1))) :
    (∑ a, (vector A a).risk) * (2^256)^n = (A.card : ℝ≥0) := by
  rw [sum_mul]
  simp only [vector,follow_mass,← Nat.cast_sum,section_sum]

end
end Packed674.Machine.Future

end ScopePackedVector

section ScopePackedMaskKS

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open Multiproof.TruncatedMerkle (satisfying)
open CombinedCert Lvm.Nb
open scoped NNReal
open Classical
noncomputable section

theorem prob_legacy_load {α : Type} (G : OProg α) (n : ℕ)
    (hG : ∀ H, (G.queries H).length ≤ n) (_hn : n ≤ logCap) :
    prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141 := by
  by_cases hn0 : n = 0
  · subst hn0
    cases G with
    | ret x => simp [prob, ind, not_badOff_nil]
    | query q c =>
      exfalso; obtain ⟨H, hH⟩ := exists_consistent []
      exact Nat.not_succ_le_zero _ (hG H)
  · have h1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (show 1 ≤ n by omega)
    have hP := prob_badPow_le G
    have hL0 := prob_badLoad0_le G
    have hL1 := prob_badLoad1_le G
    have hu1 : prob (fun _ L => BadOff L) G [] ≤
        prob (fun _ L => BadPow L) G [] +
        (prob (fun _ L => BadLoad0 L) G [] + prob (fun _ L => BadLoad1 L) G []) := by
      refine (prob_or_le _ _ G []).trans (add_le_add le_rfl ?_)
      exact prob_or_le _ _ G []
    refine hu1.trans ?_
    refine (add_le_add hP (add_le_add hL0 hL1)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 bot_le)
    rw [one_mul, ← NNReal.coe_le_coe]; push_cast; norm_num

def LoadBudget (off : Log → Prop) : Prop :=
  ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
    prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 140

theorem packed_rate : (2 : ℝ≥0)⁻¹ ^ 140 + jointRate [] ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  unfold jointRate
  apply (add_le_add le_rfl (add_le_add mask_initial le_rfl)).trans
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [fullBadCount, logCap]

theorem variable_ks {off : Log → Prop} (load : LoadBudget off) {f : Log → ℝ≥0} (law : MaskLaw f)
    {R : Digest → Wit → Prop} {V' : Digest → Proof → OProg Bool}
    {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ off L → joint f L < 1 →
      (V' c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R V' E' ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => (V' x.1 x.2).bind fun _ => .ret x
  set n := Q + qV
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    (V' x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => off L) G [] +
      prob (fun x L => ¬ off L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : off L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 140 :=
    load G n hG hQ
  have h2 := variable_bound (joint f) jointRate (fun x L => ¬ off L ∧ Win x L)
    (mask_step law) joint_average
    (fun x L ⟨hno,hacc,hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
    G n [] (fun H _ => hG H) (by simpa using hQ)
  rw [show joint f [] = 0 by simp [joint,not_fullBad_nil,law.empty,sumT4Opt_nil],zero_add] at h2
  apply (hsplit.trans (add_le_add h1 h2)).trans
  rw [← mul_add]
  simpa only [n,Nat.cast_add] using mul_le_mul_of_nonneg_left packed_rate (zero_le : (0:ℝ≥0) ≤ n)

def MaskExtraction (off : Log → Prop) (terminal : XIR) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c π, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    isS π = true → Cert.isB π = true → V.flagB = true → highGuard π = true →
    (Front.verify vk c π).runLog L = some true →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c π L →
        decodeWit (semXIR (extractorInput c π L).toArray terminal
          (initStFinal (extractorInput c π L))).o.toList = some w)

theorem mask_ks {off : Log → Prop} (load : LoadBudget off) (terminal : XIR) (vk : Digest) {f : Log → ℝ≥0}
    (law : MaskLaw f) (extract : MaskExtraction off terminal f vk) :
    KS (Rel (accV succinct vk)) (Vwith succinct vk)
      (extractor terminal (accV succinct)) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks load law ?_ ?_
  · intro H c π
    have h := queries H vk c π
    rw [verifier,VTw.VwithS_eq,VTw.VwithT_eq] at h
    exact h
  intro L c π hl ho hμ hacc
  obtain ⟨hf,ht,hi⟩ := joint_small hμ
  cases hs : isS π
  · obtain ⟨w, hw, hr⟩ := V_W_runLog succinct vk c π hs hacc
    exact ⟨w, by rw [witness_branch _ _ c π L hs, hw], hr⟩
  rw [V_S succinct vk c π hs] at hacc
  cases hb : Cert.isB π
  · rw [inner_unchanged vk c π hb,CombinedWire.VScFinal_notB vk c π hb] at hacc
    exact inner4_branch_extract terminal hl hf hi hs hb hacc
  · unfold succinct at hacc
    rw [ite_eq_left hb] at hacc
    split at hacc
    · next hg =>
      obtain ⟨flag,pos,key,guarded⟩ := hg
      obtain ⟨w,hw,hm⟩ := extract L c π hl ho hf ht hs hb flag guarded (limit_accept L _ _ hacc)
      by_cases hd : InDomFinal c π L
      · refine ⟨w,?_,hw⟩
        rw [extractor,ite_eq_left hs,ite_eq_left hd,
          terminal_den _ _ hs hb pos (lt_of_le_of_lt hd.1 (by unfold outCap; decide))]
        exact hm hd
      · rw [extractor,ite_eq_left hs,ite_eq_right hd,hdrKeyFinal,ite_eq_left hb,key]
        exact search_spec_acc (fun _ _ hp => sFits_accV_final hp) ⟨w,hw⟩
    · simp [OProg.runLog] at hacc

end
end Packed674.Machine

end ScopePackedMaskKS
