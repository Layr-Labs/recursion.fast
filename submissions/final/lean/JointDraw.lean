import JointPrice
import PackedBundle0345

/- Specialize the digest counting and conditional-risk arguments of
PackedBundle0328 and PackedBundle0343 to the executable ragged domains. -/
namespace Packed674.Columns14.Trial
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Machine
open Layer (firstBytes digitAt digit40 digits_inj first_get first_tail little_inj)
open Machine.Future (inside risk supported_sum)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def bucket (l : Layer) := (2^40 + (sites l) - 1)/(sites l)

def digits (l : Layer) (S : Finset Nat) :=
  univ.filter fun k : Fin (2^40) => k.val * (sites l) / 2^40 ∈ S

theorem digits_card (l : Layer) (S : Finset Nat) : (digits l S).card ≤ S.card * (bucket l) := by
  have pos : 0 < (bucket l) := by cases l <;> decide
  let f : ↥(digits l S) → ↥S × Fin (bucket l) := fun x =>
    (⟨x.val.val * (sites l) / 2^40,(mem_filter.mp x.property).2⟩,
      ⟨x.val.val % (bucket l),Nat.mod_lt _ pos⟩)
  have inj : Function.Injective f := by
    intro x y he
    have same := congrArg (fun p => p.1.val) he
    have low := congrArg (fun p => p.2.val) he
    simp only [f] at same low
    apply Subtype.ext
    apply Fin.ext
    generalize x.val.val = a at same low ⊢
    generalize y.val.val = b at same low ⊢
    cases l <;> norm_num [bucket,sites] at same low <;> omega
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj

def block (l : Layer) (S : Finset Nat) (n : Nat) :=
  univ.filter fun d : Digest => ∀ j < n, digit40 ⟨d.toArray⟩ j * (sites l) / 2^40 ∈ S

theorem block_card (l : Layer) (S : Finset Nat) (n : Nat) (fit : 5*n ≤ 32) :
    (block l S n).card ≤ (S.card*(bucket l))^n * 256^(32-5*n) := by
  let f : ↥(block l S n) → (Fin n → ↥(digits l S)) × (Fin (32-5*n) → Fin 256) := fun d =>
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
def firstBlockAt (l : Layer) (limit : Nat) (S : Finset Nat) :=
  univ.filter fun d : Digest => Wire.ticket d < limit ∧
    ∀ j < 4, digit40 (firstBytes d) j * (sites l) / 2^40 ∈ S

theorem first_card_at (l : Layer) (limit : Nat) (S : Finset Nat) :
    (firstBlockAt l limit S).card ≤ (S.card*(bucket l))^4 * limit * 256^4 := by
  let f : ↥(firstBlockAt l limit S) → ((Fin 4 → ↥(digits l S)) × Fin limit) × (Fin 4 → Fin 256) :=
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

def more (l : Layer) (bad : List Nat → Prop) : Nat → Digest → List Nat → Future
  | 0,_,ps => .done (decide (bad (ps.take (queries l))))
  | n+1,d,ps => .ask (digestBytes d) fun b =>
      more l bad n b (ps ++ positions l ⟨b.toArray⟩ 6)

def capacity (l : Layer) (m : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,k =>
    let used := min 6 ((queries l)-k)
    (m*(bucket l))^used * 256^(32-5*used) * capacity l m n (k+6)

theorem position_mem {l : Layer} {S : Finset Nat} {b : ByteArray} {n k : Nat}
    (h : inside S ((positions l b n).take k)) :
    ∀ j < min n k, digit40 b j * (sites l) / 2^40 ∈ S := by
  intro j hj
  apply h
  have len : (positions l b n).length = n := by simp [positions]
  refine List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take,len]; omega,?_⟩
  simp [List.getElem_take,positions,digit40]

theorem more_mass (l : Layer) (S : Finset Nat) (n : Nat) (d : Digest) (ps : List Nat) :
    (more l (inside S) n d ps).risk * (2^256)^n ≤
      if inside S (ps.take (queries l)) then (capacity l S.card n ps.length : ℝ≥0) else 0 := by
  induction n generalizing d ps with
  | zero => simp only [more,risk,decide_eq_true_eq,pow_zero,mul_one,capacity,Nat.cast_one,le_refl]
  | succ n ih =>
    rw [more,risk,pow_succ _ n,mul_comm ((2^256 : ℝ≥0)^n),← mul_assoc,div_mul_cancel₀ _ (by norm_num),sum_mul]
    let r := min 6 ((queries l)-ps.length)
    let T := block l S r
    let C : ℝ≥0 := capacity l S.card n (ps.length+6)
    have step (b : Digest) :
        (more l (inside S) n b (ps ++ positions l ⟨b.toArray⟩ 6)).risk * (2^256)^n ≤
        if inside S (ps.take (queries l)) ∧ b ∈ T then C else 0 := by
      apply (ih b _).trans
      rw [List.take_append]
      split
      next h =>
        have left : inside S (ps.take (queries l)) := fun p hp => h _ (List.mem_append_left _ hp)
        have right : inside S ((positions l ⟨b.toArray⟩ 6).take ((queries l)-ps.length)) :=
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
        ((S.card*(bucket l))^r * 256^(32-5*r) : Nat)) C
    next no =>
      apply (sum_le_sum (s := univ) (fun b _ => step b)).trans
      simp [no]

def extra (l : Layer) := if l == .last then 1 else 2

def drawFuture (l : Layer) (S : Finset Nat) (d : Digest) : Future :=
  if Wire.ticket d < ticket l then
    more l (inside S) (extra l) d (positions l (firstBytes d) 4)
  else .done false

def massBound (l : Layer) (m : Nat) :=
  (m * bucket l)^4 * ticket l * 256^4 * capacity l m (extra l) 4

theorem draw_mass (l : Layer) (S : Finset Nat) :
    (∑ a : Digest, (drawFuture l S a).risk) * (2^256)^(extra l) ≤
      (massBound l S.card : ℝ≥0) := by
  rw [sum_mul]
  let C : ℝ≥0 := capacity l S.card (extra l) 4
  apply le_trans (b := ((firstBlockAt l (ticket l) S).card : ℝ≥0)*C)
  · apply supported_sum
    intro a
    unfold drawFuture
    split
    next paid =>
      apply (more_mass l S (extra l) a (positions l (firstBytes a) 4)).trans
      split
      next h =>
        have r : min 4 (queries l) = 4 := by cases l <;> decide
        have h₄ := position_mem h
        rw [r] at h₄
        have ha : a ∈ firstBlockAt l (ticket l) S := mem_filter.mpr ⟨mem_univ _,paid,h₄⟩
        rw [ite_eq_left ha]
        simp [positions,C]
      next => exact zero_le
    next => simp [risk]
  · rw [massBound,Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast first_card_at l (ticket l) S :
      ((firstBlockAt l (ticket l) S).card : ℝ≥0) ≤ ((S.card*bucket l)^4*ticket l*256^4 : Nat)) C


/-- The unused bytes of the ticket and continuation digests cancel
exactly. The last continuation contributes 5, 2 and 5 positions. -/
theorem mass_eq (l : Layer) (m : Nat) :
    massBound l m * 2^(64 + 40*queries l) =
      ticket l * (m * bucket l)^queries l * (2^256)^(extra l+1) := by
  cases l <;> norm_num [massBound,capacity,queries,extra] <;> ring

theorem mass_price (l : Layer) (m H : Nat)
    (size : m ≤ JointPrice.agree (JointPrice.index l) + 20 + H) :
    let a := JointPrice.agree (JointPrice.index l) + 20
    massBound l m * 2^139 * a^queries l ≤
      1895 * (2^256)^(extra l+1) * (a+H)^queries l := by
  dsimp only
  have h := JointPrice.excess (JointPrice.index l) m H size
  obtain ⟨n,q,t,_⟩ := JointPrice.reader_prices l
  have b : bucket l = JointPrice.preimages (JointPrice.index l) := by
    unfold bucket JointPrice.preimages
    rw [n]
  rw [← t,← b,← q] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(64+40*queries l) by positivity)
  have he := mass_eq l m
  generalize JointPrice.agree (JointPrice.index l) + 20 = a at *
  calc
    _ = massBound l m * 2^(64+40*queries l) * 2^139 * a^queries l := by ring
    _ = ticket l * (m*bucket l)^queries l * 2^139 * a^queries l *
          (2^256)^(extra l+1) := by rw [he]; ring
    _ ≤ _ := (Nat.mul_le_mul_right ((2^256)^(extra l+1)) h).trans (le_of_eq (by ring))
open Machine.Future (run run_answer run_done)
variable {l : Layer} {pre tail : Log} {q : ByteArray} {a : Digest}

theorem more_run (bad : List Nat → Prop) (n : Nat) (ps : List Nat) {out : List Nat} {last : Digest}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (h : (morePositions l n a ps).runLog ((pre ++ [(q,a)]) ++ tail) = some (out,last)) :
    run (more l bad n a ps) tail = .done (decide (bad out)) := by
  induction n generalizing pre tail q a ps with
  | zero =>
    rw [morePositions,OProg.runLog] at h
    cases h
    rw [more,run_done]
  | succ n ih =>
    rw [morePositions] at h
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

theorem draw_run (S : Finset Nat) {out : List Nat} {last state : Digest} {nonce : ByteArray}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (hq : q = digestBytes state ++ nonce)
    (h : (trialDraw l state nonce).runLog ((pre ++ [(q,a)]) ++ tail) = some (some (out,last))) :
    run (drawFuture l S a) tail = .done (decide (inside S out)) := by
  subst q
  unfold trialDraw at h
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
      unfold drawFuture
      rw [ite_eq_left (show Wire.ticket a < ticket l from paid)]
      exact more_run (inside S) _ _ clean hv
    next => cases hb
  next => cases h


def allowance (l : Layer) := JointPrice.agree (JointPrice.index l) + 20

def multiplier (l : Layer) (H : Nat) : ℝ≥0 :=
  (((allowance l + H : Nat) : ℝ≥0) / allowance l) ^ queries l

theorem draw_price (l : Layer) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    ∑ a : Digest, (drawFuture l S a).risk ≤
      Binding.εDraw * multiplier l H * 2^256 := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256 : ℝ≥0)^(extra l) by positivity)
  refine (draw_mass l S).trans ?_
  have pos : (0 : ℝ≥0) < allowance l := by
    exact_mod_cast (show 0 < allowance l by unfold allowance; omega)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < 2^139 * (allowance l : ℝ≥0)^queries l by positivity)
  have h : (massBound l S.card : ℝ≥0) * 2^139 * (allowance l : ℝ≥0)^queries l ≤
      1895 * (2^256)^(extra l+1) * (((allowance l + H : Nat) : ℝ≥0))^queries l := by
    exact_mod_cast mass_price l S.card H size
  rw [← mul_assoc]
  refine h.trans (le_of_eq ?_)
  unfold Binding.εDraw multiplier
  rw [div_pow, inv_pow, pow_succ _ (extra l)]
  field_simp

open Machine.Future (Away digest_away)

theorem more_away (l : Layer) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [more,Away]; trivial
  | succ n ih =>
    rw [more,Away]
    exact ⟨digest_away d,fun a => ih _ _⟩

def charge (l : Layer) (H : Nat) := Binding.εDraw * (multiplier l H - 1)

theorem cost_split (l : Layer) (H : Nat) :
    Binding.εDraw * multiplier l H = Binding.εDraw + charge l H := by
  have pos : (0 : ℝ≥0) < allowance l := by
    exact_mod_cast (show 0 < allowance l by unfold allowance; omega)
  have ge : 1 ≤ multiplier l H := by
    unfold multiplier
    refine one_le_pow₀ ((one_le_div pos).mpr ?_)
    exact_mod_cast Nat.le_add_right (allowance l) H
  unfold charge
  rw [mul_tsub, mul_one, add_tsub_cancel_of_le (le_mul_of_one_le_right zero_le ge)]

/-- A plan can depend on the previously exposed log. The size proof is
needed at construction so no overlarge set is silently accepted. -/
def drawTest (l : Layer) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    Machine.Test where
  run := drawFuture l S
  excess := charge l H
  cost _ _ _ _ := by
    refine (draw_price l H S size).trans ?_
    rw [cost_split]
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) zero_le
    unfold Binding.εDraw Lvm6.Inner4Ary.Whir4Ext.ε4_nn
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Lvm6.Inner4Ary.epsIBNum4_120]
  away d := by
    unfold drawFuture
    split
    · exact more_away ..
    · rw [Away]; trivial
end
end Packed674.Columns14.Trial
