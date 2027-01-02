import JointPrice
import PackedBundle0345
import JointBinding
import PackedNodeReplay
section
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
end
section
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
def load (l : Layer) (_ : Nat) := passing l
theorem load_price {l : Layer} {i : Nat} (_hi : i ∈ band l) :
    load l i.log2 * 2^139 ≤ 295 * 2^(mchgBitWidth (Columns14.Trial.width l i)) := by
  let floor : Layer → Nat := fun t => if t = .first then 229 else if t = .middle then 230 else 232
  have hw : floor l ≤ mchgBitWidth (Columns14.Trial.width l i) := by
    unfold Columns14.Trial.width
    dsimp only
    split
    · cases l <;> decide
    · by_cases hr : Columns14.Trial.depth l - i.log2 < 16
      · have bounds (t : Layer) : ∀ r : Fin 16, floor t ≤ mchgBitWidth (BitGrade.grade t.idx r) := by
          cases t <;> decide +kernel
        exact bounds l ⟨_,hr⟩
      · rw [BitGrade.grade, ite_eq_right (by omega)]
        cases l <;> decide
  have h : passing l * 2^139 ≤ 295 * 2^(floor l) := by cases l <;> decide +kernel
  exact h.trans (Nat.mul_le_mul_left 295 (Nat.pow_le_pow_right (by decide) hw))
theorem fiber_price {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    (satisfying fun a => trimMchg (Columns14.Trial.width l i) a ∈ s).card * 2^139 ≤ 295 * 2^256 := by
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
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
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
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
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
          simpa only [Nat.cast_ofNat] using
            (Packed674.JointLate.pool_rate (L := L) (JointBinding.canonical (tree ⟨t,h.1⟩)) hi)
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
theorem charge_eq (l : Layer) (L : Log) :
    charge l (truncHitWeight l.idx L) = treeExcess l.idx L := by
  unfold charge multiplier treeExcess bankMult
  rw [allowance_eq,count_eq]
  rfl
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
  rw [charge_eq]
  exact treeExcess_le_logExcess (by cases l <;> decide) L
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
end
