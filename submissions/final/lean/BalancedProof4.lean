import BalancedProof3

namespace Lvm6.Balanced.Adaptive
open Finset Deferred
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Joint draw of a fold challenge and the fresh sample coordinates. -/
def progressFiber (shift : α → γ → δ) (badNext : β → Finset δ) (a : α) : Finset (β × γ) :=
  univ.filter fun x => shift a x.2 ∈ badNext x.1

def progressHeavy (shift : α → γ → δ) (badNext : β → Finset δ) (p : ℝ≥0) : Finset α :=
  univ.filter fun a => p < density (progressFiber shift badNext a)

omit [Fintype δ] in
/-- Count each bad successor with its full multiplicity in the previous
sample coordinates and fresh coordinates, before conditioning on a fold. -/
theorem progress_count (shift : α → γ → δ) (badNext : β → Finset δ) (C : Nat)
    (uniform : ∀ S : Finset δ, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ S).card =
      S.card * C) :
    (∑ a, (progressFiber shift badNext a).card) = ∑ b, (badNext b).card * C := by
  calc
    _ = ∑ b, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ badNext b).card := by
      simp only [progressFiber,card_filter,Fintype.sum_prod_type]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun b _ => uniform (badNext b)

variable [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]

/-- Markov bound on previous sample states with excessive conditional
transition probability. Each challenge may have its own successor set. -/
theorem progress_mass (shift : α → γ → δ) (badNext : β → Finset δ) (C : Nat)
    (r p : ℝ≥0)
    (uniform : ∀ S : Finset δ, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ S).card =
      S.card * C)
    (size : Fintype.card α * Fintype.card γ = Fintype.card δ * C)
    (bound : ∀ b, density (badNext b) ≤ r) (pos : 0 < p) :
    density (progressHeavy shift badNext p) ≤ r / p := by
  have posBC : (0 : ℝ≥0) < Fintype.card (β × γ) := by exact_mod_cast Fintype.card_pos
  have posD : (0 : ℝ≥0) < Fintype.card δ := by exact_mod_cast Fintype.card_pos
  have posA : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have high : (∑ a, density (progressFiber shift badNext a)) ≤ (Fintype.card α : ℝ≥0) * r := by
    unfold density
    rw [← sum_div,← Nat.cast_sum,progress_count shift badNext C uniform]
    apply (div_le_iff₀ posBC).mpr
    have per (b : β) : ((badNext b).card : ℝ≥0) * C ≤ r * Fintype.card δ * C :=
      mul_le_mul_of_nonneg_right
        ((div_le_iff₀ posD).mp (bound b)) bot_le
    simp only [Nat.cast_sum,Nat.cast_mul]
    refine (sum_le_sum (fun b _ => per b)).trans_eq ?_
    have scale : (Fintype.card α : ℝ≥0) * Fintype.card γ = (Fintype.card δ : ℝ≥0) * C := by
      exact_mod_cast size
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,
      mul_assoc r (Fintype.card δ : ℝ≥0) (C : ℝ≥0),← scale]
    ring
  have low : ((progressHeavy shift badNext p).card : ℝ≥0) * p ≤
      ∑ a, density (progressFiber shift badNext a) := by
    calc
      _ = ∑ _a ∈ progressHeavy shift badNext p, p := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ a ∈ progressHeavy shift badNext p, density (progressFiber shift badNext a) :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bot_le)
  apply (le_div_iff₀ pos).mpr
  rw [density,div_mul_eq_mul_div]
  exact (div_le_iff₀ posA).mpr
    ((low.trans high).trans_eq (mul_comm _ _))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)
open scoped NNReal
open Deferred (density)
variable {k j : Nat}

theorem union_density {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) :
    density (S ∪ T) ≤ density S + density T := by
  unfold density
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le S T)) bot_le

theorem pair_product {α : Type} [Fintype α] [Nonempty α] (S : Finset ChallengePair) :
    density (S ×ˢ (univ : Finset α)) = (S.card : ℝ≥0) / 2^256 := by
  unfold density
  rw [card_product,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)]
  rw [Fintype.card_prod,card_E2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← pow_add]

variable (Q : Wd E2 n (m+2)) (A d : Nat) (t : Nat)
    (next : ChallengePair → Finset (ProbeVector m (k+j))) (p : ℝ≥0)

def riskyStep : Finset (ProbeVector (m+1) k) :=
  riskySeeds dom Q A d t k ∪ progressHeavy (probeShift (j := j)) next p

theorem step_rate (L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pos : 2 * Fintype.card E2 < t)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L)
    (r : ℝ≥0) (bound : ∀ b, density (next b) ≤ r) (pp : 0 < p) :
    density (riskyStep dom Q A d t next p) ≤ seedRate d (m+1) k L t + r / p := by
  refine (union_density _ _).trans (add_le_add (risky_rate dom Q A d t k L big size pos cap) ?_)
  refine progress_mass _ next (Fintype.card E2 ^ k) r p ?_ ?_ bound pp
  · intro S
    rw [← shift_preimage_card m k j S]
    congr 1
    ext x
    simp only [shiftPreimage,mem_filter]
  have eq := Fintype.card_congr (probeShiftEquiv m k j)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α := Fin k) (β := E2),
    Fintype.card_fin] at eq
  exact eq

def transitionLoss (immediate : Finset ChallengePair) (z : ProbeVector (m+1) k) :
    Finset (ChallengePair × ProbeVector m j) :=
  (immediate ×ˢ univ) ∪ progressFiber probeShift next z

theorem transition_rate (W : Tup E2 (m+2) →ₗ[E2] E2) (σ : E2)
    (B : Tup E2 (m+2) → Prop) (r : RoundData) {z : ProbeVector (m+1) k}
    (safe : z ∉ riskyStep dom Q A d t next p) (reads : ∀ i, readAt r (z i)) :
    density (transitionLoss next (roundLoss dom Q W σ A d B r) z) ≤
      (t : ℝ≥0) / 2^256 + p := by
  rw [riskyStep,mem_union,not_or] at safe
  refine (union_density _ _).trans (add_le_add ?_ ?_)
  · rw [pair_product]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (safe_loss dom Q A d safe.1 reads).le) bot_le
  · exact le_of_not_gt (fun h => safe.2 (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem transition_clear (immediate : Finset ChallengePair) (z : ProbeVector (m+1) k)
    (a : ChallengePair) (w : ProbeVector m j)
    (clear : (a,w) ∉ transitionLoss next immediate z) :
    a ∉ immediate ∧ probeShift z w ∉ next a := by
  simpa only [transitionLoss,progressFiber,mem_union,mem_product,mem_univ,and_true,
    mem_filter,true_and,not_or] using clear

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)
open scoped NNReal
open Deferred (density)

/-- m lane variables remain after this fold, with k live probes.
A block ends before the next independent seed or at the terminal fold. -/
inductive ProbePath : Nat → Nat → Type where
  | last {m k : Nat} (c : Nat) : ProbePath m k
  | step {m k : Nat} (j c g : Nat) (tail : ProbePath m (k+j)) : ProbePath (m+1) k

namespace ProbePath

def cutoff (c : Nat) := (c+2) * Fintype.card E2
def reserve (g : Nat) : ℝ≥0 := g / (Fintype.card E2 : ℝ≥0)

def mass (d L : Nat) : {m k : Nat} → ProbePath m k → ℝ≥0
  | m,k,.last c => seedRate d m k L (cutoff c)
  | m+1,k,.step _ c g tail => seedRate d (m+1) k L (cutoff c) + mass d L tail / reserve g

def valid : {m k : Nat} → ProbePath m k → Prop
  | _,_,.last c => 0 < c
  | _,_,.step _ c g tail => 0 < c ∧ 0 < g ∧ valid tail

def lists (d L : Nat) : {m k : Nat} → ProbePath m k → Wd E2 n (m+1) → Nat → Prop
  | _,_,.last _,Q,A => ∀ a, (foldList dom Q A d a).card ≤ L
  | _,_,.step _ _ _ tail,Q,A => (∀ a, (foldList dom Q A d a).card ≤ L) ∧
      ∀ a : ChallengePair, lists d L tail (foldQ dom a.1 a.2 Q) (A+1)

def bad (d : Nat) : {m k : Nat} → ProbePath m k → Wd E2 n (m+1) → Nat →
    Finset (ProbeVector m k)
  | _,k,.last c,Q,A => riskySeeds dom Q A d (cutoff c) k
  | _,_,.step _ c g tail,Q,A => riskyStep dom Q A d (cutoff c)
      (fun a => bad d tail (foldQ dom a.1 a.2 Q) (A+1)) (reserve g)

theorem cutoff_pos {c : Nat} (hc : 0 < c) : 2 * Fintype.card E2 < cutoff c :=
  Nat.mul_lt_mul_of_pos_right (by omega) Fintype.card_pos

theorem path_bound {d L k : Nat} (path : ProbePath m k) (Q : Wd E2 n (m+1)) (A : Nat)
    (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2) (ok : valid path)
    (cap : lists dom d L path Q A) : density (bad dom d path Q A) ≤ mass d L path := by
  induction path generalizing A with
  | last c =>
    rw [mass,bad]
    exact risky_rate dom Q A d _ _ L big size (cutoff_pos ok) cap
  | step j c g tail ih =>
    rw [mass,bad]
    rw [valid] at ok
    rw [lists] at cap
    exact step_rate dom Q A d _ _ _ L big size (cutoff_pos ok.1) cap.1 _
      (fun a => ih _ _ ok.2.2 (cap.2 a)) (div_pos (by exact_mod_cast ok.2.1)
        (by exact_mod_cast Fintype.card_pos))

end ProbePath
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (grind)

variable {n : Nat} {α β : Type}

def jointWindow (T : Nat) (proj : (Fin (n+1) → E2) → α) (bad : Finset α) :
    Finset (Draw (n+1)) :=
  univ.filter fun d => grind (d 0) < T ∧ proj (fieldDraw ∘ d) ∈ bad

theorem joint_mem (d : Draw (n+1)) (T : Nat) (proj : (Fin (n+1) → E2) → α)
    (bad : Finset α) :
    d ∈ jointWindow T proj bad ↔ grind (d 0) < T ∧ proj (fieldDraw ∘ d) ∈ bad := by
  simp only [jointWindow,mem_filter,mem_univ,true_and]

variable [Fintype α] [Fintype β]

/-- Record the projected fields, their padding, the grinding word, and
all remaining bytes. The field projection can combine the entire squeeze. -/
theorem joint_count (T : Nat) (proj : (Fin (n+1) → E2) → α) (bad : Finset α)
    (pad : (Fin (n+1) → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin (n+1) → E2))
    (S : Finset (Draw (n+1))) (unpack : ∀ d ∈ S,
      grind (d 0) < T ∧ proj (fieldDraw ∘ d) ∈ bad) :
    S.card * (2^64 * Fintype.card α) ≤ T * bad.card * Fintype.card (Draw (n+1)) := by
  let enc : ↥S → ↥bad × β × Fin T × (Fin 8 → Fin UInt8.size) × (Fin n → Remainder) :=
    fun d => (⟨proj (fieldDraw ∘ d.val),(unpack d.val d.property).2⟩,
      pad (fieldDraw ∘ d.val),⟨grind (d.val 0),(unpack d.val d.property).1⟩,
      (spare (d.val 0)).2,fun i => spare (d.val i.succ))
  have one : Function.Injective enc := by
    intro x y he
    have fields : fieldDraw ∘ x.val = fieldDraw ∘ y.val :=
      inj (congrArg (fun z => (z.1.val,z.2.1)) he)
    have eg : grind (x.val 0) = grind (y.val 0) := congrArg (fun z => z.2.2.1.val) he
    apply Subtype.ext
    funext i
    apply digest_inj (congrFun fields i)
    cases i using Fin.cases with
    | zero => exact Prod.ext (grind_spare eg) (congrArg (fun z => z.2.2.2.1) he)
    | succ i => exact congrArg (fun z => z.2.2.2.2 i) he
  have hc : S.card ≤ bad.card * (Fintype.card β * (T *
      (Fintype.card (Fin 8 → Fin UInt8.size) * Fintype.card Remainder ^ n))) := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      using Fintype.card_le_of_injective enc one
  have rem : Fintype.card Remainder = 2^64 * Fintype.card (Fin 8 → Fin UInt8.size) := by
    unfold Remainder
    rw [Fintype.card_prod,Fintype.card_congr BF64.equivFin,Fintype.card_fin]
  have total : Fintype.card (Draw (n+1)) = Fintype.card α * Fintype.card β *
      (Fintype.card Remainder ^ n * (2^64 * Fintype.card (Fin 8 → Fin UInt8.size))) := by
    rw [size,← rem,← pow_succ]
    simp only [Draw,Fintype.card_fun,Fintype.card_fin,digest_factor,mul_pow]
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [total]
  ring

theorem joint_rate (T : Nat) (proj : (Fin (n+1) → E2) → α) (bad : Finset α)
    (pad : (Fin (n+1) → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin (n+1) → E2)) :
    Deferred.density (jointWindow T proj bad) ≤
      (T / (2:ℝ≥0)^64) * Deferred.density bad := by
  let : Nonempty α := ⟨proj 0⟩
  rw [Deferred.density,Deferred.density,div_mul_div_comm,div_le_div_iff₀
    (by exact_mod_cast Fintype.card_pos) (by positivity)]
  exact_mod_cast joint_count T proj bad pad inj size (jointWindow T proj bad)
    (fun d => (joint_mem d T proj bad).mp)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (grind)
open Deferred (density)

/-- A positive-width version that also accepts a symbolic product as width. -/
def ground {n : Nat} {α : Type} (pos : 0 < n) (T : Nat) (proj : (Fin n → E2) → α)
    (bad : Finset α) : Finset (Draw n) :=
  univ.filter fun d => grind (d ⟨0,pos⟩) < T ∧ proj (fieldDraw ∘ d) ∈ bad

theorem ground_rate {n : Nat} {α β : Type} [Fintype α] [Fintype β]
    (pos : 0 < n) (T : Nat) (proj : (Fin n → E2) → α) (bad : Finset α)
    (pad : (Fin n → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin n → E2)) :
    density (ground pos T proj bad) ≤ (T / (2:ℝ≥0)^64) * density bad := by
  cases n with
  | zero => omega
  | succ n => exact joint_rate T proj bad pad inj size

def combineFields {n : Nat} {α : Type} (proj : (Fin n → E2) → α)
    (x : Fin (n+2) → E2) : ChallengePair × α :=
  ((x 0,x 1),proj (Fin.tail (Fin.tail x)))

theorem combine_rate {n : Nat} {α β : Type} [Fintype α] [Fintype β]
    (T : Nat) (proj : (Fin n → E2) → α) (bad : Finset (ChallengePair × α))
    (pad : (Fin n → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin n → E2)) :
    density (jointWindow T (combineFields proj) bad) ≤ (T / (2:ℝ≥0)^64) * density bad := by
  apply joint_rate T _ bad (fun x => pad (Fin.tail (Fin.tail x)))
  · intro x y he
    obtain ⟨eq,hp⟩ := Prod.mk.inj he
    obtain ⟨head,tail⟩ := Prod.mk.inj eq
    have same : Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) := inj (Prod.ext tail hp)
    funext i
    cases i using Fin.cases with
    | zero => exact (Prod.mk.inj head).1
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (Prod.mk.inj head).2
      | succ i => exact congrFun same i
  · rw [Fintype.card_prod,mul_assoc,size,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,pow_succ,pow_succ]
    ring

theorem combine_segment {n : Nat} {α : Type} (proj : (Fin n → E2) → α) (a : Answers) (s : Nat) :
    combineFields proj (fieldDraw ∘ segment a s (n+2)) =
      ((fieldDraw (ans a s),fieldDraw (ans a (s+1))),proj (fieldDraw ∘ segment a (s+2) n)) := by
  refine Prod.ext rfl (congrArg proj ?_)
  funext i
  change fieldDraw (ans a (s+(i.val+1+1))) = fieldDraw (ans a (s+2+i.val))
  rw [show s+(i.val+1+1) = s+2+i.val by omega]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open Wire (Answers)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem pack_bound (m : Nat) {k : Nat} (i : Fin k) :
    i.val * (m+2) + (m+2) ≤ k * (m+2) := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

/-- Each squeeze block contains the evaluation point, one axis consumed
by this fold, then the remaining m axes. -/
def packProbes (m k : Nat) (d : Fin (k*(m+2)) → E2) : ProbeVector m k := fun i =>
  have bound := pack_bound m i
  (d ⟨i.val * (m+2),by omega⟩,fun h => d ⟨i.val * (m+2) + 2 + h.val,by omega⟩)

def packPadding (m k : Nat) (d : Fin (k*(m+2)) → E2) : Fin k → E2 := fun i =>
  d ⟨i.val * (m+2) + 1,by have := pack_bound m i; omega⟩

theorem pack_inj (m k : Nat) :
    Function.Injective (fun d => (packProbes m k d,packPadding m k d)) := by
  intro d e h
  obtain ⟨eq,pad⟩ := Prod.mk.inj h
  funext x
  let i : Fin k := ⟨x.val / (m+2),(Nat.div_lt_iff_lt_mul (by omega)).mpr x.isLt⟩
  have pos : i.val * (m+2) + x.val % (m+2) = x.val := by
    rw [Nat.add_comm,Nat.mul_comm i.val]
    exact Nat.mod_add_div _ _
  have lt := Nat.mod_lt x.val (show 0 < m+2 by omega)
  have bound := pack_bound m i
  by_cases zero : x.val % (m+2) = 0
  · have key : x = ⟨i.val * (m+2),by omega⟩ := Fin.ext (by change x.val = i.val * (m+2); omega)
    rw [key]
    exact congrArg Prod.fst (congrFun eq i)
  by_cases one : x.val % (m+2) = 1
  · have key : x = ⟨i.val * (m+2) + 1,by omega⟩ := Fin.ext (by change x.val = i.val * (m+2) + 1; omega)
    rw [key]
    exact congrFun pad i
  let j : Fin m := ⟨x.val % (m+2) - 2,by omega⟩
  have key : x = ⟨i.val * (m+2) + 2 + j.val,by omega⟩ := by
    apply Fin.ext
    change x.val = i.val * (m+2) + 2 + (x.val % (m+2) - 2)
    omega
  rw [key]
  exact congrFun (congrArg Prod.snd (congrFun eq i)) j

theorem pack_card (m k : Nat) :
    Fintype.card (Fin (k*(m+2)) → E2) =
      Fintype.card (ProbeVector m k) * Fintype.card (Fin k → E2) := by
  unfold ProbeVector
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    probe_card,← pow_mul,← pow_add]
  congr 1
  ring

theorem pack_segment (a : Answers) (seed m k : Nat) :
    packProbes m k (fieldDraw ∘ segment a seed (k*(m+2))) = sampleProbes a seed m k := by
  funext i
  refine Prod.ext rfl ?_
  funext j
  simp only [packProbes,Function.comp_apply,segment,sampleProbes,axes_get]
  rw [List.getD_eq_getElem?_getD,List.getElem?_tail,List.getElem?_map,
    List.getElem?_range (Nat.succ_lt_succ j.isLt),Option.map_some,Option.getD_some]
  rw [show seed + (i.val * (m+2) + 2 + j.val) =
    seed + i.val * (m+1+1) + 1 + (j.val+1) by ring]
  rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)
open ProbePath Lvm6.Balanced.Basis
open Deferred (density)

theorem chart_dimensions {l : Fin 3} {u : Assignment keys} (good : ¬ crowded u)
    {S : Finset (Position l)} (hs : S ∈ masks (point l u)) :
    let N := (area (point l u) S).card
    Samples.degree l + 3 ≤ N ∧ N*N ≤ 2 * Fintype.card E2 := by
  let V := area (point l u) S
  have h := area_loss (point l u) hs univ
  have low := h.trans (redundant_bound _ (sparse good l))
  have hi := card_le_univ V
  have eq := card_sdiff_add_card_eq_card (subset_univ V)
  change (univ \ V).card ≤ 15 at low
  rw [card_univ,Fintype.card_fin] at eq
  rw [Fintype.card_fin] at hi
  change Samples.degree l + 3 ≤ V.card ∧ V.card*V.card ≤ 2 * Fintype.card E2
  constructor
  · have hh : Samples.degree l + 3 + 15 ≤ 2^Roots.height l := by fin_cases l <;> decide
    omega
  · refine (Nat.mul_le_mul hi hi).trans ?_
    rw [card_E2]
    fin_cases l <;> decide

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds

def base : ProbePath 5 6 := (.step 1 311 6889 (.step 1 659 6889 (.step 1 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265))))))
def middle : ProbePath 3 6 := (.step 1 9 128 (.step 1 26 128 (.step 1 81 128 (.last 257))))
def top : ProbePath 3 6 := (.step 1 2 11 (.step 1 4 11 (.step 1 10 11 (.last 28))))

theorem valid_paths : valid base ∧ valid middle ∧ valid top := by
  simp [valid,base,middle,top]

set_option maxHeartbeats 2400000 in
theorem base_mass : mass 65541 (2^65) base ≤ reserve 6889 := by
  norm_num [mass,base,seedRate,tripleCount,tripleFloor,reserve,cutoff,card_E2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

set_option maxHeartbeats 1400000 in
theorem middle_mass : mass 4099 (2^66) middle ≤ reserve 128 := by
  norm_num [mass,middle,seedRate,tripleCount,tripleFloor,reserve,cutoff,card_E2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

set_option maxHeartbeats 1400000 in
theorem top_mass : mass 259 (2^70) top ≤ reserve 11 := by
  norm_num [mass,top,seedRate,tripleCount,tripleFloor,reserve,cutoff,card_E2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds
open DensePruning (Good Words listsAt listBits agreement)

variable {m n : Nat} {l : Fin 3} {u : Assignment keys}

/-- A shorter word can be extended by repeating lanes. Every agreement is
preserved, and restricting back to the original lanes recovers the tuple. -/
theorem lane_extension (dom : Fin n ↪ E2) {r : Nat} (hm : m ≤ r) (Q : Wd E2 n m)
    (floor A d : Nat) (ha : floor ≤ A) :
    ∃ V : Wd E2 n r, (tupleList dom Q A d).card ≤ (tupleList dom V floor d).card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m → Bool) ≤ Fintype.card (Fin r → Bool) by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) hm)
  let p := Function.invFun e
  have inv : Function.LeftInverse p e := Function.leftInverse_invFun e.injective
  refine ⟨Q ∘ p,card_le_card_of_injOn (fun P => P ∘ p) ?_ ?_⟩
  · intro P hp
    obtain ⟨deg,size⟩ := (mem_tupleList _ _ _ _ _).mp hp
    refine (mem_tupleList _ _ _ _ _).mpr ⟨fun b => deg (p b),ha.trans (size.trans (card_le_card ?_))⟩
    intro i hi
    exact (mem_agree _ _ _ _).mpr fun b => (mem_agree _ _ _ _).mp hi (p b)
  · intro P _ R _ eq
    funext b
    simpa only [Function.comp_apply,inv b] using congrFun eq (e b)

theorem chart_cap (good : Good u) {S : Finset (Position l)} (hs : S ∈ masks (point l u))
    (hm : m ≤ rounds l) (Q : Wd E2 (area (point l u) S).card m)
    (A : Nat) (ha : agreement l ≤ A) :
    (tupleList (chart (point l u) hs) Q A (Samples.degree l)).card ≤ 2^listBits l := by
  obtain ⟨V,hV⟩ := lane_extension (chart (point l u) hs) hm Q _ A (Samples.degree l) ha
  let w : Words l u := fun T => if h : S = T then h ▸ V else fun _ _ => 0
  have eq : w S = V := by simp [w]
  have h := good.2 l w ⟨S,hs⟩
  change (tupleList (chart (point l u) hs) (w S) (agreement l) (Samples.degree l)).card ≤ _ at h
  rw [eq] at h
  exact hV.trans h

theorem guaranteed_lists (good : Good u) {S : Finset (Position l)} (hs : S ∈ masks (point l u))
    {k : Nat} (path : ProbePath m k) (hm : m ≤ rounds l)
    (Q : Wd E2 (area (point l u) S).card (m+1)) (A : Nat) (ha : agreement l ≤ A) :
    lists (chart (point l u) hs) (Samples.degree l) (2^listBits l) path Q A := by
  let dom := chart (point l u) hs
  have step (i : Nat) (hi : i ≤ rounds l) (V : Wd E2 (area (point l u) S).card (i+1))
      (a : Nat) (hh : agreement l ≤ a) (t : ChallengePair) :
      (foldList dom V a (Samples.degree l) t).card ≤ 2^listBits l :=
    chart_cap good hs hi (foldQ dom t.1 t.2 V) a hh
  induction path generalizing A with
  | last => exact step _ hm Q A ha
  | step j c g tail ih =>
    rw [lists]
    exact ⟨step _ hm Q A ha,fun _ => ih (by omega) _ _ (by omega)⟩

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds
open Deferred (density)
open RecursionFast.PaperTheorem

def prices : List (Nat × Nat) :=
  [(3, 6889), (252, 128), (305, 11), (220, 7202), (228, 7550), (235, 8286), (241, 9846), (246, 13152), (250, 13267), (288, 139), (294, 156), (299, 211), (303, 259), (339, 15), (345, 17), (350, 23), (354, 30)]

def units (j : Nat) : Nat := if j ∈ sharedSlots then 1638 else 2022
def localRate (j : Nat) : ℝ≥0 := units j / 2^139

theorem prices_checked :
    prices.length = 17 ∧ (prices.map Prod.fst).Nodup ∧
    (prices.drop 3).map Prod.fst = foldSlots ∧
    ∀ x ∈ prices, 0 < foldThreshold x.1 ∧
      foldThreshold x.1 * x.2 * 2^139 ≤ units x.1 * (2^64 * 2^128) := by
  unfold units
  decide +kernel

theorem priced_attempt {j g : Nat} (h : (j,g) ∈ prices) :
    (foldThreshold j / (2:ℝ≥0)^64) * reserve g ≤ localRate j := by
  have bound : foldThreshold j * g * 2^139 ≤ units j * (2^64 * 2^128) :=
    (prices_checked.2.2.2 _ h).2
  rw [reserve,card_E2,Nat.cast_pow,Nat.cast_ofNat,localRate,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast bound

theorem cutoff_rate (c : Nat) : ((cutoff c : Nat) : ℝ≥0) / 2^256 = reserve (c+2) := by
  rw [cutoff,reserve,Nat.cast_mul,card_E2,Nat.cast_pow,Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_assoc,← pow_add]

theorem priced_transition {j c g : Nat} (h : (j,c+2+g) ∈ prices) :
    (foldThreshold j / (2:ℝ≥0)^64) * (((cutoff c : Nat) : ℝ≥0) / 2^256 + reserve g) ≤
      localRate j := by
  rw [cutoff_rate,reserve,reserve,← add_div,← Nat.cast_add]
  exact priced_attempt h

def factor (u : Assignment keys) : ℝ≥0 := if multi 1 u then (maskLimit u : ℝ≥0) else 1

theorem factor_one (u : Assignment keys) : 1 ≤ factor u := by
  unfold factor
  split
  · have h : 1 ≤ maskLimit u := by unfold maskLimit; split_ifs <;> decide
    exact_mod_cast h
  · exact le_rfl

theorem masks_le (u : Assignment keys) (good : ¬ crowded u) (l : Fin 3) :
    ((masks (point l u)).card : ℝ≥0) ≤ factor u := by
  unfold factor
  split
  · exact Nat.cast_le.mpr (mask_limit u good l)
  next h =>
    have zero := fewer_card 1 h l
    have low := (masks_card _ (sparse good l)).1
    rw [show (redundant (point l u)).card = 0 by omega] at low
    simpa using (Nat.cast_le (α := ℝ≥0)).mpr low

/-- All masks can use the same charged request, also when the request
length shares the P17 leaf class. The P17 fee is only paid once. -/
theorem chart_fee {vk : Digest} {L : Log} {q : ByteArray} (u : Assignment keys)
    (h : drawAllowed vk L q) :
    factor u * localRate (history L q).length + legacyFee vk L q ≤ allowance u + 1 / 2^139 := by
  have costs : localRate (history L q).length + legacyFee vk L q ≤ Deferred.rate := by
    rw [legacyFee,ite_eq_right h.1,ite_eq_right h.2.1,localRate,units]
    split
    · split <;> rw [← NNReal.coe_le_coe] <;> push_cast [Deferred.rate] <;> norm_num
    next hn =>
      rw [ite_eq_right (mt h.2.2 hn)]
      simp [Deferred.rate]
  refine le_trans (add_le_add (le_refl _) (le_mul_of_one_le_left bot_le (factor_one u))) ?_
  rw [← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left costs bot_le) ?_
  refine le_trans ?_ (full_attempt u)
  unfold factor
  split <;> simp

theorem mask_union {α : Type} [Fintype α] [DecidableEq α] (u : Assignment keys)
    (good : ¬ crowded u) (l : Fin 3) (bad : Finset (Position l) → Finset α)
    (j : Nat) (h : ∀ S ∈ masks (point l u), density (bad S) ≤ localRate j) :
    density ((masks (point l u)).biUnion bad) ≤ factor u * localRate j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (masks_le u good l) bot_le)
  refine le_trans ?_ ((sum_le_sum h).trans (le_of_eq (by rw [sum_const,nsmul_eq_mul])))
  unfold density
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) bot_le

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds
open Lvm.FS
open scoped NNReal
open OpeningDraw (grind)
open Deferred (density)
open ProbePath
variable {m n k j : Nat} (dom : Fin n ↪ E2)

theorem ground_mem {α : Type} (pos : 0 < n) (T : Nat) (proj : (Fin n → E2) → α)
    (bad : Finset α) (x : Draw n) : x ∈ ground pos T proj bad ↔
      grind (x ⟨0,pos⟩) < T ∧ proj (fieldDraw ∘ x) ∈ bad := by
  simp only [ground,mem_filter,mem_univ,true_and]

def blockDraw (slot : Nat) (path : ProbePath m 6) (d A : Nat) (Q : Wd E2 n (m+1)) :
    Finset (Draw (6*(m+2))) :=
  ground (by omega) (foldThreshold slot) (packProbes m 6) (bad dom d path Q A)

theorem block_rate (slot g L : Nat) (path : ProbePath m 6) (d A : Nat) (Q : Wd E2 n (m+1))
    (cost : (slot,g) ∈ prices)
    (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (ok : valid path) (cap : lists dom d L path Q A)
    (bound : mass d L path ≤ reserve g) :
    density (blockDraw dom slot path d A Q) ≤ localRate slot := by
  refine (ground_rate _ _ _ _ (packPadding m 6) (pack_inj m 6) (pack_card m 6).symm).trans ?_
  exact (mul_le_mul_of_nonneg_left ((path_bound dom path Q A big size ok cap).trans bound) bot_le).trans
    (priced_attempt cost)

theorem block_clear (slot : Nat) (path : ProbePath m 6) (d A : Nat) (Q : Wd E2 n (m+1))
    (a : Answers) (pow : grind (ans a slot) < foldThreshold slot)
    (clear : segment a slot (6*(m+2)) ∉ blockDraw dom slot path d A Q) :
    sampleProbes a slot m 6 ∉ bad dom d path Q A := by
  unfold blockDraw at clear
  rw [ground_mem,pack_segment] at clear
  exact fun h => clear ⟨pow,h⟩

def moveDraw (slot : Nat) (next : ChallengePair → Finset (ProbeVector m (k+j)))
    (immediate : Finset ChallengePair) (z : ProbeVector (m+1) k) :
    Finset (Draw (j*(m+2)+2)) :=
  jointWindow (foldThreshold slot) (combineFields (packProbes m j))
    (transitionLoss next immediate z)

theorem move_rate (slot c g : Nat) (cost : (slot,c+2+g) ∈ prices)
    (next : ChallengePair → Finset (ProbeVector m (k+j))) (Q : Wd E2 n (m+2))
    (A d : Nat) (W : Tup E2 (m+2) →ₗ[E2] E2) (σ : E2)
    (B : Tup E2 (m+2) → Prop) (r : RoundData) {z : ProbeVector (m+1) k}
    (safe : z ∉ riskyStep dom Q A d (cutoff c) next (reserve g))
    (reads : ∀ i, readAt r (z i)) :
    density (moveDraw slot next (roundLoss dom Q W σ A d B r) z) ≤ localRate slot := by
  refine (combine_rate _ _ _ (packPadding m j) (pack_inj m j) (pack_card m j).symm).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (transition_rate dom Q A d _ next _ W σ B r safe reads) bot_le).trans (priced_transition cost)

theorem move_clear (slot : Nat) (next : ChallengePair → Finset (ProbeVector m (k+j)))
    (immediate : Finset ChallengePair) (z : ProbeVector (m+1) k) (a : Answers)
    (pow : grind (ans a slot) < foldThreshold slot)
    (clear : segment a slot (j*(m+2)+2) ∉ moveDraw slot next immediate z) :
    let t := (fieldDraw (ans a slot),fieldDraw (ans a (slot+1)))
    t ∉ immediate ∧ probeShift z (sampleProbes a (slot+2) m j) ∉ next t := by
  rw [moveDraw,joint_mem,combine_segment,pack_segment] at clear
  exact transition_clear next immediate z _ _ (fun h => clear ⟨pow,h⟩)

/-- Before reading the next round message. -/
structure LiveState (n m : Nat) where
  word : Wd E2 n m
  weight : Tup E2 m →ₗ[E2] E2
  claim : E2
  reject : Tup E2 m → Prop
  checks : List Wire.Check

variable (l : Fin 3)

def shiftState (s : LiveState n (m+1)) (e : Move) : LiveState n m :=
  ⟨foldQ dom e.pair.1 e.pair.2 s.word,foldFn s.weight e.pair.1,
    (e.data s.checks).next s.claim e.pair,
    pullT dom s.word (cut l m) (Samples.degree l) e.pair.1 e.pair.2 s.reject,e.update s.checks⟩

def immediateLoss (s : LiveState n (m+1)) (r : RoundData) :=
  roundLoss dom s.word s.weight s.claim (cut l m) (Samples.degree l) s.reject r

def runsClean (s : LiveState n m) (es : List Move) :=
  noLoss dom l (Samples.degree l) m es s.checks s.word s.weight s.claim s.reject

theorem clean_cons (s : LiveState n (m+1)) (e : Move) (es : List Move)
    (clear : e.pair ∉ immediateLoss dom l s (e.data s.checks))
    (tail : runsClean dom l (shiftState dom l s e) es) :
    runsClean dom l s (e :: es) := by
  rw [runsClean,noLoss]
  exact ⟨clear,tail⟩

/-- Existence suffices. The choice below only sees the current checks and
the state before this pair, even if several probe vectors qualify. -/
def Prepared (s : LiveState n (m+1)) (r : RoundData) (path : ProbePath m k) : Prop :=
  ∃ z : ProbeVector m k, z ∉ bad dom (Samples.degree l) path s.word (cut l m) ∧
    ∀ i, readAt r (z i)

def nextRisky (s : LiveState n (m+2)) (tail : ProbePath m (k+j)) (t : ChallengePair) :=
  bad dom (Samples.degree l) tail (foldQ dom t.1 t.2 s.word) (cut l (m+1) + 1)

def liveDraw (slot c g : Nat) (tail : ProbePath m (k+j)) (s : LiveState n (m+2))
    (r : RoundData) : Finset (Draw (j*(m+2)+2)) :=
  if h : Prepared dom l s r (ProbePath.step j c g tail : ProbePath (m+1) k) then
    moveDraw slot (nextRisky dom l s tail) (immediateLoss dom l s r) h.choose
  else ∅

theorem live_rate (slot c g : Nat) (price : (slot,c+2+g) ∈ prices)
    (tail : ProbePath m (k+j)) (s : LiveState n (m+2)) (r : RoundData) :
    density (liveDraw dom l slot c g tail s r) ≤ localRate slot := by
  unfold liveDraw
  split
  next h =>
    obtain ⟨safe,reads⟩ := h.choose_spec
    change h.choose ∉ riskyStep dom s.word (cut l (m+1)) (Samples.degree l) (cutoff c) (nextRisky dom l s tail) (reserve g) at safe
    exact move_rate dom slot c g price (nextRisky dom l s tail) s.word _ _
      s.weight s.claim s.reject r safe reads
  next => simp [density]

def lastDraw (slot c : Nat) (s : LiveState n (m+1)) (r : RoundData) (k : Nat) :
    Finset (Draw 2) :=
  if Prepared dom l s r (.last c : ProbePath m k) then
    pairWindow (foldThreshold slot) (immediateLoss dom l s r)
  else ∅

theorem last_rate (slot c : Nat) (price : (slot,c+2) ∈ prices)
    (s : LiveState n (m+1)) (r : RoundData) (k : Nat) :
    density (lastDraw dom l slot c s r k) ≤ localRate slot := by
  unfold lastDraw
  split
  next h =>
    obtain ⟨z,safe,reads⟩ := h
    rw [bad] at safe
    refine (safe_grind dom s.word _ _ _ s.weight s.claim s.reject r safe reads).trans ?_
    rw [cutoff_rate]
    exact priced_attempt price
  next => simp [density]

/-- A clean joint draw protects the current move and supplies a witness
for the next preparation. Only the new check coordinates are required. -/
theorem live_clear (slot c g : Nat) (tail : ProbePath m (k+j))
    (s : LiveState n (m+2)) (e e' : Move) (a : Answers)
    (level : m+1 ≤ rounds l)
    (pair : e.pair = (fieldDraw (ans a slot),fieldDraw (ans a (slot+1))))
    (fresh : ∀ i, readIn e'.fresh (sampleProbes a (slot+2) m j i))
    (ready : Prepared dom l s (e.data s.checks) (.step j c g tail : ProbePath (m+1) k))
    (pow : grind (ans a slot) < foldThreshold slot)
    (clear : segment a slot (j*(m+2)+2) ∉ liveDraw dom l slot c g tail s (e.data s.checks)) :
    e.pair ∉ immediateLoss dom l s (e.data s.checks) ∧
    Prepared dom l (shiftState dom l s e) (e'.data (shiftState dom l s e).checks) tail := by
  rw [liveDraw,dite_eq_left ready] at clear
  have ok := move_clear slot (nextRisky dom l s tail) (immediateLoss dom l s (e.data s.checks))
    ready.choose a pow clear
  dsimp only at ok
  rw [← pair] at ok
  refine ⟨ok.1,probeShift ready.choose (sampleProbes a (slot+2) m j),?_,?_⟩
  · have step : cut l m = cut l (m+1) + 1 := by unfold cut; omega
    rw [step]
    exact ok.2
  · exact readAt_next (r := e.data s.checks) (r' := e'.data (shiftState dom l s e).checks)
      (a := e.r.α) (b := e.r.β) (fresh := e'.fresh)
      (z := ready.choose) (w := sampleProbes a (slot+2) m j) rfl ready.choose_spec.2 fresh

/-- At the final move of a probe path there is no next seed to carry. -/
theorem last_clear (slot c : Nat) (s : LiveState n (m+1)) (e : Move) (k : Nat) (a : Answers)
    (pair : e.pair = (fieldDraw (ans a slot),fieldDraw (ans a (slot+1))))
    (ready : Prepared dom l s (e.data s.checks) (.last c : ProbePath m k))
    (pow : grind (ans a slot) < foldThreshold slot)
    (clear : segment a slot 2 ∉ lastDraw dom l slot c s (e.data s.checks) k) :
    e.pair ∉ immediateLoss dom l s (e.data s.checks) := by
  rw [lastDraw,ite_eq_left ready,pair_mem] at clear
  rw [pair]
  exact fun h => clear ⟨pow,h⟩

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Wire (Check)
variable {n : Nat} {f g : Front} {a b : Answers}

def firstHi (f : Front) := ((List.range 6).map (Wire.msg f 252)).toArray
def secondHi (f : Front) := ((List.range 4).map (Wire.msg f 305)).toArray

def baseFoldValue (f : Front) (a : Answers) (initial : FE2) :=
  foldsCF 6 ((firstMoves f a).map Move.r) initial

theorem View.first_data (h : View n f a g b) (bound : 252 ≤ n) :
    firstMoves f a = firstMoves g b ∧ incomingFirst f a = incomingFirst g b ∧
    firstHi f = firstHi g := by
  unfold firstMoves incomingFirst firstHi
  rw [h.move_eq 6 220 0 0 0 (by omega) (by omega),
    h.move_eq 5 228 1 222 1 (by omega) (by omega),
    h.move_eq 4 235 1 230 1 (by omega) (by omega),
    h.move_eq 3 241 1 237 1 (by omega) (by omega),
    h.move_eq 2 246 1 243 1 (by omega) (by omega),
    h.move_eq 1 250 1 248 1 (by omega) (by omega),
    h.sample_list 3 6 45 6 (by omega) (by omega)]
  have e : Wire.msg f 252 = Wire.msg g 252 := by funext i; rw [Wire.msg,Wire.msg,h.bytes_eq bound]
  rw [e]
  exact ⟨rfl,rfl,rfl⟩

theorem View.base_value (h : View n f a g b) (bound : 252 ≤ n) (x : FE2) :
    baseFoldValue f a x = baseFoldValue g b x := by
  rw [baseFoldValue,baseFoldValue,(h.first_data bound).1]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis (rowTarget)
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

theorem View.earlier {j n : Nat} (h : View n f a g b) (le : j ≤ n) : View j f a g b := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact h
    · have hp := h.prior
      rw [past,past,List.cons.injEq,Prod.mk.injEq] at hp
      exact ih ⟨hp.2,hp.1.1⟩ (by omega)

def oldRows (u : Assignment keys) (R : Log) (f : Front) (a : Answers) : Wire.Opened :=
  (predictedIndices 0 (segment a (start 0) (blocks 0))).map (predictedRow 0 u R f)

theorem View.old_rows (h : View (start 1) f a g b) (u : Assignment keys) (R : Log) :
    oldRows u R f a = oldRows u R g b := by
  have seg : segment a (start 0) (blocks 0) = segment b (start 0) (blocks 0) := by
    funext j
    have e : start 0 + blocks 0 < start 1 := by decide
    exact (past_eq h.prior (show start 0 + j.val < start 1 by omega)).2
  have old := h.earlier (by decide : start 0 ≤ start 1)
  rw [oldRows,oldRows,seg,old.predicted_eq]

theorem old_rows_logged {i : Nat} (hi : i < L.length)
    (req : L[i].1 = request f a (start 1))
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (hx : Openings L f a 0 xs) :
    oldRows (complete L u) (rest keys (L.take i)) f a = xs := by
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd (Merkle.decoded_layout hd)
  have all := verified_trace ok hd rep
  have nd : ¬FullBad L := fun h => clean (.inl h)
  have hist := past_history nd seed cap all (start 1) (by decide) i hi req i le_rfl
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hist.entries _
    (past_entry f a (by decide : start 0 < start 1)))
  rw [List.getElem_take] at he
  rw [List.length_take] at hj
  have e : L[j].1 = request f a (start 0) := congrArg Prod.fst he
  exact predict_openings clean (past_history nd seed cap all (start 0) (by decide)
    j (by omega) e i (by omega)) hx u

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis (rowTarget)
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

def middleStart (f : Front) (a : Answers) (xs : Wire.Opened) (initial : FE2) :=
  (batchWith (baseFoldValue f a initial).toE2
    (fun c => (claimTerm 16 (firstHi f) c).toE2) (switchChecks 0 f a xs)).eval
      (Wire.draw a 287).toE2

def middleEnd (f : Front) (a : Answers) (xs : Wire.Opened) (initial : FE2) :=
  foldsC (rounds 1) ((wireRounds f a 1).map RndF.dec) (middleStart f a xs initial)

theorem View.middle_start (h : View (start 1) f a g b) (xs : Wire.Opened) (x : FE2) :
    middleStart f a xs x = middleStart g b xs x := by
  have old := h.earlier (by decide : start 0 ≤ start 1)
  have he : Wire.draw a 287 = Wire.draw b 287 :=
    congrArg fe2OfAns (past_eq h.prior (by decide : 287 < start 1)).2
  have hi := (h.first_data (by decide)).2.2
  unfold middleStart
  rw [h.base_value (by decide),old.checks_eq,hi,he]

theorem View.middle_end (h : View (start 1) f a g b) (xs : Wire.Opened) (x : FE2) :
    middleEnd f a xs x = middleEnd g b xs x := by
  rw [middleEnd,middleEnd,h.rounds_eq,h.middle_start]

theorem middle_from_wire (f : Front) (a : Answers) (xs : Wire.Opened) (x y : FE2)
    (al : List FE2) (s : Array FE2) :
    let t := (foldsCF 6 ((firstMoves f a).map Move.r) x,y)
    let out := Wire.switchEq 16 (Wire.draw a 287) (switchChecks 0 f a xs) (firstHi f) al s t
    out.1.toE2 = middleStart f a xs x := by
  dsimp only
  rw [(switch_values 16 _ _ _ _ _ _).1]
  rfl

theorem middle_end_wire (f : Front) (a : Answers) (xs : Wire.Opened)
    (x σ : FE2) (eq : σ.toE2 = middleStart f a xs x) :
    (foldsCF 4 (wireRounds f a 1) σ).toE2 = middleEnd f a xs x := by
  rw [← foldsC_eq,eq]
  rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Wire (Check)
abbrev PolyWeight := E2[X] →ₗ[E2] E2
abbrev Recode := Tup E2 4 →ₗ[E2] E2[X]

def atField (z : E2) : PolyWeight where
  toFun P := P.eval z
  map_add' := by intros; simp
  map_smul' := by intros; simp [smul_eq_C_mul]

def powerChecks (lam : E2) : List Check → PolyWeight
  | [] => 0
  | c::cs => atField c.z.toE2 + lam • powerChecks lam cs

def transfer (enc : Recode) (W : PolyWeight) (lam : E2) (cs : List Check) :
    Tup E2 4 →ₗ[E2] E2 := (W + lam • powerChecks lam cs).comp enc

theorem power_eval (lam : E2) (cs : List Check) (T : E2[X]) :
    powerChecks lam cs T = (batchPoly (fun c => T.eval c.z.toE2) cs).eval lam := by
  induction cs with
  | nil => simp [powerChecks,batchPoly]
  | cons c cs ih =>
    simp only [powerChecks,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ih,
      batchPoly,eval_add,eval_C,eval_mul,eval_X]
    rfl

theorem transfer_eval (enc : Recode) (W : PolyWeight) (lam : E2) (cs : List Check)
    (P : Tup E2 4) :
    transfer enc W lam cs P =
      (batchWith (W (enc P)) (fun c => (enc P).eval c.z.toE2) cs).eval lam := by
  simp only [transfer,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,power_eval,batchWith,eval_add,eval_C,eval_mul,eval_X]

def constantTuple : E2[X] →ₗ[E2] Tup E2 0 where
  toFun T := fun _ => T
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def projectedWeight (m : Nat) (es : List Move) (W : Tup E2 m →ₗ[E2] E2) : PolyWeight :=
  (endWeight m es W).comp constantTuple

def baseFoldWeight (f : Front) (a : Answers) (W : Weight 0) : PolyWeight :=
  projectedWeight 6 (firstMoves f a) W

def nextWeight (f : Front) (a : Answers) (xs : Wire.Opened) (W : Weight 0) (enc : Recode) :
    Weight 1 :=
  transfer enc (baseFoldWeight f a W) (Wire.draw a 287).toE2 (switchChecks 0 f a xs)

def topWeight (f : Front) (a : Answers) (ys : Wire.Opened) (W : Weight 1) (enc : Recode) :
    Weight 2 :=
  transfer enc (projectedWeight 4 (middleMoves f a) W) (Wire.draw a 338).toE2 (switchChecks 1 f a ys)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis (rowTarget)
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

theorem View.base_weight {n : Nat} (h : View n f a g b) (bound : 252 ≤ n)
    (W : Weight 0) : baseFoldWeight f a W = baseFoldWeight g b W := by
  rw [baseFoldWeight,baseFoldWeight,(h.first_data bound).1]

theorem View.next_weight (h : View (start 1) f a g b) (x : Wire.Opened)
    (W : Weight 0) (enc : Recode) :
    nextWeight f a x W enc = nextWeight g b x W enc := by
  have old := h.earlier (by decide : start 0 ≤ start 1)
  have he : Wire.draw a 287 = Wire.draw b 287 :=
    congrArg fe2OfAns (past_eq h.prior (by decide : 287 < start 1)).2
  rw [nextWeight,nextWeight,h.base_weight (by decide),he,old.checks_eq]

theorem View.middle_moves (h : View (start 1) f a g b) :
    middleMoves f a = middleMoves g b := by
  unfold middleMoves
  rw [h.move_eq 4 288 0 0 0 (by decide) (by decide),
    h.move_eq 3 294 1 290 1 (by decide) (by decide),
    h.move_eq 2 299 1 296 1 (by decide) (by decide),
    h.move_eq 1 303 1 301 1 (by decide) (by decide)]

theorem View.second_hi (h : View (start 1) f a g b) : secondHi f = secondHi g := by
  have e : Wire.msg f 305 = Wire.msg g 305 := by
    funext i
    rw [Wire.msg,Wire.msg,h.bytes_eq (by decide : 305 ≤ start 1)]
  rw [secondHi,secondHi,e]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis (rowTarget)
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

structure Origin where
  initial : Log → Weight 0 × FE2
  encode : Recode
  removeHigh : Array FE2 → E2[X] → E2[X]

def baseResidual (o : Origin) (f : Front) (a : Answers) (T : E2[X]) :=
  let init := o.initial (past f a 220)
  baseFoldWeight f a init.1 (o.removeHigh (firstHi f) T) - (baseFoldValue f a init.2).toE2

def middleResidual (o : Origin) (f : Front) (a : Answers) (xs : Wire.Opened) (T : E2[X]) :=
  let init := o.initial (past f a 220)
  let W := nextWeight f a xs init.1 o.encode
  projectedWeight 4 (middleMoves f a) W T - middleEnd f a xs init.2

def priorProgram (o : Origin) (u : Assignment keys) : Priors := fun l R q T =>
  if h : ∃ x, Represents l (history R q) q x then
    let x := h.choose
    if l = 0 then baseResidual o x.f x.a T
    else middleResidual o x.f x.a (oldRows u R x.f x.a) T
  else 0

theorem View.base_residual (h : View (start 0) f a g b) (o : Origin) (T : E2[X]) :
    baseResidual o f a T = baseResidual o g b T := by
  have hp := (h.earlier (by decide : 220 ≤ start 0)).prior
  have hi := (h.first_data (by decide)).2.2
  simp only [baseResidual,hp,hi,h.base_weight (by decide),h.base_value (by decide)]

theorem View.middle_residual (h : View (start 1) f a g b) (o : Origin) (T : E2[X])
    (xs : Wire.Opened) :
    middleResidual o f a xs T = middleResidual o g b xs T := by
  have hp := (h.earlier (by decide : 220 ≤ start 1)).prior
  simp only [middleResidual,hp,h.next_weight,h.middle_moves,h.middle_end]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis (rowTarget)
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

theorem request_rep {i : Nat} (hi : i < L.length)
    (req : L[i].1 = request f a (start l))
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a) :
    ∃ h : ∃ x, Represents l (history (rest keys (L.take i)) L[i].1) L[i].1 x,
      View (start l) h.choose.f h.choose.a f a := by
  have layout := Merkle.decoded_layout hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd layout
  have all := verified_trace ok hd rep
  have lt : start l < 358 := by fin_cases l <;> decide
  have prior : ∀ j < 358, Entry (rest keys L) f a j := fun j hj => rest_entry seed (all j hj)
  have nd : ¬FullBad (rest keys L) := sublog_clean (fun h => clean (.inl h)) List.filter_sublist
  obtain ⟨k,hk,hq,hpre⟩ := rest_index L i hi (by rw [req]; exact chain_outside seed a _)
  have key := (congrArg Prod.fst hq).trans req
  have eq := history_eq nd seed cap prior (start l) lt k hk key
  rw [hpre,hq] at eq
  rw [eq]
  have ex : ∃ x, Represents l (past f a (start l)) L[i].1 x :=
    ⟨⟨vk,c,p,f,a,hd⟩,rfl,req.symm⟩
  exact ⟨ex,ex.choose_spec.1,ex.choose_spec.2.trans req⟩

theorem fixed_priors (o : Origin) (u : Assignment keys)
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (hx : Openings L f a 0 xs) (T : E2[X]) :
    ScalarFixed (priorProgram o (complete L u)) 0 L f a T (baseResidual o f a T) ∧
    ScalarFixed (priorProgram o (complete L u)) 1 L f a T (middleResidual o f a xs T) := by
  constructor
  · intro i hi req
    obtain ⟨ex,view⟩ := request_rep (l := 0) hi req clean ok hd rep
    rw [priorProgram,dite_eq_left ex]
    simp only [ite_true]
    rw [view.base_residual]
  · intro i hi req
    obtain ⟨ex,view⟩ := request_rep (l := 1) hi req clean ok hd rep
    rw [priorProgram,dite_eq_left ex]
    simp only [ite_eq_right (by decide : (1 : Fin 3) ≠ 0)]
    rw [view.old_rows,
      old_rows_logged hi req clean ok hd rep u hx,view.middle_residual]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis (rowTarget)
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

theorem transfer_batch {W : PolyWeight} {enc : Recode} {P : Tup E2 4}
    {T : E2[X]} {k : Nat} {hi : Array FE2} {cs : List Wire.Check} {lam : FE2} {σ : E2}
    (low : ∀ c : Wire.Check, (enc P).eval c.z.toE2 = lowTerm k hi T c)
    (claim : transfer enc W lam.toE2 cs P =
      (batchWith σ (fun c => (claimTerm k hi c).toE2) cs).eval lam.toE2) :
    (batchWith (W (enc P) - σ) (fun c => T.eval c.z.toE2 - c.y.toE2) cs).eval lam.toE2 = 0 := by
  rw [transfer_eval] at claim
  have zero := sub_eq_zero.mpr claim
  rw [← eval_sub,← batch_sub] at zero
  have e : (fun c : Wire.Check => (enc P).eval c.z.toE2 - (claimTerm k hi c).toE2) =
      fun c => T.eval c.z.toE2 - c.y.toE2 := by
    funext c
    rw [low c,lowTerm,claimTerm,toE2_add',add_sub_add_right_eq_sub]
  rw [e] at zero
  exact zero

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Opened Base)

def frontClaim (b : Base) (a : Answers) : FE2 :=
  (Wire.initial b (Wire.draw a 219) [] [] []).1

theorem front_claim_independent (b : Base) (a : Answers) (lo hi s : List FE2) :
    (Wire.initial b (Wire.draw a 219) lo hi s).1 = frontClaim b a := by
  rfl

def afterFront (f : Front) (a : Answers) (x y : Opened) (lo last : List FE2)
    (sa : Array FE2) (initialValue : FE2 × FE2) : FE2 × FE2 :=
  let t := (foldsCF 6 ((firstMoves f a).map Move.r) initialValue.1,initialValue.2)
  let m := Wire.switchEq 16 (Wire.draw a 287) (switchChecks 0 f a x) (firstHi f) lo sa t
  Wire.switchEq 12 (Wire.draw a 338) (switchChecks 1 f a y) (secondHi f) last sa
    (foldsCF 4 (wireRounds f a 1) m.1,m.2)

theorem after_front_claim (f : Front) (a : Answers) (x y : Opened) (lo last : List FE2)
    (sa : Array FE2) (initialValue : FE2 × FE2) :
    (afterFront f a x y lo last sa initialValue).1.toE2 =
      (batchWith (middleEnd f a x initialValue.1)
        (fun c => (claimTerm 12 (secondHi f) c).toE2) (switchChecks 1 f a y)).eval
        (Wire.draw a 338).toE2 := by
  have mid := middle_from_wire f a x initialValue.1 initialValue.2 lo sa
  try dsimp only at mid
  have eq := middle_end_wire f a x initialValue.1 _ mid
  unfold afterFront
  try dsimp only
  rw [(switch_values 12 _ _ _ _ _ _).1]
  try dsimp only
  rw [eq]

set_option maxHeartbeats 2200000 in
theorem after_front_layout (f : Front) (a : Answers) (x y : Opened) (b : Base) :
    let s := (List.range 260).map (Wire.msg f 356)
    let last := alphasF 4 (wireRounds f a 2)
    let lo := alphasF 4 (wireRounds f a 1) ++ last
    let top := alphasF 6 (wireRounds f a 0)
    Wire.finalState f a x y b =
      afterFront f a x y lo last (s.take 256).toArray (Wire.initial b (Wire.draw a 219) lo top s) := by
  simp only [afterFront,switchChecks,firstChecks,middleChecks,if_pos,if_neg,
    show (1 : Fin 3) ≠ 0 by decide,(first_schedule f a).1,(first_schedule f a).2,
    (middle_schedule f a).2]
  <;> rfl

theorem final_state_claim (f : Front) (a : Answers) (x y : Opened) (b : Base) :
    (Wire.finalState f a x y b).1.toE2 =
      (batchWith (middleEnd f a x (frontClaim b a))
        (fun c => (claimTerm 12 (secondHi f) c).toE2) (switchChecks 1 f a y)).eval
        (Wire.draw a 338).toE2 := by
  have layout := after_front_layout f a x y b
  dsimp only at layout
  rw [layout,after_front_claim,front_claim_independent]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset Polynomial
open Lvm6.Subfield32.Whir
open Lvm6.Balanced.Basis (rowTarget inputCoeff lowCount tapeWords tapeStart tapePair)
open Wire (Front Check)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def highPolynomial (k : Nat) (hi : Array FE2) : E2[X] :=
  Basis.message (2^3) (fun j => (hi[j]?.getD 0).toE2) *
    (normVanishing k).map (algebraMap K E2)

def removeHigh (k : Nat) (hi : Array FE2) (T : E2[X]) : E2[X] :=
  T - highPolynomial k hi

theorem high_eval (k : Nat) (hk : k < 17) (hi : Array FE2) (z : FE2) :
    (highPolynomial k hi).eval z.toE2 = (Wire.high (Wire.factors z) k hi).toE2 := by
  rw [highPolynomial,eval_mul,eval_map,← aeval_def,Wire.high,m2B_mul,toE2_mul',
    extension_at z k hk,contract_sum,List.length_take,factors_length,
    show min 3 17 = 3 by decide,mul_comm (aeval z.toE2 (normVanishing k)),
    Basis.message,eval_finsetSum]
  refine congrArg (fun x : E2 => x * aeval z.toE2 (normVanishing k)) ?_
  refine sum_congr rfl fun j hj => ?_
  rw [eval_mul,eval_C,extension_weight z 3 (by decide) (mem_range.mp hj)]

theorem removeHigh_eval (k : Nat) (hk : k < 17) (hi : Array FE2) (T : E2[X]) (c : Check) :
    (removeHigh k hi T).eval c.z.toE2 = lowTerm k hi T c := by
  rw [removeHigh,eval_sub,CharTwo.sub_eq_add,high_eval k hk,lowTerm]

theorem high_message_split {k n : Nat} (hk : k < 64) (hn : n ≤ 2^k)
    (a : Nat → E2) :
    Basis.message (2^k+n) a =
      Basis.message (2^k) a + Basis.message n (fun j => a (2^k+j)) *
        (normVanishing k).map (algebraMap K E2) := by
  unfold Basis.message
  rw [sum_range_add,sum_mul]
  refine congrArg₂ (· + ·) rfl ?_
  refine sum_congr rfl fun i hi => ?_
  rw [Lvm6.Subfield32.X.novel_two_pow_add hk ((mem_range.mp hi).trans_le hn),
    Polynomial.map_mul,mul_assoc]

variable {vk c : Digest} {p : Proof} {f : Front}

theorem high_array_message (hd : Wire.decode vk c p = some f)
    (l : Fin 3) (n : Nat) (fit : n ≤ 2^3) (size : 2*n ≤ tapeWords l) (v : Input) :
    Basis.message (2^3) (fun j =>
      (((List.range n).map (Wire.msg f (targetStep l))).toArray[j]?.getD 0).toE2) =
    Basis.message n (fun j => inputCoeff l p v (lowCount l+j)) := by
  unfold Basis.message
  refine Eq.trans (sum_subset (range_subset_range.mpr fit) ?_).symm ?_
  · intro j _ hj
    have h : ¬ j < n := fun lt => hj (mem_range.mpr lt)
    dsimp only
    rw [List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_none (by simp; omega),
      Option.map_none,Option.getD_none]
    change C (0 : E2) * _ = 0
    rw [map_zero,zero_mul]
  · refine sum_congr rfl fun j hj => ?_
    have lt := mem_range.mp hj
    dsimp only
    rw [List.getElem?_toArray,List.getElem?_map,List.getElem?_range lt,Option.map_some,
      Option.getD_some,target_value hd l (j := j) (by omega),inputCoeff,
      ite_eq_right (by omega : ¬ lowCount l + j < lowCount l),Nat.add_sub_cancel_left]

theorem remove_high_message (hd : Wire.decode vk c p = some f)
    (l : Fin 3) (k n : Nat) (hk : k < 64) (fit : n ≤ 2^3) (hn : n ≤ 2^k)
    (size : 2*n ≤ tapeWords l) (low : lowCount l = 2^k)
    (terms : RowFold.terms l = 2^k+n) (v : Input) :
    removeHigh k ((List.range n).map (Wire.msg f (targetStep l))).toArray (rowTarget l p v) =
      Basis.message (lowCount l) (inputCoeff l p v) := by
  rw [removeHigh,rowTarget,terms,high_message_split hk hn,highPolynomial,
    high_array_message hd l n fit size v,low,add_sub_cancel_right]

theorem first_low (hd : Wire.decode vk c p = some f) (v : Input) :
    removeHigh 16 (firstHi f) (rowTarget 0 p v) =
      Basis.message (lowCount 0) (inputCoeff 0 p v) := by
  exact remove_high_message hd 0 16 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) v

theorem second_low (hd : Wire.decode vk c p = some f) (v : Input) :
    removeHigh 12 (secondHi f) (rowTarget 1 p v) =
      Basis.message (lowCount 1) (inputCoeff 1 p v) := by
  exact remove_high_message hd 1 12 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) v

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem lane_scale_left {m : Nat} (v : (Fin m → Bool) → E2) (T : E2[X]) :
    inlT (fun i => v i • T) =
      fun i : Fin (m+1) → Bool => (if i 0 then (0 : E2) else v (Fin.tail i)) • T := by
  funext i
  change (if i 0 then (0 : E2[X]) else v (Fin.tail i) • T) = _
  cases h : i 0 <;> simp

theorem lane_scale_right {m : Nat} (v : (Fin m → Bool) → E2) (T : E2[X]) :
    inrT (fun i => v i • T) =
      fun i : Fin (m+1) → Bool => (if i 0 then v (Fin.tail i) else (0 : E2)) • T := by
  funext i
  change (if i 0 then v (Fin.tail i) • T else (0 : E2[X])) = _
  cases h : i 0 <;> simp

theorem folded_scale_congr {m : Nat} (es : List Move) (W : Tup E2 m →ₗ[E2] E2)
    {T U : E2[X]}
    (h : ∀ v : (Fin m → Bool) → E2, W (fun i => v i • T) = W (fun i => v i • U)) :
    projectedWeight m es W T = projectedWeight m es W U := by
  induction m generalizing es with
  | zero =>
    have eq := h (fun _ => 1)
    simpa only [one_smul,projectedWeight,LinearMap.comp_apply,constantTuple,
      LinearMap.coe_mk,AddHom.coe_mk,endWeight] using eq
  | succ m ih =>
    simp only [projectedWeight,LinearMap.comp_apply,endWeight]
    refine ih es.tail (foldFn W (es.headD default).r.α.toE2) ?_
    intro v
    rw [foldFn_apply,foldFn_apply,lane_scale_left,lane_scale_left,
      lane_scale_right,lane_scale_right]
    rw [h (fun i => if i 0 then 0 else v (Fin.tail i)),
      h (fun i => if i 0 then v (Fin.tail i) else 0)]

theorem transfer_congr (es : List Move) (enc : Recode) (W : PolyWeight)
    (lam : E2) (cs : List Wire.Check) {T U : E2[X]}
    (h : ∀ v : (Fin 4 → Bool) → E2, enc (fun i => v i • T) = enc (fun i => v i • U)) :
    projectedWeight 4 es (transfer enc W lam cs) T =
      projectedWeight 4 es (transfer enc W lam cs) U := by
  apply folded_scale_congr
  intro v
  simp only [transfer,LinearMap.comp_apply,h v]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt wAt)

theorem inverse_add (n s : Nat) (u v : Nat → E2) (j : Nat) :
    coeffsAt Lvm6.Subfield32.point 16 n s (fun i => u i + v i) j =
      coeffsAt Lvm6.Subfield32.point 16 n s u j +
      coeffsAt Lvm6.Subfield32.point 16 n s v j := by
  induction n generalizing s u v j with
  | zero => rfl
  | succ n ih =>
    simp only [coeffsAt]
    split <;> simp only [ih,ih (s + 2^n) (fun i => u (2^n+i)) (fun i => v (2^n+i))] <;> ring

theorem inverse_scale (n s : Nat) (a : E2) (u : Nat → E2) (j : Nat) :
    coeffsAt Lvm6.Subfield32.point 16 n s (fun i => a * u i) j =
      a * coeffsAt Lvm6.Subfield32.point 16 n s u j := by
  induction n generalizing s u j with
  | zero => rfl
  | succ n ih =>
    simp only [coeffsAt]
    split <;> simp only [ih,ih (s + 2^n) (fun i => u (2^n+i))] <;> ring

theorem inverse_component (l : Fin 3) (k n s : Nat) (u : Nat → E2) (j : Nat) :
    Samples.project l k (coeffsAt Lvm6.Subfield32.point 16 n s u j) =
      coeffsAt Lvm6.Subfield32.point 16 n s (fun i => Samples.project l k (u i)) j := by
  induction n generalizing s u j with
  | zero => rfl
  | succ n ih =>
    have scale (x : K) (y : E2) :
        Samples.project l k (algebraMap K E2 x * y) = x * Samples.project l k y := by
      rw [mul_comm,Samples.project_linear,mul_comm]
    simp only [coeffsAt]
    split <;> simp only [map_sub,scale,ih] <;> rfl

def laneCoefficient (m n r j : Nat) : Tup E2 m →ₗ[E2] E2 where
  toFun P := coeffsAt Lvm6.Subfield32.point 16 n 0
    (fun i => (P (laneBits m r)).eval (algebraMap K E2 (Lvm6.Subfield32.point i))) j
  map_add' P Q := by
    simp only [Pi.add_apply,eval_add]
    exact inverse_add n 0 _ _ j
  map_smul' a P := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_C_mul,eval_mul,eval_C,smul_eq_mul]
    exact inverse_scale n 0 a _ j

def lowRecode (m n count : Nat) : Tup E2 m →ₗ[E2] E2[X] where
  toFun P := message count (fun j => laneCoefficient m n (j%16) (j/16) P)
  map_add' P Q := by
    simp only [message,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a P := by
    simp only [message,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_C_mul,
      map_mul,Finset.mul_sum,mul_assoc]

theorem lane_component {l : Fin 3} {P : Tup E2 (rounds l)} {v : Input}
    (hm : Message l (P ∘ lanes l) v) (k : Nat) (hk : k < Samples.width l)
    (j : Nat) (hj : j < dim l) :
    Samples.project l k (laneCoefficient (rounds l) (bits l) (Samples.laneIndex l k) j P) =
      v k j := by
  have eq := hm k hk j hj
  rw [gridRead,dite_eq_left hk] at eq
  simp only [Decoder.target,Function.comp_apply,lanes,
    Solver.component_eval (algebraMap K E2) (Samples.project l k) (Samples.project_linear l k)] at eq
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,inverse_component]
  exact eq

theorem recode_input (l : Fin 3) (p : Proof)
    {P : Tup E2 (rounds (parentLevel l))} {v : Input}
    (hm : Message (parentLevel l) (P ∘ lanes (parentLevel l)) v) :
    lowRecode (rounds (parentLevel l)) (bits (parentLevel l)) (lowCount l) P =
      message (lowCount l) (inputCoeff l p v) := by
  have hp : parentLevel l ≠ 0 := by unfold parentLevel; split <;> decide
  have width : Samples.width (parentLevel l) = 32 := by unfold parentLevel; split <;> decide
  have bound := (input_layout l).2.2
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  have h0 := lane_component hm (2*(j%16)) (by omega) (j/16) (by omega)
  have h1 := lane_component hm (2*(j%16)+1) (by omega) (j/16) (by omega)
  simp only [Samples.laneIndex,ite_eq_right hp,show 2*(j%16)/2 = j%16 by omega,
    show (2*(j%16)+1)/2 = j%16 by omega] at h0 h1
  rw [inputCoeff,ite_eq_left lt,← h0,← h1]
  simp [Samples.project,hp,
    show 2*(j%16)%2 = 0 by omega]

def recodeBase : Recode := lowRecode 4 (bits 1) (lowCount 0)
def recodeMiddle : Recode := lowRecode 4 (bits 2) (lowCount 1)

theorem recode_base (p : Proof) {P : Tup E2 4} {v : Input}
    (hm : Message 1 (P ∘ lanes 1) v) :
    recodeBase P = message (lowCount 0) (inputCoeff 0 p v) :=
  recode_input 0 p (P := P) hm

theorem recode_middle (p : Proof) {P : Tup E2 4} {v : Input}
    (hm : Message 2 (P ∘ lanes 2) v) :
    recodeMiddle P = message (lowCount 1) (inputCoeff 1 p v) :=
  recode_input 1 p (P := P) hm

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
open Wire (Opened)
open Table (rest)
open OpeningDraw (start blocks)

def baseValue (o : Origin) (f : Front) (a : Answers) (T : Tup E2 0) : E2 :=
  baseFoldWeight f a (o.initial (past f a 220)).1 (o.removeHigh (firstHi f) (T Fin.elim0))

def middleWeight (o : Origin) (f : Front) (a : Answers) (x : Opened) : Weight 1 :=
  nextWeight f a x (o.initial (past f a 220)).1 o.encode

def middleClaim (o : Origin) (f : Front) (a : Answers) (x : Opened) : E2 :=
  middleStart f a x (o.initial (past f a 220)).2

def baseFoldClaim (o : Origin) (f : Front) (a : Answers) :=
  (baseFoldValue f a (o.initial (past f a 220)).2).toE2

def Equation (l : Fin 3) (f : Front) (a : Answers) (xs : Opened) (T : E2[X]) (r : E2) :=
  (batchWith r (fun c => T.eval c.z.toE2 - c.y.toE2) (switchChecks l f a xs)).eval
    (Wire.draw a (start l + blocks l)).toE2 = 0

def OriginRun (o : Origin) (vk c : Digest) (p : Proof) (u : Assignment keys) (L : Log)
    (f : Front) (a : Answers) (x y : Opened) : Prop :=
  ∀ b, Wire.front f a = some b →
    let s := Wire.finalState f a x y b
    ∃ W : Weight 2,
      CleanRun 2 u L f (lastMoves f a) (incomingTop f a) W s.1.toE2 ∧
      endWeight (rounds 2) (lastMoves f a) W (fun _ => rowTarget 2 p (fun _ _ => 0)) = s.2.toE2 ∧
      CleanRun 1 u L f (middleMoves f a) (incomingMiddle f a)
        (middleWeight o f a x) (middleClaim o f a x) ∧
      (∀ P, Eligible 2 u L f (incomingTop f a) W s.1.toE2 P →
        ∃ top, Message 2 (P ∘ lanes 2) top ∧
          Equation 1 f a y (rowTarget 1 p top) (middleResidual o f a x (rowTarget 1 p top))) ∧
      ∀ Q, Eligible 1 u L f (incomingMiddle f a) (middleWeight o f a x) (middleClaim o f a x) Q →
        ∃ mid, Message 1 (Q ∘ lanes 1) mid ∧
          Equation 0 f a x (rowTarget 0 p mid) (baseResidual o f a (rowTarget 0 p mid)) ∧
          ∃ B, ChartInvariant 0 u L f a B (baseValue o f a) (baseFoldClaim o f a) ∧
            ∀ T, DegLE (Samples.degree 0) T → ¬ B T → PublicLanes vk c p (T ∘ lanes 0)

theorem middle_residual_eq (o : Origin) (f : Front) (a : Answers) (x : Opened) (T : E2[X]) :
    endWeight (rounds 1) (middleMoves f a) (middleWeight o f a x) (fun _ => T) -
      foldsC (rounds 1) ((wireRounds f a 1).map RndF.dec) (middleClaim o f a x) =
        middleResidual o f a x T := by
  simp only [middleResidual,middleWeight,middleClaim,middleEnd,projectedWeight,
    LinearMap.comp_apply,constantTuple,LinearMap.coe_mk,AddHom.coe_mk,show rounds 1 = 4 from rfl]
  have same : endWeight (rounds 1) = endWeight 4 := by rfl
  rw [same]

theorem base_residual_eq (o : Origin) (f : Front) (a : Answers) (T : E2[X]) :
    baseValue o f a (fun _ => T) - baseFoldClaim o f a = baseResidual o f a T := by
  simp only [baseValue,baseFoldClaim,baseResidual]

theorem pack_batched {prior : Priors} {T : E2[X]} {r : E2} {xs : Opened}
    (pin : ScalarFixed prior l L f a T r) (eq : Equation l f a xs T r) :
    Batched prior l L f a xs T r := ⟨pin,eq⟩

theorem origin_bridge {vk c : Digest} {x y : Opened} {o : Origin}
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (hx : Openings L f a 0 x)
    (run : OriginRun o vk c p (complete L u) L f a x y) :
    BatchedUpper (priorProgram o (complete L u)) vk c p (complete L u) L f a x y := by
  intro b hb
  obtain ⟨W,run2,terminal,run1,top,mid⟩ := run b hb
  refine ⟨W,run2,terminal,?_⟩
  intro P hp
  obtain ⟨v,msg,eq⟩ := top P hp
  refine ⟨v,msg,middleWeight o f a x,middleClaim o f a x,run1,?_,?_⟩
  · rw [middle_residual_eq]
    exact pack_batched (fixed_priors o u clean ok hd rep hx (rowTarget 1 p v)).2 eq
  intro Q hq
  obtain ⟨w,msg',eq',B,inv,out⟩ := mid Q hq
  refine ⟨w,msg',B,baseValue o f a,baseFoldClaim o f a,inv,?_,out⟩
  rw [base_residual_eq]
  exact pack_batched (fixed_priors o u clean ok hd rep hx (rowTarget 0 p w)).1 eq'

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir

theorem inverse_prefix (n s : Nat) (u v : Nat → E2)
    (same : ∀ i < 2^n, u i = v i) (j : Nat) (hj : j < 2^n) :
    coeffsAt Lvm6.Subfield32.point 16 n s u j =
      coeffsAt Lvm6.Subfield32.point 16 n s v j := by
  induction n generalizing s u v j with
  | zero => exact same j hj
  | succ n ih =>
    rw [pow_succ] at hj same
    have left := ih s u v (fun i hi => same i (by omega))
    have right := ih (s + 2^n) (fun i => u (2^n+i)) (fun i => v (2^n+i))
      (fun i hi => same _ (by omega))
    simp only [coeffsAt]
    split
    next h => rw [left j h,right j h]
    next h => rw [left _ (by omega : j-2^n < 2^n),right _ (by omega : j-2^n < 2^n)]

theorem remove_grid (k : Nat) (hi : Array FE2) (T : E2[X]) (i : Nat) (h : i < 2^k) :
    (removeHigh k hi T).eval (algebraMap K E2 (Lvm6.Subfield32.point i)) =
      T.eval (algebraMap K E2 (Lvm6.Subfield32.point i)) := by
  have vanish : vanishingAt k (Lvm6.Subfield32.point i) = 0 :=
    (vanishingAt_eq_zero_iff _ _).mpr (mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩)
  rw [removeHigh,eval_sub,highPolynomial,eval_mul,eval_map,eval₂_at_apply,
    eval_normVanishing,normVanishingAt,vanish,zero_mul,map_zero,mul_zero,sub_zero]

theorem low_recode_grid (m n count : Nat) (size : count ≤ 16 * 2^n)
    (P Q : Tup E2 m)
    (grid : ∀ r i, i < 2^n →
      (P r).eval (algebraMap K E2 (Lvm6.Subfield32.point i)) =
      (Q r).eval (algebraMap K E2 (Lvm6.Subfield32.point i))) :
    lowRecode m n count P = lowRecode m n count Q := by
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  have eq : laneCoefficient m n (j%16) (j/16) P =
      laneCoefficient m n (j%16) (j/16) Q := by
    simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk]
    apply inverse_prefix
    · exact grid _
    · omega
  rw [eq]

theorem recode_cut (hi : Array FE2) (T : E2[X]) (v : (Fin 4 → Bool) → E2) :
    recodeBase (fun i => v i • T) =
      recodeBase (fun i => v i • removeHigh 12 hi T) := by
  unfold recodeBase
  apply low_recode_grid 4 (bits 1) (lowCount 0) (by decide)
  intro r i h
  change i < 2^12 at h
  rw [smul_eq_C_mul,smul_eq_C_mul,eval_mul,eval_mul,remove_grid 12 hi T i h]

theorem recode_transfer_cut (es : List Move) (W : PolyWeight) (lam : E2)
    (cs : List Wire.Check) (hi : Array FE2) (T : E2[X]) :
    projectedWeight 4 es (transfer recodeBase W lam cs) T =
      projectedWeight 4 es (transfer recodeBase W lam cs) (removeHigh 12 hi T) :=
  transfer_congr es recodeBase W lam cs (recode_cut hi T)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
open Wire (Opened)
open Table (rest)
theorem base_equation (o : Origin) (f : Front) (a : Answers) (x : Opened)
    (Q : Tup E2 4) (T : E2[X])
    (low : ∀ c : Wire.Check, (o.encode Q).eval c.z.toE2 = lowTerm 16 (firstHi f) T c)
    (cut : o.removeHigh (firstHi f) T = o.encode Q)
    (eq : middleWeight o f a x Q = middleClaim o f a x) :
    Equation 0 f a x T (baseResidual o f a T) := by
  unfold baseResidual Equation
  simp only [middleWeight,nextWeight,middleClaim,middleStart] at eq
  rw [show OpeningDraw.start 0 + OpeningDraw.blocks 0 = 287 by decide]
  dsimp only
  rw [cut]
  generalize baseFoldWeight f a (o.initial (past f a 220)).1 = W at eq ⊢
  generalize (baseFoldValue f a (o.initial (past f a 220)).2).toE2 = σ at eq ⊢
  generalize switchChecks 0 f a x = cs at eq ⊢
  generalize Wire.draw a 287 = lam at eq ⊢
  exact @transfer_batch W o.encode Q T 16 (firstHi f) cs lam σ low eq

theorem middle_equation (o : Origin) (f : Front) (a : Answers) (x y : Opened)
    (enc : Recode) (P : Tup E2 4) (T : E2[X])
    (low : ∀ c : Wire.Check, (enc P).eval c.z.toE2 = lowTerm 12 (secondHi f) T c)
    (cut : projectedWeight 4 (middleMoves f a) (middleWeight o f a x) T =
      projectedWeight 4 (middleMoves f a) (middleWeight o f a x) (enc P))
    (eq : topWeight f a y (middleWeight o f a x) enc P =
      (batchWith (middleEnd f a x (o.initial (past f a 220)).2)
        (fun c => (claimTerm 12 (secondHi f) c).toE2) (switchChecks 1 f a y)).eval
        (Wire.draw a 338).toE2) :
    Equation 1 f a y T (middleResidual o f a x T) := by
  simp only [middleResidual,Equation,show OpeningDraw.start 1 + OpeningDraw.blocks 1 = 338 by decide]
  unfold middleWeight at cut eq
  unfold topWeight at eq
  rw [cut]
  generalize projectedWeight 4 (middleMoves f a) (nextWeight f a x (o.initial (past f a 220)).1 o.encode) = W at eq ⊢
  generalize middleEnd f a x (o.initial (past f a 220)).2 = σ at eq ⊢
  generalize switchChecks 1 f a y = cs at eq ⊢
  generalize Wire.draw a 338 = lam at eq ⊢
  exact @transfer_batch W enc P T 12 (secondHi f) cs lam σ low eq

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
open Wire (Opened)
open Table (rest)
abbrev InitRule := Log → Weight 0 × FE2

def wiredOrigin (init : InitRule) : Origin := ⟨init,recodeBase,removeHigh 16⟩

theorem concrete_base {vk c : Digest} (hd : Wire.decode vk c p = some f)
    (init : InitRule) (x : Opened) (Q : Tup E2 4)
    (msg : Message 1 (Q ∘ lanes 1) v)
    (eq : middleWeight (wiredOrigin init) f a x Q = middleClaim (wiredOrigin init) f a x) :
    Equation 0 f a x (rowTarget 0 p v) (baseResidual (wiredOrigin init) f a (rowTarget 0 p v)) := by
  have cut : removeHigh 16 (firstHi f) (rowTarget 0 p v) = recodeBase Q :=
    (first_low hd v).trans (recode_base p msg).symm
  refine base_equation (wiredOrigin init) f a x Q _ ?_ cut eq
  intro d
  change (recodeBase Q).eval d.z.toE2 = _
  rw [← cut,removeHigh_eval 16 (by decide)]

theorem concrete_top_low {vk c : Digest} (hd : Wire.decode vk c p = some f)
    (P : Tup E2 4) (msg : Message 2 (P ∘ lanes 2) v) :
    removeHigh 12 (secondHi f) (rowTarget 1 p v) = recodeMiddle P ∧
    ∀ d : Wire.Check, (recodeMiddle P).eval d.z.toE2 = lowTerm 12 (secondHi f) (rowTarget 1 p v) d := by
  have cut := (second_low hd v).trans (recode_middle p msg).symm
  refine ⟨cut,?_⟩
  intro d
  rw [← cut,removeHigh_eval 12 (by decide)]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
open Wire (Opened)
open Table (rest)
def finalWeight (init : InitRule) (f : Front) (a : Answers) (x y : Opened) : Weight 2 :=
  topWeight f a y (middleWeight (wiredOrigin init) f a x) recodeMiddle

theorem concrete_middle {vk c : Digest} (hd : Wire.decode vk c p = some f)
    (init : InitRule) (x y : Opened) (b : Wire.Base) (P : Tup E2 4)
    (msg : Message 2 (P ∘ lanes 2) v)
    (initial : (init (past f a 220)).2 = frontClaim b a)
    (eq : finalWeight init f a x y P = (Wire.finalState f a x y b).1.toE2) :
    Equation 1 f a y (rowTarget 1 p v) (middleResidual (wiredOrigin init) f a x (rowTarget 1 p v)) := by
  obtain ⟨cut,low⟩ := concrete_top_low hd P msg
  refine middle_equation (wiredOrigin init) f a x y recodeMiddle P _ low ?_ ?_
  · rw [← cut]
    simp only [middleWeight,nextWeight,wiredOrigin]
    exact recode_transfer_cut _ _ _ _ _ _
  · rw [final_state_claim,← initial] at eq
    exact eq

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Lvm6.Subfield32.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds Ready)
open Samples (degree width received)
open Decoder (target recoverLevel)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {l : Fin 3} {P : Fin (2^rounds l) → E2[X]} {u : Nat → Nat → K}

/-- The stronger whole-polynomial assumption remains sufficient. -/
theorem message_of_expansion
    (hm : ∀ k (hk : k < width l), target l P k hk =
      ∑ j ∈ Finset.range (dim l), C (u k j) * novel j) : Message l P u := by
  intro k hk j hj
  rw [gridRead,dite_eq_left hk]
  exact grid_coeffs (limits l).1 _ _ (hm k hk) j hj

theorem grid_read_message (l : Fin 3) (P : Fin (2^rounds l) → E2[X]) :
    Message l P (gridRead l P) := fun _ _ _ _ => rfl

theorem grid_read_delivered {M : Mem} (h : Normalized l P M (width l)) :
    Delivered l M (gridRead l P) :=
  delivered h (grid_read_message l P)

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
open Wire (Opened)
open Table (rest)

theorem grid_base_target {vk c : Digest} (hd : Wire.decode vk c p = some f) (Q : Tup E2 4) :
    removeHigh 16 (firstHi f) (rowTarget 0 p (gridRead 1 (Q ∘ lanes 1))) = recodeBase Q :=
  (first_low hd _).trans (recode_base p (P := Q) (grid_read_message 1 _)).symm

theorem grid_middle_target {vk c : Digest} (hd : Wire.decode vk c p = some f) (P : Tup E2 4) :
    removeHigh 12 (secondHi f) (rowTarget 1 p (gridRead 2 (P ∘ lanes 2))) = recodeMiddle P :=
  (second_low hd _).trans (recode_middle p (P := P) (grid_read_message 2 _)).symm

end
end Lvm6.Balanced.Adaptive

