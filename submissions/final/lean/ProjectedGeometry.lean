import ProjectedSample
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Pi

-- ProjectedHigh.lean
section
/- Weighted transfer for 25 independent labels. Adapted from the prior
   profile's QuadTaskHighState, QuadECExpansion and QuadTaskHighRows.
   All numerical inequalities use the new window length and score.
   The geometric condition Incidence is an explicit premise. -/
namespace Lvm6.ProjectedCode.Width25
abbrev Taps (H:Type):=Outer.Weights H
end Lvm6.ProjectedCode.Width25
section SourceQuadTaskHighCycle
namespace Lvm6.ProjectedCode.Width25.High
open Finset
open scoped Classical NNReal
noncomputable section
section Cycle
variable {S:Type} [Fintype S] (K:S→S→ℝ≥0)
def walk {n:Nat} (i:S) (f:Fin n→S) (j:S):ℝ≥0 :=
  ∏ a:Fin (n + 1),K (Fin.cons (α:=fun _ => S) i f a) (Fin.snoc (α:=fun _ => S) f j a)
theorem walk_bound (v:S→ℝ≥0) (Z:ℝ≥0)
    (h : ∀ i,∑ j,K i j * v j≤Z * v i)
    (n:Nat) (i j:S) :
    (∑ f:Fin n→S,walk K i f j) * v j≤Z^(n+1) * v i:=by
  induction n generalizing i with
  | zero =>
    have hs:=(single_le_sum (f:=fun t => K i t * v t)
      (fun _ _ => zero_le) (mem_univ j)).trans (h i)
    simpa [walk,Fin.prod_univ_succ,Fin.snoc_zero] using hs
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1) => S)),Fintype.sum_prod_type]
    have hs (k:S) (f:Fin n→S) :
        walk K i (Fin.cons k f) j=K i k * walk K k f j:=by
      unfold walk
      rw [← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
    simp only [Fin.consEquiv_apply,hs,← mul_sum]
    rw [sum_mul]
    calc
      _ ≤ ∑ k,K i k * (Z^(n+1) * v k):=by
        apply sum_le_sum
        intro k _
        rw [mul_assoc]
        exact mul_le_mul_right (ih k) _
      _=Z^(n+1) * (∑ k,K i k * v k):=by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => mul_left_comm _ _ _
      _≤Z^(n+1) * (Z * v i):=mul_le_mul_right (h i) _
      _=_:=by rw [pow_succ Z (n+1),mul_assoc]
def cycle {n:Nat} [NeZero n] (f:Fin n→S) :=
  ∏ a,K (f a) (f (a + 1))
theorem cycle_bound (v:S→ℝ≥0) (Z:ℝ≥0)
    (hv : ∀ i,0 < v i) (h : ∀ i,∑ j,K i j * v j≤Z * v i) (n:Nat) :
    (∑ f:Fin (n+1)→S,cycle K f)≤Fintype.card S * Z^(n+1):=by
  have hc (i:S) (f:Fin n→S):cycle K (Fin.cons i f)=walk K i f i:=by
    apply prod_congr rfl
    intro a _
    induction a using Fin.lastCases with
    | last => rw [Fin.last_add_one,Fin.cons_zero,Fin.snoc_last]
    | cast a =>
      have ha:a.castSucc + 1=a.succ:=by
        apply Fin.ext
        rw [Fin.val_add_one,ite_eq_right (Fin.castSucc_ne_last a)]
        rfl
      rw [ha,Fin.cons_succ,Fin.snoc_castSucc]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1) => S)),Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,hc]
  calc
    _ ≤ ∑ _:S,Z^(n+1):=sum_le_sum fun i _ =>
      (mul_le_mul_iff_left₀ (hv i)).mp (walk_bound K v Z h n i i)
    _=_:=by rw [sum_const,card_univ,nsmul_eq_mul]
end Cycle
end
end Lvm6.ProjectedCode.Width25.High
end SourceQuadTaskHighCycle
section SourceQuadTaskHighState
namespace Lvm6.ProjectedCode.Width25.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
abbrev Support:=Finset (Fin 25)
abbrev State:={p:Support × Fin 25 // p.1.card≠1∧p.2.val≤p.1.card - 1}
def labels (s:State):=s.val.1
def loss (s:State):=s.val.2.val
def rank (s:State):=(labels s).card - 1
theorem state_count {n:Nat} (p:Finset (Fin n) × Fin n→Prop) [DecidablePred p] :
    Fintype.card {x // p x}≤2^n*n:=by
  have h:=Fintype.card_subtype_le p
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin] at h
  exact h
theorem states:Fintype.card State≤2^30 :=
  (state_count (n:=25) (fun p => p.1.card≠1∧p.2.val≤p.1.card - 1)).trans
    (show (2:Nat)^25*25≤2^30 by decide)
def x:ℝ≥0:=4903652 / 100000000
def z:ℝ≥0:=2627802 / 100000000
def r:ℝ≥0:=1 / 10000
def base:ℝ≥0:=10352649239 / 10000000000
def bonus (a:Nat):ℝ≥0:=if a=0 then 1 else z * x^a
def degree (a t:Nat):ℝ≥0 := ↑(a - t + 1)^t
def common (a t:Nat):ℝ≥0 := ↑((a+1).choose (t+1))
def vector (s:State):ℝ≥0 :=
  if loss s=0 then 1 else 2 * r * common (rank s) (loss s)
theorem common_one {t a:Nat} (h:t≤a):1≤common a t:=by
  unfold common
  exact_mod_cast (Nat.choose_pos (Nat.succ_le_succ h):1≤_)
theorem vector_pos (s:State):0 < vector s:=by
  unfold vector
  split
  · exact one_pos
  have hc:=lt_of_lt_of_le zero_lt_one (common_one (show loss s≤rank s from s.property.2))
  unfold r
  positivity
def extra (i j:State):Prop :=
  loss i=loss j∧0 < loss i∧(labels i∩labels j).card≤loss i
def damping (i j:State):ℝ≥0 :=
  r^(loss i - loss j + (loss j - loss i)) * (if extra i j then r^2 else 1)
def edge (i j:State):ℝ≥0 :=
  (1/2^32)^(rank j) * degree (rank j) (loss j) * damping i j
def kernel (i j:State):ℝ≥0 :=
  bonus (rank j) * degree (rank j) (loss j) * damping i j
theorem base_one:1≤base:=by
  rw [base,le_div_iff₀ (by positivity)]
  norm_num
theorem base_bit:2≤base^20:=by
  rw [base,div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast (show (2:Nat)*10000000000^20≤10352649239^20 by decide)
set_option exponentiation.threshold 1000 in
theorem base_x:base^553 * (1/2^32)≤x:=by
  rw [base,x,div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show (10352649239:Nat)^553 * 1 * 100000000≤4903652 * (10000000000^553 * 2^32) by decide)
theorem base_z:1≤z * base^105:=by
  rw [base,z,div_pow,div_mul_div_comm,le_div_iff₀ (by positivity)]
  exact_mod_cast (show 1*((100000000:Nat)*10000000000^105)≤2627802 * 10352649239^105 by decide)
theorem score_bonus (h:Nat) :
    base^(score h) * (1/2^32)^(h-1)≤bonus (h-1):=by
  by_cases hh:2≤h
  · have hscore:score h + 105=553 * (h - 1):=by
      rw [score,ite_eq_left hh]
      omega
    rw [bonus,ite_eq_right (show h-1≠0 by omega)]
    apply (mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le base_one) 105)).mp
    rw [mul_right_comm,← pow_add,hscore,pow_mul,← mul_pow,mul_right_comm z]
    exact (pow_le_pow_left' base_x _).trans (le_mul_of_one_le_left zero_le base_z)
  · have hz:h - 1=0:=by omega
    simp [score,hh,hz,bonus]
theorem score_cycle (f:Row→State) :
    base^(∑ j,score (labels (f j)).card) * cycle edge f≤cycle kernel f:=by
  have hs:=Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => score (labels (f j)).card)
  rw [← hs,← prod_pow_eq_pow_sum,cycle,cycle,← prod_mul_distrib]
  apply prod_le_prod
  intro j _
  change base^(score (labels (f (j+1))).card) * edge (f j) (f (j+1))≤_
  rw [edge,kernel,← mul_assoc,← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_left (score_bonus _) _) _
set_option exponentiation.threshold 3000 in
theorem chunk:(15807/10000:ℝ≥0)^2021≤2^1335:=by
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast (show (15807:Nat)^2021≤2^1335 * 10000^2021 by decide +kernel)
set_option exponentiation.threshold 1000 in
theorem tail:(15807/10000:ℝ≥0)^729≤2^482:=by
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast (show (15807:Nat)^729≤2^482 * 10000^729 by decide +kernel)
theorem budget :
    (2:ℝ≥0)^197 * 2^(32*24*65536) * (Fintype.card State * (15807/10000)^4194304)
      ≤ base^1062050071:=by
  have hs:(Fintype.card State:ℝ≥0)≤2^30:=by exact_mod_cast states
  have hc:(15807/10000:ℝ≥0)^4194304≤2^(1335*2075+482):=by
    rw [show 4194304=2021*2075+729 by decide,pow_add,pow_mul,pow_add,pow_mul]
    exact mul_le_mul' (pow_le_pow_left' chunk _) tail
  refine (mul_le_mul_right (mul_le_mul' hs hc) _).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  apply (pow_le_pow_left' base_bit _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ base_one (by decide)
theorem weighted
    (hr : ∀ i,∑ j,kernel i j * vector j≤15807/10000 * vector i) :
    (2:ℝ≥0)^197 * 2^(32*24*65536) * (∑ f:Row→State,cycle kernel f)
      ≤ base^1062050071 :=
  (mul_le_mul_right (cycle_bound kernel vector (15807/10000) vector_pos hr 4194303) _).trans budget
end
end Lvm6.ProjectedCode.Width25.High
end SourceQuadTaskHighState
section SourceQuadTaskHighIncidence
namespace Lvm6.ProjectedCode.Width25.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] (P:Domain H)
abbrev Differences (H:Type):=Fin 24→Scalar H
def translate (d:Differences H):Fin 25→Scalar H:=Fin.cons 0 d
def solutions (d:Differences H) (j:Row) (I:Support):Finset (Taps H) :=
  univ.filter fun v => ∀ i∈I,∀ k∈I,
    Outer.rows P (fun _ => v) j (translate d i)=Outer.rows P (fun _ => v) j (translate d k)
def rate (a t:Nat):ℝ≥0:=((2:ℝ≥0)^32)^t * (1/2^32)^a
def covers (d:Differences H) (j:Row) (I:Support) (t:Nat):Prop :=
  ((solutions P d j I).card:ℝ≥0)≤Fintype.card (Taps H) * rate (I.card - 1) t
def exactLoss (d:Differences H) (j:Row) (s:State):Prop :=
  (solutions P d j (labels s)).Nonempty∧covers P d j (labels s) (loss s) ∧
    ∀ t < loss s,¬covers P d j (labels s) t
def stratum (f:Row→State):Finset (Differences H) :=
  univ.filter fun d => LinearIndependent H d ∧ ∀ j,exactLoss P d j (f j)
def incidenceEdge (i j:State):ℝ≥0 :=
  degree (rank j) (loss j) * damping i j / ((2:ℝ≥0)^32)^(loss j)
/-- This is the additional geometric hypothesis on the cyclic parent.
    It counts translated tuples for one prescribed pattern of supports
    and losses, before any random table is chosen. -/
def Incidence:Prop :=
  ∀ f:Row→State,((stratum P f).card:ℝ≥0)≤2^(32*24*65536) * cycle incidenceEdge f
def tables (f:Row→State) (d:Differences H):Finset (Table H) :=
  Fintype.piFinset fun j => solutions P d j (labels (f j))
def event (f:Row→State):=(stratum P f).biUnion (tables P f)
def patterns:Finset (Row→State) :=
  univ.filter fun f => 1062050071 ≤ ∑ j,score (labels (f j)).card
theorem covers_full (d:Differences H) (j:Row) (I:Support) :
    covers P d j I (I.card - 1):=by
  rw [covers,rate,← mul_pow,mul_one_div,div_self (by positivity),one_pow,mul_one]
  exact Nat.cast_le.mpr (card_le_univ _)
theorem choose_loss (d:Differences H) (j:Row) (I:Support)
    (hI:I.card≠1) (hne:(solutions P d j I).Nonempty) :
    ∃ s:State,labels s=I∧exactLoss P d j s:=by
  have h : ∃ t,covers P d j I t:=⟨_,covers_full P d j I⟩
  have ht:=Nat.find_min' h (covers_full P d j I)
  have hc:=card_le_univ I
  rw [Fintype.card_fin] at hc
  exact ⟨⟨(I,⟨Nat.find h,by omega⟩),hI,ht⟩,rfl,hne,Nat.find_spec h,fun _ => Nat.find_min h⟩
def occupied (I:Support):=if I.card=1 then ∅ else I
theorem occupied_ok (I:Support) :
    (occupied I).card≠1∧occupied I ⊆ I∧score (occupied I).card=score I.card:=by
  by_cases h:I.card=1
  · simp [occupied,h,score]
  · simp [occupied,h]
omit [Fintype H] [DecidableEq H] in
theorem translated (f:Fin 25→Scalar H) (i:Fin 25) :
    translate (fun k:Fin 24 => f k.succ - f 0) i=f i - f 0:=by
  induction i using Fin.cases with
  | zero => simp [translate]
  | succ k => simp [translate]
theorem cover_from_sets (u:Table H) (y:Row→H) (f:Fin 25→Scalar H)
    (I:Row→Support) (hit : ∀ j,∀ i∈I j,Outer.rows P u j (f i)=y j)
    (hf:independent f) (hs:1062050071 ≤ ∑ j,score (I j).card) :
    ∃ g∈patterns,u∈event P g:=by
  let d:=fun k:Fin 24 => f k.succ - f 0
  have sol (j:Row):u j∈solutions P d j (occupied (I j)):=by
    rw [solutions,mem_filter_univ]
    intro i hi k hk
    change Outer.rows P u j (translate d i)=Outer.rows P u j (translate d k)
    rw [translated,translated,map_sub,map_sub,hit j i ((occupied_ok _).2.1 hi),
      hit j k ((occupied_ok _).2.1 hk)]
  choose g hg he using fun j => choose_loss P d j (occupied (I j)) (occupied_ok _).1 ⟨_,sol j⟩
  refine ⟨g,?_,?_⟩
  case refine_2 =>
    rw [event,mem_biUnion]
    refine ⟨d,?_,?_⟩
    · rw [stratum,mem_filter_univ]
      exact ⟨hf,he⟩
    · rw [tables,Fintype.mem_piFinset]
      intro j
      rw [hg]
      exact sol j
  · rw [patterns,mem_filter_univ]
    exact hs.trans_eq (sum_congr rfl fun j _ => by rw [hg,(occupied_ok _).2.2])
theorem cover:highScore P ⊆ patterns.biUnion (event P):=by
  intro u
  rw [mem_biUnion,highScore,mem_filter_univ]
  intro hu
  refine hu.elim fun y hy => hy.elim fun f hf => ?_
  refine cover_from_sets P u y f (fun j => univ.filter fun i => j∈matchSet P u y f i)
    ?_ hf.1 hf.2
  intro j i
  rw [mem_filter_univ,matchSet,mem_filter_univ]
  exact id
theorem tables_count (f:Row→State) (d:Differences H) :
    d∈stratum P f →
    ((tables P f d).card:ℝ≥0)≤Fintype.card (Table H) *
      ∏ j,rate (rank (f j)) (loss (f j)):=by
  rw [tables,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  rw [stratum,mem_filter_univ]
  intro hd
  exact prod_le_prod fun j _ => (hd.2 j).2.1
theorem cancel_loss (f:Row→State) :
    cycle incidenceEdge f * (∏ j,rate (rank (f j)) (loss (f j)))=cycle edge f:=by
  have hs:=Equiv.prod_comp (Equiv.addRight (1:Row)) (fun j => rate (rank (f j)) (loss (f j)))
  rw [← hs,cycle,cycle,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  change incidenceEdge (f j) (f (j+1)) * rate (rank (f (j+1))) (loss (f (j+1)))=_
  rw [incidenceEdge,rate,← mul_assoc,div_mul_cancel₀ _ (by positivity),edge]
  ac_rfl
theorem union_card {A B:Type} [DecidableEq B] (s:Finset A) (g:A→Finset B) :
    ((s.biUnion g).card:ℝ≥0) ≤ ∑ i∈s,((g i).card:ℝ≥0):=by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le
theorem event_count (hi:Incidence P) (f:Row→State) :
    ((event P f).card:ℝ≥0)≤Fintype.card (Table H) * 2^(32*24*65536) * cycle edge f:=by
  apply (union_card (stratum P f) (tables P f)).trans
  apply (sum_le_card_nsmul _ _ _ (tables_count P f)).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_left (hi f) _).trans
  rw [← cancel_loss,mul_mul_mul_comm,mul_comm _ (Fintype.card (Table H):ℝ≥0)]
end
end Lvm6.ProjectedCode.Width25.High
end SourceQuadTaskHighIncidence
section SourceQuadTaskHigh
namespace Lvm6.ProjectedCode.Width25.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
theorem aggregate {S A:Type} [Fintype S] [Fintype A] [DecidableEq A]
    (E:Finset A) (F:Finset S) (g:S→Finset A) (w W:S→ℝ≥0)
    (B C:ℝ≥0) (hB:0 < B)
    (hE:E ⊆ F.biUnion g)
    (hg : ∀ f,((g f).card:ℝ≥0)≤Fintype.card A * C * w f)
    (hw : ∀ f∈F,B * w f≤W f)
    (hW:(2:ℝ≥0)^197 * C * (∑ f,W f)≤B) :
    E.card * 2^197≤Fintype.card A:=by
  have ht:(E.card:ℝ≥0) ≤ ∑ f∈F,((g f).card:ℝ≥0) :=
    (Nat.cast_le.mpr (card_le_card hE)).trans (union_card F g)
  have hb:B * E.card≤Fintype.card A * C * ∑ f,W f:=by
    refine (mul_le_mul_right (ht.trans (sum_le_sum (fun f _ => hg f))) _).trans ?_
    rw [← mul_sum,mul_left_comm B]
    apply mul_le_mul_right
    rw [mul_sum]
    exact (sum_le_sum hw).trans (sum_le_sum_of_subset (subset_univ _))
  have ha:=mul_le_mul_left hb (2^197)
  rw [mul_assoc B,mul_assoc (Fintype.card A:ℝ≥0),mul_assoc (Fintype.card A:ℝ≥0),
    mul_comm (C * _) (2^197),← mul_assoc _ C] at ha
  have h:=ha.trans (mul_le_mul_right hW _)
  rw [mul_comm _ B] at h
  exact_mod_cast (mul_le_mul_iff_right₀ hB).mp h
variable {H:Type} [Field H] [Fintype H] [DecidableEq H]
theorem highScore_bound (P:Domain H) (hi:Incidence P)
    (hr : ∀ i,∑ j,kernel i j * vector j≤15807/10000 * vector i) :
    (highScore P).card * 2^197≤Fintype.card (Table H):=by
  refine aggregate (highScore P) patterns (event P) (cycle edge) (cycle kernel)
    (base^1062050071) (2^(32*24*65536)) (pow_pos (zero_lt_one.trans_le base_one) _)
    (cover P) (event_count P hi) ?_ (weighted hr)
  intro f
  rw [patterns,mem_filter_univ]
  intro hf
  exact (mul_le_mul_left (pow_le_pow_right₀ base_one hf) _).trans (score_cycle f)
end
end Lvm6.ProjectedCode.Width25.High
end SourceQuadTaskHigh
section SourceQuadTaskHighCoefficients
namespace Lvm6.ProjectedCode.Width25.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
def tally (f:Nat→Nat):Nat→Nat
  | 0 => 0
  | n+1 => tally f n + f n
def denom:=100000000 * 100000000^24
def bN (a:Nat):=if a=0 then denom else 2627802 * 4903652^a * 100000000^(24-a)
def countN (a:Nat):=if a=0 then 1 else Nat.fast_choose 25 (a+1)
def wN (a t:Nat):=bN a * (a-t+1)^t * Nat.fast_choose (a+1) (t+1)
def zeroN:=tally (fun a => countN a * bN a) 25
def totalN:=tally (fun t => if t=0 then 0 else
  tally (fun a => countN a * wN a t) 25) 25
def sharedN (t:Nat):=tally (fun a => Nat.fast_choose (24-t) (a-t) * wN a t) 25
def allGood:Nat→Bool
  | 0 => true
  | n+1 => allGood n && decide (5 * sharedN (n+1)≤3 * denom)
set_option maxHeartbeats 2000000 in
theorem check_zero:zeroN * 1000000≤1580692 * denom:=by decide +kernel
set_option maxHeartbeats 2000000 in
theorem check_total:totalN≤8 * denom:=by decide +kernel
set_option maxHeartbeats 2000000 in
theorem check_shared:allGood 24=true:=by decide +kernel
theorem shared_ok (t n:Nat) (ht:0 < t) (hn:t≤n) (hc:allGood n=true) :
    5 * sharedN t≤3 * denom:=by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allGood,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases Nat.eq_or_lt_of_le hn with rfl | h
    · exact hc.2
    · exact ih (Nat.le_of_lt_succ h) hc.1
def mass (a t:Nat):=bonus a * degree a t * common a t
theorem denom_pos:(0:ℝ≥0) < denom:=by
  exact_mod_cast (show 0 < denom by decide)
theorem bN_eq {a:Nat} (ha:a < 25):(bN a:ℝ≥0)=bonus a * denom:=by
  by_cases h:a=0
  · simp [bN,bonus,h]
  rw [bN,bonus,ite_eq_right h,ite_eq_right h,z,x,div_pow,div_mul_div_comm,denom]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  have he:(100000000:ℝ≥0)^(24-a) * 100000000^a=100000000^24:=by
    rw [← pow_add,Nat.sub_add_cancel (show a≤24 by omega)]
  rw [← he]
  ring
theorem wN_eq {a:Nat} (ha:a < 25) (t:Nat) :
    (wN a t:ℝ≥0)=mass a t * denom:=by
  rw [wN,Nat.cast_mul,Nat.cast_mul,bN_eq ha,Nat.cast_pow,← Nat.choose_eq_fast_choose]
  unfold mass degree common
  ac_rfl
theorem tally_eq (f:Nat→Nat) (g:Nat→ℝ≥0) (n:Nat)
    (h : ∀ a < n,(f a:ℝ≥0)=g a * denom) :
    (tally f n:ℝ≥0)=(∑ a∈range n,g a) * denom:=by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,Nat.cast_add,sum_range_succ,add_mul,ih (fun a ha => h a (by omega)),h n (by omega)]
theorem zero_mass :
    (∑ a∈range 25,countN a * bonus a)≤1580692 / 1000000:=by
  have he:(zeroN:ℝ≥0)=(∑ a∈range 25,countN a * bonus a) * denom:=by
    apply tally_eq
    intro a ha
    rw [Nat.cast_mul,bN_eq ha,mul_assoc]
  have hn:(zeroN:ℝ≥0) * 1000000≤1580692 * denom:=by exact_mod_cast check_zero
  rw [he,mul_right_comm] at hn
  exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_iff_left₀ denom_pos).mp hn)
theorem total_mass :
    (∑ t∈range 25,if t=0 then 0 else ∑ a∈range 25,countN a * mass a t)≤8:=by
  have he:(totalN:ℝ≥0) =
      (∑ t∈range 25,if t=0 then 0 else ∑ a∈range 25,countN a * mass a t) * denom:=by
    apply tally_eq
    intro t _
    by_cases ht:t=0
    · simp [ht]
    rw [ite_eq_right ht,ite_eq_right ht]
    apply tally_eq
    intro a ha
    rw [Nat.cast_mul,wN_eq ha,mul_assoc]
  have hn:(totalN:ℝ≥0)≤8 * denom:=by exact_mod_cast check_total
  rw [he] at hn
  exact (mul_le_mul_iff_left₀ denom_pos).mp hn
theorem shared_mass (t:Nat) (ht:0 < t) (hn:t≤24) :
    (∑ a∈range 25,((24-t).choose (a-t):ℝ≥0) * mass a t)≤3/5:=by
  have he:(sharedN t:ℝ≥0) =
      (∑ a∈range 25,((24-t).choose (a-t):ℝ≥0) * mass a t) * denom:=by
    apply tally_eq
    intro a ha
    rw [Nat.cast_mul,wN_eq ha,← Nat.choose_eq_fast_choose,mul_assoc]
  have h:(5:ℝ≥0) * sharedN t≤3 * denom:=by
    exact_mod_cast shared_ok t 24 ht hn check_shared
  rw [he,← mul_assoc,mul_comm (5:ℝ≥0)] at h
  exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_iff_left₀ denom_pos).mp h)
end
end Lvm6.ProjectedCode.Width25.High
end SourceQuadTaskHighCoefficients
section SourceQuadTaskHighSupports
namespace Lvm6.ProjectedCode.Width25.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
theorem rank_lt (i:State):rank i < 25:=by
  have h:=card_le_univ (labels i)
  rw [Fintype.card_fin] at h
  unfold rank
  omega
theorem loss_lt (i:State):loss i < 25:=i.val.2.isLt
theorem size_of_pos {i:State} (h:0 < rank i):(labels i).card=rank i + 1:=by
  unfold rank at *
  omega
theorem empty_of_zero {i:State} (h:rank i=0):labels i = ∅ := by
  have hi:(labels i).card≠1:=i.property.1
  unfold rank at h
  exact card_eq_zero.mp (by omega)
theorem state_eq {i j:State} (h:labels i=labels j) (e:loss i=loss j):i=j :=
  Subtype.ext (Prod.ext h (Fin.ext e))
theorem support_count (S:Finset State) (a t:Nat)
    (ht : ∀ j∈S,loss j=t) (ha : ∀ j∈S,rank j=a) :
    S.card≤countN a:=by
  by_cases h:a=0
  · rw [countN,ite_eq_left h]
    refine card_le_one.mpr fun i hi j hj => state_eq ?_ ((ht i hi).trans (ht j hj).symm)
    rw [empty_of_zero ((ha i hi).trans h),empty_of_zero ((ha j hj).trans h)]
  have hmap:Set.MapsTo labels ↑S ↑((univ:Support).powersetCard (a+1)):=by
    intro j hj
    rw [mem_coe,mem_powersetCard]
    refine ⟨subset_univ _,?_⟩
    have he:=ha j hj
    rw [size_of_pos (show 0 < rank j by omega),he]
  have hc:=card_le_card_of_injOn labels hmap
    (fun i hi j hj e => state_eq e ((ht i hi).trans (ht j hj).symm))
  rwa [card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_eq_fast_choose,
    ← (show countN a=Nat.fast_choose 25 (a+1) by rw [countN,ite_eq_right h])] at hc
def shares (i j:State):Prop :=
  loss i=loss j∧loss i < (labels i∩labels j).card
theorem shared_count (i:State) (S:Finset State) (a:Nat) (hi:0 < loss i)
    (hs : ∀ j∈S,shares i j) (ha : ∀ j∈S,rank j=a) :
    S.card≤(rank i+1).choose (loss i+1) * (24-loss i).choose (a-loss i):=by
  by_cases h:S.Nonempty
  · obtain ⟨j,hj⟩:=h
    have hl:loss i≤a:=(hs j hj).1.le.trans
      ((show loss j≤rank j from j.property.2).trans (ha j hj).le)
    let U:=(labels i).powersetCard (loss i+1)
    let F:=fun T:Support => ((univ:Support).powersetCard (a+1)).filter (T ⊆ ·)
    have hmap:Set.MapsTo labels ↑S ↑(U.biUnion F):=by
      intro k hk
      obtain ⟨T,hT,hc⟩:=exists_subset_card_eq (Nat.succ_le_of_lt (hs k hk).2)
      rw [mem_coe,mem_biUnion]
      refine ⟨T,mem_powersetCard.mpr ⟨hT.trans inter_subset_left,hc⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,hT.trans inter_subset_right⟩⟩
      have he:=ha k hk
      rw [size_of_pos (show 0 < rank k by omega),he]
    have hc:=card_le_card_of_injOn labels hmap
      (fun k hk l hL e => state_eq e ((hs k hk).1.symm.trans (hs l hL).1))
    have hU:U.card=(rank i+1).choose (loss i+1):=by
      have hr:loss i≤rank i:=i.property.2
      unfold U
      rw [card_powersetCard,size_of_pos (show 0 < rank i by omega)]
    rw [← hU]
    refine hc.trans (card_biUnion_le_card_mul U F _ ?_)
    intro T hT
    have hsize:=(mem_powersetCard.mp hT).2
    unfold F
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ T) (by omega),card_univ,
      Fintype.card_fin,hsize,show 25 - (loss i+1)=24 - loss i by omega,
      show a+1 - (loss i+1)=a - loss i by omega]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _
theorem by_rank (S:Finset State) (w:Nat→ℝ≥0) (c:Nat→Nat)
    (h : ∀ a,(S.filter fun j => rank j=a).card≤c a) :
    (∑ j∈S,w (rank j)) ≤ ∑ a∈range 25,c a * w a:=by
  rw [← sum_fiberwise_of_maps_to (g:=rank) (t:=range 25)
    (fun j _ => mem_range.mpr (rank_lt j))]
  apply sum_le_sum
  intro a _
  refine (sum_le_card_nsmul _ _ (w a) ?_).trans ?_
  · intro j hj
    rw [(mem_filter.mp hj).2]
  · rw [nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr (h a)) _
theorem zero_supports (S:Finset State) (h : ∀ j∈S,loss j=0) :
    (∑ j∈S,bonus (rank j))≤1580692 / 1000000:=by
  refine (by_rank S bonus countN ?_).trans zero_mass
  intro a
  exact support_count _ a 0 (fun j hj => h j (mem_filter.mp hj).1)
    (fun _ hj => (mem_filter.mp hj).2)
theorem positive_supports (S:Finset State) (h : ∀ j∈S,loss j≠0) :
    (∑ j∈S,mass (rank j) (loss j))≤8:=by
  rw [← sum_fiberwise_of_maps_to (g:=loss) (t:=range 25)
    (fun j _ => mem_range.mpr (loss_lt j))]
  refine LE.le.trans ?_ total_mass
  apply sum_le_sum
  intro t _
  by_cases ht:t=0
  · rw [ite_eq_left ht]
    exact le_of_eq (sum_eq_zero fun j hj =>
      False.elim (h j (mem_filter.mp hj).1 ((mem_filter.mp hj).2.trans ht)))
  rw [ite_eq_right ht]
  let U:=S.filter fun j => loss j=t
  have hu : ∀ j∈U,loss j=t:=fun _ hj => (mem_filter.mp hj).2
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (by_rank U (fun a => mass a t) countN ?_)
  · intro j hj
    rw [hu j hj]
  intro a
  exact support_count _ a t (fun j hj => hu j (mem_filter.mp hj).1)
    (fun _ hj => (mem_filter.mp hj).2)
theorem shared_supports (i:State) (S:Finset State) (hi:0 < loss i)
    (hs : ∀ j∈S,shares i j) :
    (∑ j∈S,mass (rank j) (loss j))≤common (rank i) (loss i) * (3/5):=by
  have hl:=loss_lt i
  refine le_trans ?_ (mul_le_mul_right (shared_mass (loss i) hi (by omega)) _)
  let c:=fun a => (rank i+1).choose (loss i+1) * (24-loss i).choose (a-loss i)
  have hc : ∀ a,(S.filter fun j => rank j=a).card≤c a:=fun a =>
    shared_count i _ a hi (fun j hj => hs j (mem_filter.mp hj).1)
      (fun _ hj => (mem_filter.mp hj).2)
  rw [mul_sum]
  refine le_trans ?_ (le_trans (by_rank S (fun a => mass a (loss i)) c hc) ?_)
  · exact le_of_eq (sum_congr rfl fun j hj => by rw [(hs j hj).1])
  · exact le_of_eq (sum_congr rfl fun a _ => by unfold c; rw [Nat.cast_mul,mul_assoc,common])
end
end Lvm6.ProjectedCode.Width25.High
end SourceQuadTaskHighSupports
section SourceQuadTaskHighRows
namespace Lvm6.ProjectedCode.Width25.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
theorem r_one:r≤1:=by
  rw [r,div_le_iff₀ (by positivity)]
  norm_num
theorem damping_one (i j:State):damping i j≤1:=by
  unfold damping
  refine (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le r_one)).trans ?_
  split
  · exact pow_le_one₀ zero_le r_one
  exact le_rfl
theorem damping_diff (i j:State) (h:loss i≠loss j):damping i j≤r:=by
  have hn : ¬extra i j:=fun he => h he.1
  rw [damping,ite_eq_right hn,mul_one]
  refine (pow_le_pow_of_le_one zero_le r_one (m:=1) ?_).trans_eq (pow_one _)
  omega
theorem damping_other (i j:State) (hj:loss j≠0) (h : ¬shares i j) :
    damping i j≤r:=by
  by_cases he:loss i=loss j
  · have hl:extra i j:=⟨he,by omega,le_of_not_gt fun hh => h ⟨he,hh⟩⟩
    rw [damping,ite_eq_left hl,he,Nat.sub_self,zero_add,pow_zero,one_mul]
    exact (pow_le_pow_of_le_one zero_le r_one (show 1≤2 by decide)).trans_eq (pow_one _)
  exact damping_diff i j he
theorem from_zero (i:State) (S:Finset State) (h : ∀ j∈S,loss j=0)
    (b:ℝ≥0) (hb : ∀ j∈S,damping i j≤b) :
    (∑ j∈S,kernel i j * vector j)≤b * (1580692/1000000):=by
  refine le_trans ?_ (mul_le_mul_right (zero_supports S h) _)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [kernel,vector,h j hj,ite_eq_left rfl,degree,pow_zero,mul_one,mul_one,mul_comm]
  exact mul_le_mul_left (hb j hj) _
theorem from_positive (i:State) (S:Finset State) (h : ∀ j∈S,loss j≠0) :
    (∑ j∈S,kernel i j * vector j) ≤
      2*r*(r*8 + ∑ j∈S with shares i j,mass (rank j) (loss j)):=by
  refine le_trans ?_ (mul_le_mul_right
    (add_le_add_left (mul_le_mul_right (positive_supports S h) r) _) _)
  rw [sum_filter,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j hj
  have he:kernel i j * vector j=2*r*(damping i j * mass (rank j) (loss j)):=by
    rw [kernel,vector,ite_eq_right (h j hj),mass]
    ac_rfl
  rw [he]
  apply mul_le_mul_right
  by_cases hs:shares i j
  · rw [ite_eq_left hs]
    exact (mul_le_of_le_one_left zero_le (damping_one i j)).trans le_add_self
  · rw [ite_eq_right hs,add_zero]
    exact mul_le_mul_left (damping_other i j (h j hj) hs) _
theorem estimate (u:ℝ≥0) (hu:1≤u) :
    r * (1580692/1000000) + 2*r*(r*8 + u*(3/5))≤15807/10000 * (2*r*u):=by
  rw [← NNReal.coe_le_coe] at hu ⊢
  unfold r
  push_cast at hu ⊢
  linarith only [hu]
theorem row_parts (i:State) (Z T:Finset State) (hz : ∀ j∈Z,loss j=0)
    (ht : ∀ j∈T,loss j≠0) :
    (∑ j∈Z,kernel i j * vector j) + (∑ j∈T,kernel i j * vector j) ≤
      15807/10000 * vector i:=by
  have hp:=from_positive i T ht
  by_cases hi:loss i=0
  · have hs:(T.filter (shares i)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      exact ht j (mem_filter.mp hj).1 ((mem_filter.mp hj).2.1.symm.trans hi)
    rw [hs,sum_empty,add_zero] at hp
    refine (add_le_add (from_zero i Z hz 1 (fun j _ => damping_one i j)) hp).trans ?_
    rw [vector,ite_eq_left hi,← NNReal.coe_le_coe]
    norm_num [r]
  · have hi':0 < loss i:=Nat.pos_of_ne_zero hi
    have hs:=shared_supports i (T.filter (shares i)) hi' (fun _ h => (mem_filter.mp h).2)
    have hz':=from_zero i Z hz r (fun j hj => damping_diff i j (by rw [hz j hj]; exact hi))
    refine (add_le_add hz' hp).trans ?_
    rw [vector,ite_eq_right hi]
    refine le_trans ?_ (estimate _ (common_one i.property.2))
    exact add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl hs) _)
theorem rows (i:State) : ∑ j,kernel i j * vector j≤15807/10000 * vector i:=by
  rw [← sum_filter_add_sum_filter_not univ (fun j => loss j=0)]
  apply row_parts
  · intro j
    rw [mem_filter_univ]
    exact id
  · intro j
    rw [mem_filter_univ]
    exact id
variable {H:Type} [Field H] [Fintype H] [DecidableEq H]
/-- All numerical, stochastic and support-counting steps are uniform in
    the parent. The remaining premise is the translated-tuple estimate
    for its specific ordered evaluation points. -/
theorem highScore_of_incidence (P:Domain H) (hi:Incidence P) :
    (highScore P).card * 2^197≤Fintype.card (Table H) :=
  highScore_bound P hi rows
end
end Lvm6.ProjectedCode.Width25.High
end SourceQuadTaskHighRows
end

-- ProjectedGeometry.lean
section
/- Adapted from QuadECExpansion. The geometric condition controls the
   independent-label count, the low-dimensional count and the seven
   common-zero test simultaneously. -/
section SourceQuadIncidenceCheck
namespace Lvm6.ProjectedCode.Width25.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] (P:Domain H)
/-- With zero loss at every site the full space of translated tuples
    gives the incidence bound for arbitrary prescribed supports. -/
theorem incidence_zero (hq:Fintype.card H=2^32) (f:Row→State)
    (h : ∀ j,loss (f j)=0) :
    ((stratum P f).card:ℝ≥0)≤2^(32*24*65536) * cycle incidenceEdge f:=by
  have hc:cycle incidenceEdge f=1:=by
    simp [cycle,incidenceEdge,degree,damping,extra,h]
  rw [hc,mul_one]
  apply (Nat.cast_le.mpr (card_le_univ _)).trans
  simp only [Differences,Scalar,Fintype.card_fun,Fintype.card_fin,hq,Nat.cast_pow,
    Nat.cast_ofNat,← pow_mul]
  exact le_rfl
def orderAt (i j:State):Nat :=
  max (loss i) (loss j) + if extra i j then 1 else 0
def overlap (f:Row→State):Nat :=
  ∑ i,(orderAt (f i) (f (i+1)) - loss (f (i+1)))
theorem total_orders (f:Row→State) :
    (∑ i,orderAt (f i) (f (i+1)))=overlap f + ∑ i,loss (f i):=by
  have hs:=Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => loss (f j))
  rw [overlap,← hs,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (Nat.sub_add_cancel (show loss (f (i+1))≤orderAt (f i) (f (i+1)) from
    (le_max_right _ _).trans (Nat.le_add_right _ _))).symm
theorem damping_order (i j:State) :
    damping i j * r^(loss i + loss j)=(r^2)^(orderAt i j):=by
  unfold damping orderAt
  split
  · simp only [← pow_add,← pow_mul]
    congr 1
    omega
  · simp only [mul_one,← pow_add,← pow_mul]
    congr 1
    omega
theorem cycle_damping (f:Row→State) :
    cycle damping f=(r^2)^(overlap f):=by
  have hs:(∑ i,(loss (f i) + loss (f (i+1))))=2 * ∑ i,loss (f i):=by
    rw [sum_add_distrib,two_mul]
    exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => loss (f j)))
  apply mul_right_cancel₀ (show (r^2)^(∑ i,loss (f i))≠0 by unfold r; positivity)
  rw [← pow_add,← total_orders,← pow_mul,← hs,← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum,cycle,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => damping_order _ _
theorem incidence_factor (f:Row→State) :
    cycle incidenceEdge f =
      (∏ j,degree (rank (f j)) (loss (f j))) * (r^2)^(overlap f) /
        ((2:ℝ≥0)^32)^(∑ j,loss (f j)):=by
  have hd:=Equiv.prod_comp (Equiv.addRight (1:Row))
    (fun j => degree (rank (f j)) (loss (f j)))
  have hs:=Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => loss (f j))
  rw [← hd,← hs,← cycle_damping,← prod_pow_eq_pow_sum]
  simp only [cycle,incidenceEdge,prod_div_distrib,prod_mul_distrib,Equiv.coe_addRight]
section Rank
variable {V:Type} [AddCommGroup V] [Module H V]
omit [DecidableEq H] in
theorem fiber_bound (L:Taps H →ₗ[H] V) (b:V) (S:Finset (Taps H))
    (hne:S.Nonempty) (eq : ∀ x∈S,L x = -b) {k:Nat} (a:Fin k→H)
    (v:Fin k→Taps H) (hi:LinearIndependent H (fun i => a i • b + L (v i))) :
    Fintype.card H ^ k * S.card≤Fintype.card (Taps H):=by
  obtain ⟨w,hw⟩:=hne
  let u:=fun i => v i - a i • w
  have hu (i):L (u i)=a i • b + L (v i):=by
    rw [show u i=v i - a i • w by rfl,map_sub,map_smul,eq w hw,smul_neg,
      sub_neg_eq_add,add_comm]
  let e:=fun x:(Fin k→H) × ↥S => (∑ i,x.1 i • u i) + x.2.val
  have hinj:Function.Injective e:=by
    rintro ⟨x,s⟩ ⟨y,t⟩ h
    change (∑ i,x i • u i) + s.val=(∑ i,y i • u i) + t.val at h
    have he:=congrArg L h
    simp only [map_add,map_sum,map_smul,hu,eq s.val s.property,eq t.val t.property,
      add_left_inj] at he
    have hxy:=funext (Fintype.linearIndependent_iffₛ.mp hi x y he)
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective e hinj
end Rank
abbrev Pairs (I:Support) := ↥I × ↥I
def difference (d:Differences H) {I:Support} (p:Pairs I) :=
  translate d p.1.val - translate d p.2.val
def anchor (d:Differences H) (j:Row) (I:Support) (p:Pairs I):H :=
  P j (difference d p)
def randomColumns (d:Differences H) (j:Row) (I:Support) :
    Taps H →ₗ[H] (Pairs I→H) :=
  LinearMap.pi fun p => Outer.tail P (difference d p) j
theorem solution_eq (d:Differences H) (j:Row) (I:Support)
    (x:Taps H) (hx:x∈solutions P d j I) :
    randomColumns P d j I x = -anchor P d j I:=by
  funext p
  have he:P j (difference d p) + Outer.tail P (difference d p) j x=0:=by
    rw [← Outer.eval P (fun _ => x),difference,map_sub,sub_eq_zero]
    exact (mem_filter.mp hx).2 p.1.val p.1.property p.2.val p.2.property
  exact eq_neg_of_add_eq_zero_right he
def rankCondition (d:Differences H) (j:Row) (s:State):Prop :=
  0 < loss s → ∀ (k:Nat) (a:Fin k→H) (v:Fin k→Taps H),
    LinearIndependent H (fun i => a i • anchor P d j (labels s) +
      randomColumns P d j (labels s) (v i))→k + loss s≤rank s
theorem rank_of_loss (hq:Fintype.card H=2^32)
    (d:Differences H) (j:Row) (s:State) (hs:exactLoss P d j s) :
    rankCondition P d j s:=by
  intro h k a v hi
  have hb:=fiber_bound _ _ _ hs.1 (solution_eq P d j (labels s)) a v hi
  rw [hq,mul_comm] at hb
  by_contra! hk
  apply hs.2.2 (loss s - 1) (by omega)
  have hb':((solutions P d j (labels s)).card:ℝ≥0) * ((2:ℝ≥0)^32)^k ≤
      Fintype.card (Taps H):=by exact_mod_cast hb
  rw [covers,rate,one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_left hb' (((2:ℝ≥0)^32)^(loss s-1)))
  rw [mul_assoc,← pow_add]
  apply mul_le_mul_right
  exact pow_le_pow_right₀ (by norm_num) (show rank s≤k + (loss s - 1) by omega)
/-- The rank conditions ignore consistency and allow larger losses.
    The injective locus still excludes dependent translated tuples. -/
def rankLocus (f:Row→State):Finset (Differences H) :=
  univ.filter fun d => LinearIndependent H d ∧ ∀ j,rankCondition P d j (f j)
theorem stratum_subset (hq:Fintype.card H=2^32) (f:Row→State) :
    stratum P f ⊆ rankLocus P f:=by
  unfold stratum rankLocus
  exact monotone_filter_right _ (fun d _ hd =>
    ⟨hd.1,fun j => rank_of_loss P hq d j _ (hd.2 j)⟩)
theorem incidence_of_positive (hq:Fintype.card H=2^32)
    (bound : ∀ f:Row→State,(∃ i,0 < loss (f i)) →
      ((rankLocus P f).card:ℝ≥0)≤2^(32*24*65536) *
        ((∏ j,degree (rank (f j)) (loss (f j))) * (24 / 2^32)^(overlap f) /
          (2^32)^(∑ j,loss (f j)))):Incidence P:=by
  intro f
  by_cases h : ∃ i,0 < loss (f i)
  · rw [incidence_factor]
    have hr:(24:ℝ≥0) / 2^32≤r^2:=by
      rw [r,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
    apply (Nat.cast_le.mpr (card_le_card (stratum_subset P hq f))).trans
    apply (bound f h).trans
    have hm (a b c:ℝ≥0) (k:Nat) :
        a * (b * (24 / 2^32)^k / c)≤a * (b * (r^2)^k / c):=by
      simp only [div_eq_mul_inv] at hr ⊢
      exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hr k) b) c⁻¹) a
    exact hm _ _ _ _
  · exact incidence_zero P hq f fun i => Nat.eq_zero_of_not_pos fun hi => h ⟨i,hi⟩
end
end Lvm6.ProjectedCode.Width25.High
end SourceQuadIncidenceCheck
section SourceQuadCommonGeometry
namespace Lvm6.ProjectedCode.Width25.Geometry
open Finset High
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] (P:Domain H)
variable {k:Nat}
abbrev BasisRows (H:Type) (k:Nat):=Row→Fin k→Fin k→H
def changeBasis (b:Fin k→Fin k→H) (d:Fin k→Scalar H):Differences H :=
  fun i => if h:i.val < k then ∑ t,b ⟨i.val,h⟩ t • d t else 0
def valid (B:BasisRows H k) (f:Row→State) :=
  (∀ j,LinearIndependent H (B j)) ∧ ∀ j,∀ i∈labels (f j),i.val≤k
def locus (B:BasisRows H k) (f:Row→State):Finset (Fin k→Scalar H) :=
  univ.filter fun d => LinearIndependent H d ∧
    ∀ j,rankCondition P (changeBasis (B j) d) j (f j)
def gain (B:BasisRows H k) (f:Row→State) :=
  ∑ j,if B j=B (j+1) then orderAt (f j) (f (j+1)) - loss (f (j+1))
       else loss (f j) - loss (f (j+1))
def variation (f:Row→State) := ∑ j,(loss (f j) - loss (f (j+1)))
omit [Field H] [Fintype H] in
theorem variation_le (B:BasisRows H k) (f:Row→State):variation f≤gain B f:=by
  apply sum_le_sum
  intro j _
  split
  · unfold orderAt
    omega
  · exact le_rfl
def estimate:Prop :=
  ∀ {k:Nat},2≤k→k≤24 → ∀ (B:BasisRows H k) (f:Row→State),valid B f →
    (∃ j,0 < loss (f j)) →
    ((locus P B f).card:ℝ≥0)≤2^(32*(k*65536)) *
      ((∏ j,degree (rank (f j)) (loss (f j))) * (k / 2^32:ℝ≥0)^(gain B f) /
        (2^32)^(∑ j,loss (f j)))
def standard (H:Type) [Field H] (k:Nat):BasisRows H k :=
  fun _ i t => if i=t then 1 else 0
omit [DecidableEq H] [Fintype H] in
theorem standard_independent (j:Row):LinearIndependent H (standard H k j):=by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  simpa [standard,sum_apply] using congrFun h i
omit [DecidableEq H] [Fintype H] in
theorem standard_apply (j:Row) (d:Differences H) :
    changeBasis (standard H 24 j) d=d:=by
  funext i
  simp [changeBasis,i.isLt,standard,ite_smul]
theorem high (hq:Fintype.card H=2^32) (h:estimate P):Incidence P:=by
  apply incidence_of_positive P hq
  intro f hf
  have hv:valid (standard H 24) f :=
    ⟨standard_independent,fun _ i _ => Nat.le_of_lt_succ i.isLt⟩
  have ht:=h (by decide:2≤24) le_rfl _ f hv hf
  have he:locus P (standard H 24) f=rankLocus P f:=by
    simp only [locus,standard_apply,rankLocus]
  have hg:gain (standard H 24) f=overlap f:=by
    apply sum_congr rfl
    exact fun i _ => ite_eq_left (show standard H 24 i=standard H 24 (i+1) from rfl)
  rw [he,hg,Nat.cast_ofNat] at ht
  exact ht
def exactTuples (B:BasisRows H k) (f:Row→State):Finset (Fin k→Scalar H) :=
  univ.filter fun d => LinearIndependent H d ∧
    ∀ j,exactLoss P (changeBasis (B j) d) j (f j)
def choices (B:BasisRows H k) (f:Row→State) (d:Fin k→Scalar H) :
    Finset (Table H) :=
  Fintype.piFinset fun j => solutions P (changeBasis (B j) d) j (labels (f j))
def pattern (B:BasisRows H k) (f:Row→State) :=
  (exactTuples P B f).biUnion (choices P B f)
theorem tuples_bound (hq:Fintype.card H=2^32) (h:estimate P) (hk:2≤k)
    (ht:k≤24) (B:BasisRows H k) (f:Row→State) (hv:valid B f) :
    ((exactTuples P B f).card:ℝ≥0)≤2^(32*(k*65536)) *
      ((∏ j,degree (rank (f j)) (loss (f j))) * (k / 2^32:ℝ≥0)^(variation f) /
        (2^32)^(∑ j,loss (f j))):=by
  by_cases he : ∃ j,0 < loss (f j)
  · have hs:exactTuples P B f ⊆ locus P B f:=by
      unfold exactTuples locus
      exact monotone_filter_right _ (fun d _ hd =>
        ⟨hd.1,fun j => rank_of_loss P hq _ j _ (hd.2 j)⟩)
    refine ((Nat.cast_le.mpr (card_le_card hs)).trans (h hk ht B f hv he)).trans ?_
    have hu:(k / 2^32:ℝ≥0)≤1:=by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast ht.trans (show 24≤2^32 by decide)
    have hp:=pow_le_pow_of_le_one (show (0:ℝ≥0)≤k / 2^32 from zero_le) hu
      (variation_le B f)
    simp only [div_eq_mul_inv] at hp ⊢
    exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hp _) _) _
  · have hz : ∀ j,loss (f j)=0 :=
      fun j => Nat.eq_zero_of_not_pos fun hj => he ⟨j,hj⟩
    apply (Nat.cast_le.mpr (card_le_univ _)).trans
    simp only [variation,degree,hz,Nat.sub_zero,sum_const_zero,pow_zero,prod_const_one,
      mul_one,div_one,Scalar,Fintype.card_fun,Fintype.card_fin,hq,Nat.cast_pow,Nat.cast_ofNat,
      ← pow_mul]
    rw [mul_assoc,mul_comm 65536]
theorem choices_bound (B:BasisRows H k) (f:Row→State) (d:Fin k→Scalar H)
    (hd:d∈exactTuples P B f) :
    ((choices P B f d).card:ℝ≥0)≤Fintype.card (Table H) *
      ∏ j,rate (rank (f j)) (loss (f j)):=by
  rw [choices,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  exact prod_le_prod fun j _ => ((mem_filter.mp hd).2.2 j).2.1
theorem charges (f:Row→State) :
    (∏ j,rate (rank (f j)) (loss (f j))) =
      ((2:ℝ≥0)^32)^(∑ j,loss (f j)) * ∏ j,(1/2^32:ℝ≥0)^(rank (f j)):=by
  rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
  rfl
theorem pattern_bound (hq:Fintype.card H=2^32) (h:estimate P) (hk:2≤k)
    (ht:k≤24) (B:BasisRows H k) (f:Row→State) (hv:valid B f) :
    ((pattern P B f).card:ℝ≥0)≤Fintype.card (Table H) * 2^(32*(k*65536)) *
      ((∏ j,((1/2^32:ℝ≥0)^(rank (f j)) * degree (rank (f j)) (loss (f j)))) *
        (k / 2^32:ℝ≥0)^(variation f)):=by
  apply (union_card (exactTuples P B f) (choices P B f)).trans
  apply (sum_le_card_nsmul _ _ _ (choices_bound P B f)).trans
  rw [nsmul_eq_mul,charges,prod_mul_distrib]
  apply (mul_le_mul_left (tuples_bound P hq h hk ht B f hv) _).trans
  have aux (a b c d u v:ℝ≥0) (hu:u≠0) :
      a * (b * c / u) * (d * (u * v))≤d * a * (v * b * c):=by
    rw [mul_left_comm d,← mul_assoc,
      mul_assoc a _ u,div_mul_cancel₀ _ hu]
    exact le_of_eq (by ac_rfl)
  exact aux _ _ _ _ _ _ (by positivity)
def jump (i j:State):=loss i - loss j + (loss j - loss i)
theorem jumps (f:Row→State):(∑ j,jump (f j) (f (j+1)))=2 * variation f:=by
  let a:=fun j => loss (f j)
  have hs:(∑ j,a (j+1)) = ∑ j,a j:=Equiv.sum_comp (Equiv.addRight (1:Row)) a
  have he:(∑ j,(a (j+1) - a j)) + ∑ j,a j =
      (∑ j,(a j - a (j+1))) + ∑ j,a (j+1):=by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    omega
  rw [hs] at he
  rw [two_mul]
  unfold jump variation
  rw [sum_add_distrib]
  exact congrArg (_ + ·) (Nat.add_right_cancel he)
def weight (x ρ:ℝ≥0) (i j:State) :=
  x^(rank i) * degree (rank i) (loss i) * ρ^(jump i j)
theorem tilt (x ρ:ℝ≥0) (f:Row→State) :
    ((∏ j,((1/2^32:ℝ≥0)^(rank (f j)) * degree (rank (f j)) (loss (f j)))) *
      (ρ^2)^(variation f)) * (2^32 * x)^(∑ j,rank (f j))=cycle (weight x ρ) f:=by
  have hh (a b:Nat) :
      (1/2^32:ℝ≥0)^a * degree a b * (2^32 * x)^a=x^a * degree a b:=by
    rw [mul_right_comm,← mul_pow,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  rw [mul_right_comm,← prod_pow_eq_pow_sum,← prod_mul_distrib,← pow_mul,
    ← jumps,← prod_pow_eq_pow_sum,← prod_mul_distrib,cycle]
  exact prod_congr rfl fun i _ => congrArg (· * _) (hh _ _)
theorem weighted_pattern (hq:Fintype.card H=2^32) (h:estimate P) (hk:2≤k)
    (ht:k≤24) (B:BasisRows H k) (f:Row→State) (hv:valid B f)
    (x ρ:ℝ≥0) (hr:(k / 2^32:ℝ≥0)≤ρ^2) {t:Nat}
    (hx:1≤2^32 * x) (hf:t ≤ ∑ j,rank (f j)) :
    ((pattern P B f).card:ℝ≥0) * (2^32*x)^t ≤
      Fintype.card (Table H) * 2^(32*(k*65536)) * cycle (weight x ρ) f:=by
  apply (mul_le_mul' (pattern_bound P hq h hk ht B f hv) (pow_le_pow_right₀ hx hf)).trans
  rw [← tilt,mul_assoc]
  exact mul_le_mul_right (mul_le_mul_left
    (mul_le_mul_right (pow_le_pow_left' hr _) _) _) _
theorem cover_pattern (B:BasisRows H k) (d:Fin k→Scalar H) (u:Table H)
    (I:Row→Support) (hd:LinearIndependent H d) (hI : ∀ j,(I j).card≠1)
    (hit : ∀ j,∀ i∈I j,∀ l∈I j,
      Outer.rows P u j (translate (changeBasis (B j) d) i) =
        Outer.rows P u j (translate (changeBasis (B j) d) l)) :
    ∃ f:Row→State,(∀ j,labels (f j)=I j)∧u∈pattern P B f:=by
  have hs (j:Row):u j∈solutions P (changeBasis (B j) d) j (I j):=by
    rw [solutions,mem_filter_univ]
    exact hit j
  choose f hf he using fun j => choose_loss P _ j (I j) (hI j) ⟨_,hs j⟩
  refine ⟨f,hf,?_⟩
  rw [pattern,mem_biUnion]
  refine ⟨d,?_,?_⟩
  · rw [exactTuples,mem_filter_univ]
    exact ⟨hd,he⟩
  · rw [choices,Fintype.mem_piFinset]
    intro j
    rw [hf]
    exact hs j
end
end Lvm6.ProjectedCode.Width25.Geometry
end SourceQuadCommonGeometry
end
