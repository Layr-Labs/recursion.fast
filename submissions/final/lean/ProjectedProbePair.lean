import ProjectedProbeBound
import ProjectedScalarPair
import LvmFieldE2
namespace Lvm6.ProjectedScheduleProof
open Finset ProjectedScalar ProjectedLedger
open ProjectedScalar.SoundFold ProjectedRun.PairData
open LeanVM.Parameters LeanVM.Protocol.Verifier
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
attribute [local irreducible] Fintype.card Finset.univ

variable {F:Type} {m:ℕ}
theorem tails_coords : Function.Injective
    (fun r:Fin (5*m+4) → F => (oddPoint r,coord r)):=by
  intro r t h
  have ho : oddPoint r=oddPoint t:=congrArg Prod.fst h
  have hc : coord r=coord t:=congrArg Prod.snd h
  funext k
  let a:=k.val/(m+1)
  let j:=k.val%(m+1)
  have hj:j < m+1:=Nat.mod_lt _ (by omega)
  have ha:a < 5:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hpos:a*(m+1)+j=k.val:=by
    unfold a j
    rw [Nat.mul_comm _ (m+1),Nat.div_add_mod]
  by_cases hj':j < m
  · have hi:tailIndex ⟨a,ha⟩ (⟨j,hj'⟩:Fin m)=k:=Fin.ext hpos
    rw [← hi]
    exact congrFun (congrFun ho ⟨a,ha⟩) ⟨j,hj'⟩
  have ha':a < 4:=by
    by_contra! hn
    have : a=4:=by omega
    rw [this] at hpos
    omega
  have hi:coordIndex m ⟨a,ha'⟩=k:=Fin.ext (by change a*(m+1)+m=k.val; omega)
  rw [← hi]
  exact congrFun hc ⟨a,ha'⟩

theorem points_extra : Function.Injective
    (fun r:Fin (5*m+4) → F => (evenPoint r,oddPoint r 4)):=by
  intro r t h
  have he:evenPoint r=evenPoint t:=congrArg Prod.fst h
  apply tails_coords
  apply Prod.ext
  · change oddPoint r=oddPoint t
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Prod.snd h
    funext k
    simpa only [evenPoint,Fin.cons_succ] using congrFun (congrFun he j) k.succ
  change coord r=coord t
  funext i
  simpa only [evenPoint,Fin.cons_zero] using congrFun (congrFun he i) 0

theorem even_price [Field F] [Fintype F] [DecidableEq F]
    (A:Finset (Draws F (m+1) 4)):
    fraction (univ.filter fun r => evenPoint r ∈ A) ≤ fraction A:=by
  apply projection_price _ _ points_extra
  simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]
  congr 1
  omega

theorem odd_price [Field F] [Fintype F] [DecidableEq F]
    (B:Finset (Draws F m 5)):
    fraction (univ.filter fun r => oddPoint r ∈ B) ≤ fraction B:=by
  apply projection_price _ _ tails_coords
  simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]
  congr 1
  omega

theorem pair_bound (s:Stage) (i m:ℕ) (hi:i=0 ∨ i=2) (hm:m + i=s.m + 2)
    (A:Finset (Draws E2 (m+1) 4)) (B:E2 → Finset (Draws E2 m 5))
    (ha:A.card * (s.bound i).choose 2 * q^4 ≤
      q.choose 3 * (s.size^3 * ((m+1)^4 * Fintype.card (Draws E2 (m+1) 4))))
    (hb:∀ x,(B x).card * (s.bound (i+1)).choose 2 * q^5 ≤
      q.choose 3 * (s.size^3 * (m^5 * Fintype.card (Draws E2 m 5)))) :
    ∃ C:Finset (Fin (5*m+4) → E2),fraction C ≤ pairPrice s i ∧
      ∀ r ∉ C,evenPoint r ∉ A ∧ ∀ x,oddPoint r ∉ B x:=by
  have hh:0 < (s.bound i).choose 2 ∧ 0 < (s.bound (i+1)).choose 2:=by
    constructor <;> apply Nat.choose_pos <;> rcases hi with rfl|rfl <;> cases s <;> decide +kernel
  have hv:m+1 ≤ s.vars i ∧ m ≤ s.vars (i+1):=by
    have hs:4 ≤ s.rounds:=by cases s <;> decide
    unfold Stage.vars
    omega
  let X:=(univ.filter fun r => evenPoint r ∈ A)
  let Y:=(univ.filter fun r => oddPoint r ∈ univ.biUnion B)
  refine ⟨X∪Y,(union_price X Y).trans (add_le_add ?_ ?_),?_⟩
  · refine (even_price A).trans ((folded_fraction _ _ _ _ _ hh.1 ha).trans ?_)
    unfold probePrice
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hv.1) (by positivity)) _
  · refine (odd_price (univ.biUnion B)).trans ((many_price B _
      (fun x => folded_fraction _ _ _ _ _ hh.2 (hb x))).trans ?_)
    have hq:(Fintype.card E2:ℚ)=q:=by exact_mod_cast (show Fintype.card E2=q from card_E2)
    have hpos:0 < (q:ℚ):=by unfold q; positivity
    rw [hq]
    let a:ℚ:=((q+1)*bin s.size 2:ℕ) +
      ((bin q 3*s.size^3:ℕ):ℚ)/bin (s.bound (i+1)) 2
    change (q:ℚ)*(a*((m:ℚ)/q)^5) ≤ (s.vars (i+1):ℚ) * (a*((s.vars (i+1):ℚ)/q)^4)
    calc
      _ ≤ (q:ℚ)*(a*((s.vars (i+1):ℚ)/q)^5) := by
        apply mul_le_mul_of_nonneg_left _ hpos.le
        apply mul_le_mul_of_nonneg_left _ (by unfold a; positivity)
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast hv.2) hpos.le) _
      _ = _ := by
        rw [pow_succ,← mul_assoc a,mul_left_comm (q:ℚ),← mul_div_assoc,
          mul_div_cancel_left₀ _ hpos.ne',mul_comm]
  intro r hr
  have h:=not_or.mp (mt mem_union.mpr hr)
  refine ⟨fun he => h.1 (mem_filter.mpr ⟨mem_univ _,he⟩),?_⟩
  exact fun x hx => h.2 (mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨x,mem_univ _,hx⟩⟩)

theorem reserve_price {p m:ℕ} (A:Finset (Fin m→E2)) (B:Finset (Fin p→E2)) :
    ∃ U:Finset (Fin (p+m)→E2),fraction U ≤ fraction A + fraction B ∧
      ∀ u ∉ U,(fun i:Fin m => u (Fin.natAdd p i)) ∉ A ∧
        (fun i:Fin p => u (Fin.castAdd m i)) ∉ B:=by
  let f:=(fun u:Fin (p+m)→E2 => fun i:Fin m => u (Fin.natAdd p i))
  let g:=(fun u:Fin (p+m)→E2 => fun i:Fin p => u (Fin.castAdd m i))
  have hf:Function.Injective (fun u => (f u,g u)):=by
    intro u v h
    have h₁:f u=f v:=congrArg Prod.fst h
    have h₂:g u=g v:=congrArg Prod.snd h
    funext i
    exact Fin.addCases (motive:=fun j => u j=v j) (congrFun h₂) (congrFun h₁) i
  have hg:Function.Injective (fun u => (g u,f u)):=by
    intro u v h
    exact hf (congrArg Prod.swap h)
  let X:=univ.filter (fun u => f u ∈ A)
  let Y:=univ.filter (fun u => g u ∈ B)
  refine ⟨X∪Y,(union_price X Y).trans (add_le_add
    (projection_price f g hf ?_ A) (projection_price g f hg ?_ B)),?_⟩
  · simp only [Fintype.card_fun,Fintype.card_fin,pow_add,mul_comm]
  · simp only [Fintype.card_fun,Fintype.card_fin,pow_add]
  intro u hu
  have h:=not_or.mp (mt mem_union.mpr hu)
  exact ⟨fun he => h.1 (mem_filter.mpr ⟨mem_univ _,he⟩),
    fun he => h.2 (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
end
end Lvm6.ProjectedScheduleProof
