import Lvm6MbProg
import Lvm6KPack
import PackedBundle0156Part1
import LvmKeccakCallerTape
import PackedBundle0041
section ScopeLvm6TySpecP
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Verifier
open Finset
open scoped ENNReal
theorem instEntsX_mem (Q : Program) (lay : Lay) (i : Inst) {e : Ent} (he : e ∈ instEntsX Q lay i) :
    e.o < 8 ∧ e.x = lay.slot i.blk i.t i.jf ∧ (e.y = lay.one ∨ ∃ τ n w, (e.y, e.c) ∈ lay.cellEnts τ n w) := by
  unfold instEntsX at he
  split at he
  · simp only [List.mem_append] at he
    rcases he with ((((((he | he) | he) | he) | he) | he) | he) | he <;> obtain ⟨h1, h2, h3⟩ := lh_mem_tagE he <;>
      exact ⟨by omega, h2, Or.inr ⟨_, _, _, h3⟩⟩
  · simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he <;> obtain ⟨h1, h2, h3⟩ := lh_mem_tagE he
    · refine ⟨by omega, h2, ?_⟩
      simp only [List.mem_append, List.mem_singleton] at h3
      rcases h3 with (h3 | h3) | h3
      · exact Or.inr ⟨_, _, _, h3⟩
      · exact Or.inr ⟨_, _, _, h3⟩
      · exact Or.inl (Prod.mk.inj h3).1
    · refine ⟨by omega, h2, ?_⟩
      simp only [List.mem_append, List.mem_singleton] at h3
      rcases h3 with (h3 | h3) | h3
      · exact Or.inr ⟨_, _, _, h3⟩
      · exact Or.inr ⟨_, _, _, h3⟩
      · exact Or.inl (Prod.mk.inj h3).1
    · exact ⟨by omega, h2, Or.inr ⟨_, _, _, h3⟩⟩
    · exact ⟨by omega, h2, Or.inr ⟨_, _, _, h3⟩⟩
  · exact absurd he List.not_mem_nil
  · obtain ⟨h1, h2, h3⟩ := lh_instEnts_mem Q lay i he
    exact ⟨by omega, h2, h3⟩
theorem entsX_fit (Q : Program) (lay : Lay) (hlay : lay.Ok Q) :
    ∀ e ∈ entsX Q lay, e.o < 8 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars := by
  have hone := (lh_ok hlay).2.2.2.2.2.2.2.2.1
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, jf, hjf, t, -, rfl⟩ := lh_mem_insts hi
    obtain ⟨h1, h2, h3⟩ := instEntsX_mem Q lay _ he
    refine ⟨h1, h2 ▸ lh_slot_lt hlay hb hjf t, ?_⟩
    rcases h3 with h3 | ⟨τ, n, w, h3⟩
    · rw [h3]; exact hone
    · exact lh_cellEnts_lt hlay τ n w _ h3
  · have := ents_fit Q lay hlay e (List.mem_append_right _ he)
    exact ⟨by omega, this.2.1, this.2.2⟩
theorem entsT_o (Q : Program) (lay : Lay) : ∀ e ∈ entsT Q lay, e.o < 12 := by
  intro e he
  unfold entsT at he
  obtain ⟨e₀, -, he₀⟩ := List.mem_flatMap.mp he
  unfold splitEnt at he₀
  obtain ⟨j, hj, hje⟩ := List.mem_filterMap.mp he₀
  have hj3 : j < 3 := List.mem_range.mp hj
  split at hje
  · exact absurd hje (by simp)
  · rw [Option.some.injEq] at hje
    rw [← hje]
    dsimp only
    (clear * - e₀ j hj3; omega)
theorem entsT_fit (Q : Program) (lay : Lay) (hlay : lay.Ok Q) :
    ∀ e ∈ entsT Q lay, e.o < 12 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars := by
  intro e he
  refine ⟨entsT_o Q lay e he, ?_⟩
  obtain ⟨e₀, he₀, hs⟩ := List.mem_flatMap.mp he
  obtain ⟨j, -, hje⟩ := List.mem_filterMap.mp hs
  have hf := entsX_fit Q lay hlay e₀ he₀
  split at hje
  · exact absurd hje (by simp)
  · rw [Option.some.injEq] at hje
    rw [← hje]
    exact ⟨hf.2.1, hf.2.2⟩
theorem matZT_out (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (z : ℕ → FK) {x : ℕ} (hx : ¬ x < 2 ^ xVars)
    (o : ℕ) : matZT Q lay o z x = 0 := by
  unfold matZT
  rw [List.filter_eq_nil_iff.mpr fun e he ↦ by
    have := (entsT_fit Q lay hlay e he).2.1
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro _ hex; omega]
  rfl
def deltaZE (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : E2 := FE2.toE2 (relE Q lay z x)
theorem wiringRelE_of_zeroOn (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (z : ℕ → FK)
    (h : ZeroOnF (deltaZE Q lay z) [] xVars) : WiringRelE Q lay z := by
  rw [zeroOnF_nil] at h
  intro x
  by_cases hx : x < 2 ^ xVars
  · exact FE2.toE2_injective ((h x hx).trans FE2.toE2_zero.symm)
  · simp [relE, matZT_out Q lay hlay z hx]
theorem entsT_o_noE3 (Q : Program) (lay : Lay) (h : NoE3 Q lay) : ∀ e ∈ entsT Q lay, e.o < 4 := by
  intro e he
  obtain ⟨e₀, he₀, hs⟩ := List.mem_flatMap.mp he
  obtain ⟨j, hj, hje⟩ := List.mem_filterMap.mp hs
  have hj3 : j < 3 := List.mem_range.mp hj
  obtain ⟨h1, h2⟩ := h e₀ he₀
  split at hje
  · exact absurd hje (by simp)
  · rename_i hne
    rw [Option.some.injEq] at hje
    rw [← hje]
    dsimp only
    have hj0 : j = 0 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rfl
      · exact absurd (by simp [feCoord, h1]) hne
      · exact absurd (by simp [feCoord, h2]) hne
    subst hj0
    omega
theorem matZT_hi (Q : Program) (lay : Lay) (h : NoE3 Q lay) (z : ℕ → FK) (x : ℕ) {o : ℕ} (ho : 4 ≤ o) :
    matZT Q lay o z x = 0 := by
  unfold matZT
  rw [List.filter_eq_nil_iff.mpr fun e he ↦ by
    have := entsT_o_noE3 Q lay h e he
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro heo; omega]
  rfl
theorem wiringRelE_iff {Q : Program} {lay : Lay} {z : ℕ → FK} (_hlay : lay.Ok Q) (h : NoE3 Q lay) :
    WiringRelE Q lay z ↔ WiringRelT Q lay z := by
  have hz : ∀ x o, 4 ≤ o → matZT Q lay o z x = 0 := fun x o ho ↦ matZT_hi Q lay h z x ho
  have h0 : ∀ x, relT Q lay z x 0 = relE Q lay z x := fun x ↦ by
    simp [relT, mulY3, relE, hz]
  constructor
  · intro hE x k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [h0]; exact hE x
    · simp [relT, mulY3, hz]
    · simp [relT, mulY3, hz]
  · intro hT x
    rw [← h0]; exact hT x 0 (by norm_num)
def colE (Q : Program) (lay : Lay) (z : ℕ → FK) (j x : ℕ) : E2 :=
  if j = 0 then FE2.toE2 (matZT Q lay 0 z x)
  else if j = 1 then FE2.toE2 (matZT Q lay 1 z x)
  else FE2.toE2 (matZT Q lay 2 z x + matZT Q lay 3 z x)
def mleXE (pt : List E2) (f : ℕ → E2) : E2 := ∑ w ∈ range (2 ^ pt.length), eqAtF pt w * f w
def vals3 (Q : Program) (lay : Lay) (z : ℕ → FK) (pt : List E2) : List E2 :=
  [mleXE pt (colE Q lay z 0), mleXE pt (colE Q lay z 1), mleXE pt (colE Q lay z 2)]
def zfinE (v : List E2) : E2 := v.getD 0 0 * v.getD 1 0 + v.getD 2 0
def zeroGE (Q : Program) (lay : Lay) (z : ℕ → FK) (pt : List E2) : E2 := zfinE (vals3 Q lay z pt)
theorem polyLEF_mleXE (pre post : List E2) (f : ℕ → E2) : PolyLEF 1 fun x ↦ mleXE (pre ++ x :: post) f :=
  (polyLEF_mle pre post (2 ^ (pre.length + post.length + 1)) f).congr fun x ↦ by
    rw [mleXE, List.length_append, List.length_cons, Nat.add_assoc]
theorem polyLEF_zeroGE (Q : Program) (lay : Lay) (z : ℕ → FK) (pre post : List E2) :
    PolyLEF 2 fun x ↦ zeroGE Q lay z (pre ++ x :: post) :=
  PolyLEF.add (PolyLEF.mul (polyLEF_mleXE pre post _) (polyLEF_mleXE pre post _))
    ((polyLEF_mleXE pre post _).mono (by norm_num))
theorem mleXE_bits {u : ℕ} (hu : u < 2 ^ xVars) (f : ℕ → E2) : mleXE (bitsF u xVars) f = f u := by
  rw [mleXE, bitsF_length]
  exact sum_eqAtF_bitsF hu f
theorem zeroGE_bits (Q : Program) (lay : Lay) (z : ℕ → FK) {u : ℕ} (hu : u < 2 ^ xVars) :
    zeroGE Q lay z (bitsF u xVars) = deltaZE Q lay z u := by
  simp only [zeroGE, zfinE, vals3, List.getD_cons_zero, List.getD_cons_succ, mleXE_bits hu, colE, deltaZE,
    relE, FE2.toE2_add, FE2.fe2_mul_eq]
  simp
theorem zeroGE_cube (Q : Program) (lay : Lay) (z : ℕ → FK) {τ : List E2} (hτ : τ.length = xVars) :
    eqCubeSumF τ xVars (zeroGE Q lay z) [] = foldTF (deltaZE Q lay z) τ 0 := by
  rw [eqCubeSumF_nil, foldTF, hτ]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [zeroGE_bits Q lay z (Finset.mem_range.mp hu), mul_zero, add_zero]
section Phase
variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q : Program) (lay : Lay) (zq : β → ℕ → FK) (R : β → Prop)
noncomputable def zeroSpecE (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hτ : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax) (hz : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax) (hT : T ≤ εmax) :
    Spec zeroProgE (Doomed C (fun q ↦ ZeroOnF (deltaZE Q lay (zq q)) [] xVars ∧ R q))
      (fun r h ↦ r.1.length = xVars ∧ r.2.length = 3 ∧
        Doomed C (fun q ↦ r.2 = vals3 Q lay (zq q) r.1 ∧ R q) h) εmax 0 T := by
  unfold zeroProgE
  refine (zeroSpecE2 (T := 0) hst hcard (g := gTau) (by norm_num) (fun q ↦ deltaZE Q lay (zq q)) R
    (n := xVars) (m := xVars - 1) (by norm_num) hτ).bind' fun τ ↦ ?_
  exact if hτl : τ.length = xVars then
    ((eqSumcheckGSpec (T := 0) hst hcard R (Fm := fun q acc ↦ eqCubeSumF τ xVars (zeroGE Q lay (zq q)) acc)
        (eqCubeSumF_eqFamily τ xVars 2 hτl _ fun q pre post ↦ polyLEF_zeroGE Q lay (zq q) pre post)
        (count := 3) (by norm_num) (by norm_num) (g := gZero) (by norm_num) hz τ [] 0 (by simp)).mono
      (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦ ⟨fun v hv ↦ by
          rw [hτl, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hv
          rw [hv, ← zeroGE_cube Q lay (zq q) hτl]
          exact hq.1.symm, hq.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl zero_le).bind' fun rf ↦
    if hrf : rf.1.length = xVars then
      ((e2ReadsSpec hst (fun q ↦ rf.2 = eqCubeSumF τ xVars (zeroGE Q lay (zq q)) ([] ++ rf.1) ∧ R q)
          hT 2).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind' fun v ↦
        (Spec.require (Pre := fun h ↦ v.length = 3 ∧ Doomed C (fun q ↦
            rf.2 = eqCubeSumF τ xVars (zeroGE Q lay (zq q)) ([] ++ rf.1) ∧ R q) h)
          (Post := fun _ h ↦ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3 Q lay (zq q) rf.1 ∧ R q) h)
          fun _ hp hc ↦ ⟨hp.1, Doomed.mono hp.2 fun q hq ↦ ⟨by
            rw [List.nil_append, eqCubeSumF_full _ _ _ hrf hτl, hc, zeroGE, hq.1]; rfl, hq.2⟩⟩).bind' fun _ ↦
          (Spec.ret (Post := fun r h ↦ r.1.length = xVars ∧ r.2.length = 3 ∧
              Doomed C (fun q ↦ r.2 = vals3 Q lay (zq q) r.1 ∧ R q) h) (rf.1, v)).mono
            (fun _ hp ↦ ⟨hrf, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hrf (hp.1.trans (by simp [hτl]))) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hτl (hp.1.trans (by norm_num))) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
end Phase
end Lvm6.Ty
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Finset
open Lvm6.Mb (ClaimE BClaimG eqAboveG kG)
section Gen
variable {M : Type} [AddCommMonoid M]
theorem listRange_sumW (n : ℕ) (f : ℕ → M) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem sum_list_swapW {α ι : Type} (s : Finset ι) (l : List α) (F : α → ι → M) :
    ∑ u ∈ s, (l.map fun a ↦ F a u).sum = (l.map fun a ↦ ∑ u ∈ s, F a u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
theorem sum_regionsW (N : ℕ) : ∀ (L : List YReg), L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base) →
    (∀ r ∈ L, r.base + 2 ^ r.log ≤ N) → ∀ (f : ℕ → M), (∀ y, (∀ reg ∈ L, ¬ reg.Has y) → f y = 0) →
    ∑ y ∈ range N, f y = (L.map fun reg ↦ ∑ i ∈ range (2 ^ reg.log), f (reg.base + i)).sum
  | [], _, _, f, hf => by
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun y _ ↦ hf y (by simp)
  | r :: rs, hP, hN, f, hf => by
    have hrN := hN r (List.mem_cons_self ..)
    have hsplit : ∑ y ∈ range N, f y = ∑ y ∈ range N, (if r.Has y then f y else 0) +
        ∑ y ∈ range N, (if r.Has y then 0 else f y) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    have h1 : ∑ y ∈ range N, (if r.Has y then f y else 0) = ∑ i ∈ range (2 ^ r.log), f (r.base + i) := by
      rw [← Finset.sum_filter]
      have hset : (range N).filter (fun y ↦ r.Has y) = Finset.Ico r.base (r.base + 2 ^ r.log) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, YReg.Has]; omega
      rw [hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h2 := sum_regionsW N rs (List.Pairwise.of_cons hP) (fun x hx ↦ hN x (List.mem_cons_of_mem _ hx))
      (fun y ↦ if r.Has y then 0 else f y) (fun y hy ↦ by
        split_ifs with hr
        · rfl
        · exact hf y fun reg hreg ↦ by
            rcases List.mem_cons.mp hreg with rfl | hreg
            · exact hr
            · exact hy reg hreg)
    rw [hsplit, h1, h2, List.map_cons, List.sum_cons]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    have hle := List.rel_of_pairwise_cons hP hreg
    rw [ite_eq_right (by simp only [YReg.Has]; omega)]
variable (Ti : TInst6)
theorem regSumW_sources (f : ℕ → M) :
    regSumW Ti (· == .com) f + regSumW Ti (· == .sflat) f + regSumW Ti (· == .sigma) f +
        regSumW Ti (· == .ks) f + (regSumW Ti (· == .pub) f + regSumW Ti (· == .qlt) f +
          regSumW Ti (· == .one) f) =
      (Ti.lay.yregs.map fun reg ↦ ∑ i ∈ range (2 ^ reg.log), f (reg.base + i)).sum := by
  unfold regSumW
  generalize Ti.lay.yregs = L
  induction L with
  | nil => simp
  | cons reg L ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, listRange_sumW]
    cases reg.src <;> simp <;> abel
theorem regSumW_congr (S : YSrc → Bool) {f g : ℕ → M}
    (h : ∀ reg ∈ Ti.lay.yregs, S reg.src = true → ∀ i < 2 ^ reg.log, f (reg.base + i) = g (reg.base + i)) :
    regSumW Ti S f = regSumW Ti S g := by
  unfold regSumW
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [h reg hreg hS i (List.mem_range.mp hi)]
  · rfl
theorem sum_regSumW {ι : Type} (S : YSrc → Bool) (s : Finset ι) (G : ι → ℕ → M) :
    ∑ u ∈ s, regSumW Ti S (G u) = regSumW Ti S fun y ↦ ∑ u ∈ s, G u y := by
  unfold regSumW
  rw [sum_list_swapW]
  refine congrArg List.sum (List.map_congr_left fun reg _ ↦ ?_)
  split_ifs
  · exact sum_list_swapW s _ _
  · exact Finset.sum_const_zero
end Gen
theorem regSumW_mul {R : Type} [CommSemiring R] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → R) (c : R) :
    regSumW Ti S f * c = regSumW Ti S fun y ↦ f y * c := by
  unfold regSumW
  rw [← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun reg _ ↦ ?_)
  split_ifs
  · rw [← List.sum_map_mul_right]
  · exact zero_mul c
theorem polyLEF_listSumE {F : Type} [Field F] {α : Type} (d : ℕ) (l : List α) (G : α → F → F)
    (h : ∀ a ∈ l, PolyLEF d (G a)) : PolyLEF d fun x ↦ (l.map fun a ↦ G a x).sum := by
  induction l with
  | nil => exact (PolyLEF.const d 0).congr fun _ ↦ rfl
  | cons a l ih =>
    exact (PolyLEF.add (h a (List.mem_cons_self ..))
      (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))).congr fun _ ↦ rfl
section Inst
variable (Ti : TInst6) (L : Lvm.M3.Lay)
theorem src?_eq (y : ℕ) : Ti.src? y = ysrcL Ti.lay.yregs y := rfl
theorem yregs_pairwise (hTi : Ti.Ok) :
    Ti.lay.yregs.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base) ∧
      ∀ r ∈ Ti.lay.yregs, r.base + 2 ^ r.log ≤ 2 ^ yVars := by
  have h := hTi.1
  unfold Lay.Ok Lay.okB at h
  simp only [Bool.and_eq_true] at h
  exact yregsSorted_pairwise _ h.1.1.1.1.2
theorem src?_mem (hTi : Ti.Ok) {reg : YReg} (hreg : reg ∈ Ti.lay.yregs) {i : ℕ} (hi : i < 2 ^ reg.log) :
    Ti.src? (reg.base + i) = some reg.src :=
  ysrcL_of_mem (yregs_pairwise Ti hTi).1 hreg hi
end Inst
def zwE (z : ℕ → FK) (y : ℕ) : E2 := kG (z y)
def mleYE (pt : List E2) (f : ℕ → E2) : E2 := ∑ y ∈ range (2 ^ pt.length), eqAtF pt y * f y
theorem kG_ofBF64 (b : K) : kG (FK.ofBF64 b) = algebraMap K E2 b := by
  rw [kG, Lvm.FE2.toE2_ofK, FK.toBF64_ofBF64]; rfl
theorem kG_zero : kG 0 = 0 := by
  rw [kG, Lvm.FE2.toE2_ofK, FK.toBF64_zero, Lvm.Quad.C_eq_algebraMap, map_zero]
theorem kG_one : kG 1 = 1 := by
  rw [kG, Lvm.FE2.toE2_ofK, FK.toBF64_one, Lvm.Quad.C_eq_algebraMap, map_one]
section Facts
variable (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
end Facts
end Lvm6.Ty
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.Acc LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Polynomial Finset
open scoped ENNReal
theorem lineE_zero : ∀ (a b : List E2), a.length = b.length → lineE a b 0 = a
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: a, v :: b, h => by
    have ih := lineE_zero a b (by simpa using h)
    simp only [lineE, List.zipWith_cons_cons, zero_mul, add_zero] at ih ⊢
    rw [ih]
theorem lineE_one : ∀ (a b : List E2), a.length = b.length → lineE a b 1 = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, v :: b, h => by
    have ih := lineE_one a b (by simpa using h)
    simp only [lineE, List.zipWith_cons_cons, one_mul] at ih ⊢
    rw [ih, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
noncomputable def hPolyE (hs : List E2) : E2[X] := hs.foldr (fun c acc ↦ C c + X * acc) 0
theorem eval_hPolyE (hs : List E2) (t : E2) : (hPolyE hs).eval t = hEvalE hs t := by
  induction hs with
  | nil => simp [hPolyE, hEvalE]
  | cons c hs ih =>
    simp only [hPolyE, List.foldr_cons, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X] at ih ⊢
    rw [ih]; rfl
theorem natDegree_hPolyE : ∀ (hs : List E2) (n : ℕ), hs.length ≤ n + 1 → (hPolyE hs).natDegree ≤ n
  | [], _, _ => by simp [hPolyE]
  | c :: hs, n, h => by
    simp only [hPolyE, List.foldr_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    rcases hs with _ | ⟨c', hs'⟩
    · simp
    · have hn : 1 ≤ n := by simp at h; (clear * - n hs' h; omega)
      refine (natDegree_mul_le).trans ?_
      have := natDegree_hPolyE (c' :: hs') (n - 1) (by simp at h ⊢; (clear * - hs' n hn h; omega))
      have hX : (X : E2[X]).natDegree ≤ 1 := natDegree_X_le
      simp only [hPolyE] at this
      (clear * - c' hs' n c hn this hX; omega)
noncomputable def eqPolyE : List E2 → List E2 → ℕ → E2[X]
  | x :: a, v :: b, w =>
    (if w % 2 = 1 then C x + X * C (x + v) else 1 + (C x + X * C (x + v))) * eqPolyE a b (w / 2)
  | _, _, _ => 1
theorem eval_eqPolyE : ∀ (a b : List E2) (w : ℕ) (t : E2),
    (eqPolyE a b w).eval t = eqAtF (lineE a b t) w
  | [], _, _, _ => by simp [eqPolyE, lineE]
  | _ :: _, [], _, _ => by simp [eqPolyE, lineE]
  | x :: a, v :: b, w, t => by
    simp only [eqPolyE, lineE, List.zipWith_cons_cons, eval_mul, eqAtF_succ]
    rw [← lineE, ← eval_eqPolyE a b (w / 2) t]
    split_ifs <;> simp
theorem natDegree_eqPolyE : ∀ (a b : List E2) (w : ℕ), (eqPolyE a b w).natDegree ≤ a.length
  | [], _, _ => by simp [eqPolyE]
  | _ :: _, [], _ => by simp [eqPolyE]
  | x :: a, v :: b, w => by
    simp only [eqPolyE, List.length_cons]
    have ha := natDegree_eqPolyE a b (w / 2)
    have hl : (C x + X * C (x + v) : E2[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by
        have := natDegree_X_le (R := E2); simp only [natDegree_C]; (clear * - this; omega))))
    split_ifs
    · exact (natDegree_mul_le).trans (by (clear * - x v a b w ha hl; omega))
    · refine (natDegree_mul_le).trans ?_
      have : (1 + (C x + X * C (x + v)) : E2[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) hl)
      (clear * - x v a b w ha this; omega)
theorem lineDeg_sparseE (es : List (ℕ × E2)) (a b : List E2) :
    ∃ g : E2[X], g.natDegree ≤ a.length ∧
      ∀ t, g.eval t = (es.map fun p ↦ p.2 * eqAtF (lineE a b t) p.1).sum := by
  induction es with
  | nil => exact ⟨0, by simp, fun t ↦ by simp⟩
  | cons p es ih =>
    obtain ⟨g, hg, hgv⟩ := ih
    refine ⟨C p.2 * eqPolyE a b p.1 + g, ?_, fun t ↦ ?_⟩
    · exact (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (natDegree_eqPolyE a b p.1)) hg)
    · rw [eval_add, eval_mul, eval_C, eval_eqPolyE, hgv, List.map_cons, List.sum_cons]
theorem toE2_ofE2E (y : E2) : FE2.toE2 (ofE2 y) = y := rfl
theorem toE2_eqWE : ∀ (l : List E2) (w : ℕ), FE2.toE2 (eqWT (l.map ofE2) w) = eqAtF l w
  | [], _ => by simp [eqWT, eqAtF]
  | r :: l, w => by
    simp only [List.map_cons, eqWT, eqAtF_succ, FE2.fe2_mul_eq, toE2_eqWE l]
    split_ifs
    · rw [toE2_ofE2E]
    · rw [FE2.toE2_add, FE2.toE2_one, toE2_ofE2E]
theorem toE2_foldrE {α : Type} (l : List α) (g : α → FE2) :
    FE2.toE2 (l.foldr (fun e acc ↦ g e + acc) 0) = (l.map fun e ↦ FE2.toE2 (g e)).sum := by
  induction l with
  | nil => simp
  | cons e l ih => rw [List.foldr_cons, FE2.toE2_add, ih, List.map_cons, List.sum_cons]
theorem phiQE_eq_sum (Q : Program) (lay : Lay) (pt : List E2) :
    PhiQE Q lay pt = ((entsE Q lay).map fun e ↦ FE2.toE2 e.c * eqAtF pt (EntT.idxE e)).sum := by
  unfold PhiQE PhiQFE
  rw [toE2_foldrE]
  exact congrArg List.sum (List.map_congr_left fun e _ ↦ by rw [FE2.fe2_mul_eq, toE2_eqWE])
def matMleE (Q : Program) (lay : Lay) (o : ℕ) (rxy : List E2) : E2 :=
  (((entsE Q lay).filter fun e ↦ e.o == o).map fun e ↦ FE2.toE2 e.c * eqAtF rxy (e.x + 2 ^ xVars * e.y)).sum
theorem entsE_o (Q : Program) (lay : Lay) : ∀ e ∈ entsE Q lay, e.o < 4 := fun e he ↦ by
  have := (List.mem_filter.mp he).2
  simpa using this
theorem sum_sel_filterE (g : ℕ → E2) (f : EntT → E2) :
    ∀ l : List EntT, (∀ e ∈ l, e.o < 4) →
      ∑ w ∈ range (2 ^ selBitsE), g w * ((l.filter fun e ↦ e.o == w).map f).sum =
        (l.map fun e ↦ g e.o * f e).sum
  | [], _ => by simp
  | e :: l, hl => by
    have ih := sum_sel_filterE g f l fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')
    have he : e.o < 2 ^ selBitsE := hl e (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, ← ih]
    rw [Finset.sum_congr rfl fun w _ ↦ show g w * ((((e :: l).filter fun e ↦ e.o == w)).map f).sum =
        (if e.o = w then g e.o * f e else 0) + g w * ((l.filter fun e ↦ e.o == w).map f).sum by
      by_cases h : e.o = w
      · subst h; simp [mul_add]
      · simp [h]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr he)]
def deltaE (Q : Program) (lay : Lay) (vs rxy : List E2) (o : ℕ) : E2 := vs.getD o 0 - matMleE Q lay o rxy
theorem yOwnE_eq (vs κ : List E2) (hvs : vs.length = 4) (hκ : κ.length = selBitsE) :
    yOwnE vs κ = ∑ w ∈ range (2 ^ selBitsE), eqAtF κ w * vs.getD w 0 := by
  have hn : vs.length ≤ 2 ^ κ.length := by rw [hvs, hκ]; norm_num
  have hk : (eqKernelF κ).take vs.length = eqKernelF κ := by
    rw [List.take_of_length_le]
    rw [eqKernelF_length, hκ, hvs]; norm_num
  unfold yOwnE
  rw [← hk, dot_eqKernelF κ vs hn, hvs]
  rfl
theorem phiQE_fold (Q : Program) (lay : Lay) (rxy vs : List E2) (hvs : vs.length = 4) (κ : List E2)
    (hκ : κ.length = selBitsE) :
    yOwnE vs κ - PhiQE Q lay (κ ++ rxy) = ∑ w ∈ range (2 ^ selBitsE), eqAtF κ w * deltaE Q lay vs rxy w := by
  have hphi : PhiQE Q lay (κ ++ rxy) = ∑ w ∈ range (2 ^ selBitsE), eqAtF κ w * matMleE Q lay w rxy := by
    simp only [matMleE]
    rw [sum_sel_filterE (eqAtF κ) _ _ (entsE_o Q lay), phiQE_eq_sum]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have ho := entsE_o Q lay e he
    rw [eqAtF_append, hκ, eqAtF_mod κ, hκ, Lvm6.Ty.EntT.idxE,
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) % 2 ^ selBitsE = e.o by
        rw [show (2 : ℕ) ^ selBitsE = 4 from rfl]; (clear * - e ho; omega),
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) / 2 ^ selBitsE = e.x + 2 ^ xVars * e.y by
        rw [show (2 : ℕ) ^ selBitsE = 4 from rfl]; (clear * - e ho; omega)]
    ring
  rw [yOwnE_eq vs κ hvs hκ, hphi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [deltaE, mul_sub]
theorem lineDegE (Q : Program) (lay : Lay) (a b : List E2) (ha : a.length = phiVarsE) :
    ∃ g : E2[X], g.natDegree ≤ phiVarsE ∧ ∀ t, g.eval t = PhiQE Q lay (lineE a b t) := by
  obtain ⟨g, hg, hgv⟩ := lineDeg_sparseE ((entsE Q lay).map fun e ↦ (EntT.idxE e, FE2.toE2 e.c)) a b
  refine ⟨g, ha ▸ hg, fun t ↦ ?_⟩
  rw [hgv, phiQE_eq_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e _ ↦ rfl)
section Bad
variable {Q : Program} {lay : Lay} {yIn : E2} {a rxy vs : List E2} {εmax T : ℝ≥0∞}
end Bad
end Lvm6.Ty
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Verifier
open Polynomial Finset
open scoped ENNReal
theorem entsE_fit (Q : Program) (lay : Lay) (hlay : lay.Ok Q) :
    ∀ e ∈ entsE Q lay, e.o < 4 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars := fun e he ↦
  ⟨entsE_o Q lay e he, (entsT_fit Q lay hlay e (List.mem_filter.mp he).1).2⟩
def kE (o : ℕ) : ℕ := if o = 0 then 0 else if o = 1 then 1 else 2
def inOE (k o : ℕ) : Prop := (k = 0 ∧ o = 0) ∨ (k = 1 ∧ o = 1) ∨ (k = 2 ∧ (o = 2 ∨ o = 3))
instance (k o : ℕ) : Decidable (inOE k o) := by unfold inOE; infer_instance
theorem sum_inOE (γ : E2) {o : ℕ} (ho : o < 4) :
    ∑ k ∈ range 3, (if inOE k o then γ ^ k else 0) = γ ^ kE o := by
  interval_cases o <;> simp [inOE, kE]
theorem toE2_foldr_filterE (l : List EntT) (p : EntT → Bool) (g : EntT → FE2) :
    FE2.toE2 ((l.filter p).foldr (fun e acc ↦ g e + acc) 0) =
      (l.map fun e ↦ if p e then FE2.toE2 (g e) else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    by_cases hp : p e
    · simp [hp, FE2.toE2_add, ih]
    · simp [hp, ih]
theorem sum_map_filter_of {α : Type} (l : List α) (p : α → Bool) (F : α → E2)
    (h : ∀ e ∈ l, p e = false → F e = 0) : ((l.filter p).map F).sum = (l.map F).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun e he ↦ h e (List.mem_cons_of_mem _ he)
    by_cases hp : p a
    · simp [hp, ih']
    · simp [hp, ih', h a List.mem_cons_self (by simpa using hp)]
theorem toE2_matZT (Q : Program) (lay : Lay) (z : ℕ → FK) {o : ℕ} (ho : o < 4) (x : ℕ) :
    FE2.toE2 (matZT Q lay o z x) = ((entsE Q lay).map fun e ↦
      if e.o = o ∧ e.x = x then FE2.toE2 e.c * zwE z e.y else 0).sum := by
  unfold matZT
  rw [toE2_foldr_filterE, entsE, sum_map_filter_of _ _ _ fun e _ he ↦ by
    have : ¬ e.o < 4 := by simpa using he
    rw [ite_eq_right (by omega)]]
  refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
  simp only [Bool.and_eq_true, beq_iff_eq, FE2.fe2_mul_eq, zwE, Lvm6.Mb.kG]
theorem colE_sum (Q : Program) (lay : Lay) (z : ℕ → FK) {k : ℕ} (hk : k < 3) (x : ℕ) :
    colE Q lay z k x = ((entsE Q lay).map fun e ↦
      if inOE k e.o ∧ e.x = x then FE2.toE2 e.c * zwE z e.y else 0).sum := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [colE, ite_eq_left rfl, toE2_matZT Q lay z (by norm_num)]
    exact congrArg List.sum (List.map_congr_left fun e _ ↦ by simp [inOE])
  · rw [colE, ite_eq_right (by norm_num), ite_eq_left rfl, toE2_matZT Q lay z (by norm_num)]
    exact congrArg List.sum (List.map_congr_left fun e _ ↦ by simp [inOE])
  · rw [colE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), FE2.toE2_add, toE2_matZT Q lay z (by norm_num),
      toE2_matZT Q lay z (by norm_num), ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
    by_cases h2 : e.o = 2
    · simp [inOE, h2]
    · by_cases h3 : e.o = 3
      · simp [inOE, h3]
      · simp [inOE, h2, h3]
theorem sum_slot_collapseE (l : List EntT) (N : ℕ) (hl : ∀ e ∈ l, e.x < N) (P : EntT → Prop) [DecidablePred P]
    (w : ℕ → E2) (f : EntT → E2) :
    ∑ x ∈ range N, w x * (l.map fun e ↦ if P e ∧ e.x = x then f e else 0).sum =
      (l.map fun e ↦ if P e then w e.x * f e else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := hl e (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib,
      ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')]
    congr 1
    by_cases hP : P e
    · simp only [hP, true_and, ite_true]
      rw [Finset.sum_eq_single e.x (fun b _ hb ↦ by rw [ite_eq_right (Ne.symm hb), mul_zero])
        (fun h ↦ absurd (Finset.mem_range.mpr he) h), ite_eq_left rfl]
    · simp [hP]
theorem mleXE_colE (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (z : ℕ → FK) {k : ℕ} (hk : k < 3)
    {rx : List E2} (hrx : rx.length = xVars) :
    mleXE rx (colE Q lay z k) = ((entsE Q lay).map fun e ↦
      if inOE k e.o then eqAtF rx e.x * (FE2.toE2 e.c * zwE z e.y) else 0).sum := by
  have hb : ∀ e ∈ entsE Q lay, e.x < 2 ^ rx.length := fun e he ↦ hrx ▸ (entsE_fit Q lay hlay e he).2.1
  rw [mleXE, ← sum_slot_collapseE _ _ hb (fun e ↦ inOE k e.o) _ _]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q lay z hk x]
theorem sum_k_collapseE (l : List EntT) (hl : ∀ e ∈ l, e.o < 4) (γ : E2) (a : EntT → E2) :
    ∑ k ∈ range 3, γ ^ k * (l.map fun e ↦ if inOE k e.o then a e else 0).sum =
      (l.map fun e ↦ γ ^ kE e.o * a e).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib,
      ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')]
    congr 1
    rw [← sum_inOE γ (hl e (List.mem_cons_self ..)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
theorem sum_pos_collapseE {α : Type} (l : List α) (pos : α → ℕ) (N : ℕ) (hl : ∀ e ∈ l, pos e < N)
    (f : α → E2) : ∑ u ∈ range N, (l.map fun e ↦ if pos e = u then f e else 0).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (hl e (List.mem_cons_self ..)))]
theorem wBatchE_eq (γ : E2) (v : List E2) : wBatchE γ v = ∑ k ∈ range 3, γ ^ k * v.getD k 0 := by
  simp [wBatchE, Finset.sum_range_succ]
theorem polyLEF_mleYE (pre post : List E2) (f : ℕ → E2) : PolyLEF 1 fun x ↦ mleYE (pre ++ x :: post) f :=
  (polyLEF_mle pre post (2 ^ (pre.length + post.length + 1)) f).congr fun x ↦ by
    rw [mleYE, List.length_append, List.length_cons, Nat.add_assoc]
theorem gamma_escapeE {g : ℕ} (hg : g ≤ 64) {v w : List E2} (hv : v.length = 3) (hw : w.length = 3)
    (hne : v ≠ w) :
    avgE (fun c ↦ indE (powOK g c ∧ wBatchE (e2OfE c) v = wBatchE (e2OfE c) w)) ≤ errG g 2 := by
  set p : E2[X] := ∑ k ∈ range 3, C (v.getD k 0 - w.getD k 0) * X ^ k with hp
  obtain ⟨k, hk, hvk⟩ : ∃ k < 3, v.getD k 0 ≠ w.getD k 0 := by
    by_contra hall
    push Not at hall
    refine hne (List.ext_getElem (hv.trans hw.symm) fun i hi _ ↦ ?_)
    have := hall i (by (clear * - i g v w hv hi; omega))
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)] at this
  have hp0 : p ≠ 0 := by
    intro h
    have hc := congrArg (AddMonoidAlgebra.coeff · k) h
    simp only [hp, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, coeff_zero] at hc
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hk)] at hc
    exact hvk (sub_eq_zero.mp hc)
  have hdeg : p.natDegree ≤ 2 := by
    rw [hp]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans (sampleG_escape hg hp0 (q := 0) hdeg (by simp))
  rw [eval_zero, hp, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have h2 := h.2
  rw [wBatchE_eq, wBatchE_eq] at h2
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
  exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans h2
theorem wGE_eq (γ : E2) (vs : List E2) : wGE γ vs = ∑ o ∈ range (2 ^ selBitsE), γ ^ kE o * vs.getD o 0 := by
  simp only [wGE, show (2 : ℕ) ^ selBitsE = 4 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, kE]
  norm_num
  ring
section Phase
variable (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (R : Column L.nuMain × Column L.nuRec → Prop)
variable {L₀ : ℕ} {εmax T : ℝ≥0∞} {C : List Ev → Set (Column L.nuMain × Column L.nuRec)}
end Phase
end Lvm6.Ty
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Verifier
open Lvm6.Mb (ClaimE)
open Finset
open scoped ENNReal NNReal
section Phases
variable (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (acc : List E2 × E2)
  (R : Column L.nuMain × Column L.nuRec → Prop)
end Phases
theorem errG_le_εI {c g : ℕ} (h : Lvm6.Params.admits c g = true) : errG g c ≤ εI := by
  have h2 : (((c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) : ℝ≥0) : ℝ≥0∞) ≤ ((25 * (2 : ℝ≥0)⁻¹ ^ 133 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (Lvm6.Params.group_le_εI h)
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_inv_two, ENNReal.coe_ofNat]
    at h2
  unfold errG εI
  rw [ENNReal.inv_pow]
  calc (2 : ℝ≥0∞)⁻¹ ^ g * (c * (2 : ℝ≥0∞)⁻¹ ^ 128) = c * (2 : ℝ≥0∞)⁻¹ ^ (128 + g) := by rw [pow_add]; ring
    _ ≤ _ := h2
end Lvm6.Ty
end
end ScopeLvm6TySpecP
section ScopeLvm6PhBTyZero
set_option autoImplicit false
namespace Lvm6.PhB
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gTau gZero colE deltaZE zfinE mleXE polyLEF_mleXE wiringRelE_of_zeroOn WiringRelE)
open Finset
open scoped ENNReal
abbrev xVars2 : ℕ := xVars + 1
def qAt (Q0 Q1 : Program) (t : ℕ) : Program := if t = 0 then Q0 else Q1
def layAt (lay0 lay1 : Lay) (t : ℕ) : Lay := if t = 0 then lay0 else lay1
def colQ2 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zz : ℕ → ℕ → FK) (j x' : ℕ) : E2 :=
  colE (qAt Q0 Q1 (x' / 2 ^ xVars)) (layAt lay0 lay1 (x' / 2 ^ xVars)) (zz (x' / 2 ^ xVars)) j (x' % 2 ^ xVars)
def deltaQ2 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zz : ℕ → ℕ → FK) (x' : ℕ) : E2 :=
  deltaZE (qAt Q0 Q1 (x' / 2 ^ xVars)) (layAt lay0 lay1 (x' / 2 ^ xVars)) (zz (x' / 2 ^ xVars)) (x' % 2 ^ xVars)
def vals3Q2 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zz : ℕ → ℕ → FK) (pt : List E2) : List E2 :=
  [mleXE pt (colQ2 Q0 lay0 Q1 lay1 zz 0), mleXE pt (colQ2 Q0 lay0 Q1 lay1 zz 1),
    mleXE pt (colQ2 Q0 lay0 Q1 lay1 zz 2)]
def zeroGQ2 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zz : ℕ → ℕ → FK) (pt : List E2) : E2 :=
  zfinE (vals3Q2 Q0 lay0 Q1 lay1 zz pt)
def abc3 (fin : E2) (v2 : List E2) : List E2 := [v2.getD 0 0, v2.getD 1 0, fin + v2.getD 0 0 * v2.getD 1 0]
def zeroProgQ2 : VerifierProgram (List E2 × List E2) :=
  e2Samples gTau xVars2 >>= fun τ ↦ sumcheckE2 gZero 0 3 (τ.map some) >>= fun rf ↦ e2Reads 2 >>= fun v2 ↦
    VerifierProgram.require (rf.2 = (abc3 rf.2 v2).getD 0 0 * (abc3 rf.2 v2).getD 1 0 + (abc3 rf.2 v2).getD 2 0)
      >>= fun _ ↦ pure (rf.1, abc3 rf.2 v2)
theorem polyLEF_zeroGQ2 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (pre post : List E2) :
    PolyLEF 2 fun x ↦ zeroGQ2 Q0 lay0 Q1 lay1 zz (pre ++ x :: post) :=
  PolyLEF.add (PolyLEF.mul (polyLEF_mleXE pre post _) (polyLEF_mleXE pre post _))
    ((polyLEF_mleXE pre post _).mono (by norm_num))
theorem mleXE_bitsN {n u : ℕ} (hu : u < 2 ^ n) (f : ℕ → E2) : mleXE (bitsF u n) f = f u := by
  rw [mleXE, bitsF_length]
  exact sum_eqAtF_bitsF hu f
theorem zeroGQ2_bits (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) {u : ℕ} (hu : u < 2 ^ xVars2) :
    zeroGQ2 Q0 lay0 Q1 lay1 zz (bitsF u xVars2) = deltaQ2 Q0 lay0 Q1 lay1 zz u := by
  simp only [zeroGQ2, zfinE, vals3Q2, List.getD_cons_zero, List.getD_cons_succ, mleXE_bitsN hu, colQ2, colE,
    deltaQ2, deltaZE, Lvm6.Ty.relE, FE2.toE2_add, FE2.fe2_mul_eq]
  simp
theorem zeroGQ2_cube (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) {τ : List E2} (hτ : τ.length = xVars2) :
    eqCubeSumF τ xVars2 (zeroGQ2 Q0 lay0 Q1 lay1 zz) [] = foldTF (deltaQ2 Q0 lay0 Q1 lay1 zz) τ 0 := by
  rw [eqCubeSumF_nil, foldTF, hτ]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [zeroGQ2_bits Q0 lay0 Q1 lay1 zz (Finset.mem_range.mp hu), mul_zero, add_zero]
theorem wiringRel_of_zeroOnQ2 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK)
    (h : ZeroOnF (deltaQ2 Q0 lay0 Q1 lay1 zz) [] xVars2) :
    WiringRelE Q0 lay0 (zz 0) ∧ WiringRelE Q1 lay1 (zz 1) := by
  have hAt : ∀ t < 2, ZeroOnF (deltaZE (qAt Q0 Q1 t) (layAt lay0 lay1 t) (zz t)) [] xVars := by
    intro t ht
    rw [zeroOnF_nil] at h ⊢
    intro x hx
    have hx' : x + 2 ^ xVars * t < 2 ^ xVars2 := by
      have e2 : 2 ^ xVars2 = 2 ^ xVars + 2 ^ xVars := by rw [xVars2, pow_succ, mul_two]
      rw [e2]
      generalize 2 ^ xVars = a at hx ⊢
      interval_cases t <;> omega
    have e := h _ hx'
    rwa [deltaQ2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hx, zero_add] at e
  exact ⟨wiringRelE_of_zeroOn Q0 lay0 h0 (zz 0) (by simpa [qAt, layAt] using hAt 0 (by norm_num)),
    wiringRelE_of_zeroOn Q1 lay1 h1 (zz 1) (by simpa [qAt, layAt] using hAt 1 (by norm_num))⟩
section Phase
variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)
noncomputable def zeroSpecQ2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hτ : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax) (hz : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax) (hT : T ≤ εmax) :
    Spec zeroProgQ2 (Doomed C (fun q ↦ ZeroOnF (deltaQ2 Q0 lay0 Q1 lay1 (zq q)) [] xVars2 ∧ R q))
      (fun r h ↦ r.1.length = xVars2 ∧ r.2.length = 3 ∧
        Doomed C (fun q ↦ r.2 = vals3Q2 Q0 lay0 Q1 lay1 (zq q) r.1 ∧ R q) h) εmax 0 T := by
  unfold zeroProgQ2
  refine (zeroSpecE2 (T := 0) hst hcard (g := gTau) (by norm_num) (fun q ↦ deltaQ2 Q0 lay0 Q1 lay1 (zq q)) R
    (n := xVars2) (m := xVars2 - 1) (by norm_num) hτ).bind' fun τ ↦ ?_
  exact if hτl : τ.length = xVars2 then
    ((eqSumcheckGSpec (T := 0) hst hcard R (Fm := fun q acc ↦ eqCubeSumF τ xVars2 (zeroGQ2 Q0 lay0 Q1 lay1 (zq q)) acc)
        (eqCubeSumF_eqFamily τ xVars2 2 hτl _ fun q pre post ↦ polyLEF_zeroGQ2 Q0 lay0 Q1 lay1 (zq q) pre post)
        (count := 3) (by norm_num) (by norm_num) (g := gZero) (by norm_num) hz τ [] 0 (by simp)).mono
      (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦ ⟨fun v hv ↦ by
          rw [hτl, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hv
          rw [hv, ← zeroGQ2_cube Q0 lay0 Q1 lay1 (zq q) hτl]
          exact hq.1.symm, hq.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl zero_le).bind' fun rf ↦
    if hrf : rf.1.length = xVars2 then
      ((e2ReadsSpec hst (fun q ↦ rf.2 = eqCubeSumF τ xVars2 (zeroGQ2 Q0 lay0 Q1 lay1 (zq q)) ([] ++ rf.1) ∧ R q)
          hT 1).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind' fun v2 ↦
        (Spec.require (Pre := fun h ↦ v2.length = 2 ∧ Doomed C (fun q ↦
            rf.2 = eqCubeSumF τ xVars2 (zeroGQ2 Q0 lay0 Q1 lay1 (zq q)) ([] ++ rf.1) ∧ R q) h)
          (Post := fun _ h ↦ (abc3 rf.2 v2).length = 3 ∧
            Doomed C (fun q ↦ abc3 rf.2 v2 = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rf.1 ∧ R q) h)
          fun _ hp hc ↦ ⟨rfl, Doomed.mono hp.2 fun q hq ↦ ⟨by
            rw [List.nil_append, eqCubeSumF_full _ _ _ hrf hτl, hc, zeroGQ2, hq.1]; rfl, hq.2⟩⟩).bind' fun _ ↦
          (Spec.ret (Post := fun r h ↦ r.1.length = xVars2 ∧ r.2.length = 3 ∧
              Doomed C (fun q ↦ r.2 = vals3Q2 Q0 lay0 Q1 lay1 (zq q) r.1 ∧ R q) h) (rf.1, abc3 rf.2 v2)).mono
            (fun _ hp ↦ ⟨hrf, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hrf (hp.1.trans (by simp [hτl]))) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hτl (hp.1.trans (by norm_num))) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
end Phase
end Lvm6.PhB
end ScopeLvm6PhBTyZero
