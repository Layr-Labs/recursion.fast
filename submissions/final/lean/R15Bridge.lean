-- R15 H19 port of ArthurOstapenko #229 Lvm6WhirGW and Back, with #140 G3R24Opening, its leanVM and recursion.fast predecessors.
import R15Commit
import R15Follow
import Lvm6WhirGW
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

namespace Lvm6.Whir.H19
open Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

noncomputable def iface24 (sh : Shape) : OpeningIface :=
  if openKeyAt P17T24 sh = true then ID else Whir.Itriv

noncomputable def whirAt24 (sh : Shape) (cl : StackClaim6) : VerifierProgram Bool :=
  if openKeyAt P17T24 sh = true then whirP cl else .fail

theorem commitSpec24 : Stmt.commitSpec6 iface24 commit6 := by
  intro sh
  by_cases h : openKeyAt P17T24 sh = true
  · have hk := openKeyAt_iff.mp h
    have hM : sh.M = 24 := hk.1
    have hg : (sh.lvl 0).gOod = 15 := by
      unfold Shape.lvl
      rw [hk.2.2.1]
      rfl
    have hp : commit6 sh = commitPD (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd := by
      unfold commit6 commitPD
      rw [hM, hg]
    rw [iface24, if_pos h, hp, hM]
    exact ⟨commitSpecKey _ _⟩
  · rw [iface24, if_neg h]
    exact ⟨Whir.commitSpecTriv sh⟩

theorem openSpec24 : Stmt.openSpec6 iface24 whirAt24 := by
  intro sh cl hcl
  by_cases h : openKeyAt P17T24 sh = true
  · have hM : sh.M = 24 := (openKeyAt_iff.mp h).1
    have hma : cl.Multiaffine 24 := hM ▸ hcl
    simp only [iface24, whirAt24, if_pos h]
    rw [hM]
    exact openSpecD cl (MA_w₀ cl hma)
  · simp only [iface24, whirAt24, if_neg h]
    exact ⟨Spec.fail⟩

theorem iface24_list (sh : Shape) : (iface24 sh).L₀ ≤ sh.L₀ := by
  unfold iface24
  split
  · rename_i h
    have hh := (openKeyAt_iff.mp h).2.2.2.2.2.2
    rw [hh]
    decide
  · exact Nat.zero_le _

def GWDc (sh : Shape) (cl : StackClaim6) (h : List Ev) : Prop :=
  openKeyAt P17T24 sh = true → ∃ N₀, (commits (h.take N₀)).length = 1 ∧
    (whirP cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem WtE chalE2 ladD (w₀ cl) cl.2 (186153 - 7) (commits h) (h.drop N₀)

theorem openGood_W1C : ∀ sh cl, Nonempty (Spec (whirAt24 sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWDc sh cl h) Lvm6.εI 0 0) := by
  intro sh cl
  by_cases hk : openKeyAt P17T24 sh = true
  · have e : whirAt24 sh cl = whirP cl := ite_eq_left hk
    rw [e]
    refine ⟨Spec.atLen fun N ↦ ?_⟩
    have hR : ∀ h₀ l b, ((commits h₀).length = ladD.i + 1 ∧ h₀.length = N) →
        (whirP cl).Reach h₀ l → (whirP cl).after l = some (.ret b) →
        (whirP cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
      fun h₀ l b hp _ ha ↦ by
        refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
        have hi : ladD.i + 1 = 1 := rfl
        rw [← hp.2]; simpa [hi] using hp.1
    exact (((ladSpecU ladD (186153 - 7) ladD_ok (w₀ cl) cl.2 N).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirP cl).after (h.drop N) = some (.ret b) ∧
        (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
          (fun b h hp hb _ ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl
  · have e : whirAt24 sh cl = .fail := ite_eq_right hk
    rw [e]
    exact ⟨Spec.fail⟩


theorem openingGood24_spec : Stmt.openGoodC GWDc whirAt24 := openGood_W1C

theorem commit24_actual : commit6 P17T24 = commitPD 18 128 := rfl
theorem opening24_actual (cl : StackClaim6) : whirAt24 P17T24 cl = whirP cl :=
  if_pos (openKeyAt_self P17T24)

section Rounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ} (dom : Fin n ↪ F)

omit [Fintype F] [DecidableEq F] in
open Classical in

theorem card_le_agree_of_nearT {Q : Wd F n (m + 1)} {d : ℕ} {S : Finset (Fin n)} {T : Tup F (m + 1)}
    (h : NearT dom Q d S T) : S.card ≤ (agree dom T Q).card + 1 := by
  obtain ⟨-, hb⟩ := h
  refine le_trans ?_ (Nat.add_le_add_left hb _)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  by_cases hx' : ∃ v, (T v).eval (dom x) ≠ Q v x
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx'⟩)
  · exact Finset.mem_union_left _ ((mem_agree _ _ _ _).mpr fun v ↦ by
      by_contra hne
      exact hx' ⟨v, hne⟩)

omit [DecidableEq F] in

theorem roundsBack {Ar : ℕ → ℕ} {d : ℕ} : ∀ (j t : ℕ) (rs : List (Rnd F)) (Q : Wd F n (m + j))
    (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ),
    GoodRs dom Ar d j t rs Q W σ →
    (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
    (0 < j → a ≤ Ar t - 1) →
    ∀ P : Tup F m, DegLE d P → aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
      foldsW j rs W P = foldsC j rs σ →
      ∃ T : Tup F (m + j), DegLE d T ∧ a ≤ (agree dom T Q).card ∧ W T = σ
  | 0, _, _, _, _, _, _, _, _, _, P, hP, hA, hW => ⟨P, hP, hA, hW⟩
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, P, hP, hA, hW => by
    obtain ⟨⟨-, hcb⟩, hG'⟩ := hG
    obtain ⟨T₁, hT₁, hA₁, hW₁⟩ := roundsBack j (t + 1) rs.tail _ _ _ (Ar t) hG'
      (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega)) P hP hA hW
    obtain ⟨T, hN, hWT⟩ := hcb T₁ hT₁ hA₁ hW₁
    refine ⟨T, hN.1, ?_, hWT⟩
    have h1 := card_le_agree_of_nearT dom hN
    have h2 := ha (Nat.succ_pos j)
    omega

end Rounds

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}

theorem openBack : ∀ {n ℓ : ℕ} (lad : Lad F WI n ℓ) (a : ℕ), LadOK I εmax lad a →
    ∀ (w : WI.Wt (0 + ℓ)) (σ : F) (cs : List (ℕ × ℕ × Word)) (l : List Ev), lad.WOK w →
      OpenSem WI I lad w σ a cs l →
      ∃ U : Tup F (0 + ℓ), DegLE lad.d U ∧ a ≤ (agree lad.dom U (lad.word (cs.take (lad.i + 1)))).card ∧
        WI.den w U = σ
  | _, ℓ, .fin V, a, hok, w, σ, cs, l, hw, hs => by
    have hok' : FinOK I εmax V a := hok
    obtain ⟨rs, l₁, l₂, -, -, hG, s, l₃, l₄, -, -, hA, hC⟩ := hs
    have hC' := hC hw
    rw [den_wFolds] at hC'
    exact roundsBack V.Fv.dom ℓ V.t₀ rs _ _ σ a hG hok'.hchain hok'.ha (V.Fv.fpoly s) (V.Fv.fdeg s) hA hC'
  | _, ℓ, .mid M rest, a, hok, w, σ, cs, l, hw, hs => by
    obtain ⟨h, hrest⟩ := hok
    obtain ⟨rs, l₁, l₂, -, -, hG, o, l₃, l₄, -, -, htf, hs'⟩ := hs
    obtain ⟨-, htb, hc⟩ := htf
    obtain ⟨U, hU, hUa, hUw⟩ := openBack rest M.A' hrest _ _ cs l₄ (h.hglue w hw rs o) hs'
    rw [h.den_wGlue w hw rs o, hc] at hUw
    have hi : rest.i + 1 = M.i + 2 := by rw [h.hi']
    rw [hi, h.hdom'] at hUa
    rw [h.hd'] at hU
    obtain ⟨hq, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
    have hq0 := congrFun hq 0
    simp only [coefQ, Fin.cons_zero, Pi.zero_apply] at hq0
    have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
      rw [TailIface.cand, map_add, h.hWH w hw rs o.hi, add_zero]
      exact sub_eq_zero.mp hq0
    rw [den_wFolds] at hWc
    exact roundsBack M.L.dom ℓ M.t₀ rs _ _ σ a hG h.hchain h.ha (M.L.cand o.hi U) (M.L.cand_deg U o.hi hU)
      hA hWc

end Ladder

theorem ladD_word_take (cs : List (ℕ × ℕ × Word)) :
    ladD.word (cs.take (ladD.i + 1)) = wordE true 0 (0 + 7) 18 cs := by
  funext u p
  show wordE true 0 (0 + 7) 18 (cs.take 1) u p = wordE true 0 (0 + 7) 18 cs u p
  simp only [wordE, List.getElem?_take, Nat.zero_lt_one, ite_true]

theorem openBackD (cl : StackClaim6) (hma : cl.Multiaffine 24) (cs : List (ℕ × ℕ × Word)) (l : List Ev)
    (hs : OpenSem WtE chalE2 ladD (w₀ cl) cl.2 (186153 - 7) cs l) :
    ∃ U : Tup E2 (0 + 7), DegLE (2 ^ 17 - 1 + 7) U ∧
      186153 - 7 ≤ (agree (domE 18 (by norm_num)) U (wordE true 0 (0 + 7) 18 cs)).card ∧
      WtE.den (w₀ cl) U = cl.2 := by
  obtain ⟨U, hU, hA, hW⟩ := openBack ladD _ ladD_ok (w₀ cl) cl.2 cs l ⟨rfl, MA_w₀ cl hma⟩ hs
  rw [ladD_word_take] at hA
  exact ⟨U, hU, hA, hW⟩

theorem back_holds (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 7)) (hU : DegLE (2 ^ 17 - 1 + 7) U)
    (hA : 186153 - 7 ≤ (agree (domE 18 (by norm_num)) U (wordE true 0 (0 + 7) 18 (commits h))).card)
    (hW : WtE.den (w₀ cl) U = cl.2) : decD U ∈ ballD h ∧ cl.Holds 24 (decD U) := by
  refine ⟨?_, hholdD cl (commits h) U hU hA hW⟩
  rw [ballD_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

def Back (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 7)) : Prop :=
  DegLE (2 ^ 17 - 1 + 7) U ∧
    186153 - 7 ≤ (agree (domE 18 (by norm_num)) U (wordE true 0 (0 + 7) 18 (commits h))).card ∧
    WtE.den (w₀ cl) U = cl.2

theorem back_of_GW (cl : StackClaim6) (h : List Ev) (hma : cl.Multiaffine 24) (hg : GWDc P17T24 cl h) :
    ∃ U, Back cl h U :=
  let ⟨_, _, _, hs⟩ := hg (openKeyAt_self P17T24)
  openBackD cl hma (commits h) _ hs

end Lvm6.Whir.H19

#print axioms Lvm6.Whir.H19.commitSpec24
#print axioms Lvm6.Whir.H19.openSpec24
#print axioms Lvm6.Whir.H19.iface24_list
#print axioms Lvm6.Whir.H19.openingGood24_spec
#print axioms Lvm6.Whir.H19.commit24_actual
#print axioms Lvm6.Whir.H19.opening24_actual
#print axioms Lvm6.Whir.H19.back_of_GW
#print axioms Lvm6.Whir.H19.back_holds
