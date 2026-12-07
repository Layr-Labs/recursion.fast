-- New for P17F (LEAN stream, W): the opening's good-history facts for the extractor at the final shape `P17H`
-- (twin of `Lvm6WhirGW`'s `GWDc`/`openGood_W1C`), and for the two-shape opening `whirAtU` (`GWDcU`, `openGoodWU`).
import Lvm6CertPhases
import Lvm6UnionDefs

/-!
# The extractor's facts at `P17H` and for `whirAtU`

* **`GWDcG sh cl h`**: at `P17H`'s opening constants, the history splits at `N₀` after one commitment, the rest is
  an accepting run of `whirPG cl`, and `OpenSem` holds on it for `ladG` (level 0 from `1060198 − 6`); elsewhere `True`.
* `openGood_G`: the unfolded `Stmt.openGoodC GWDcG (fun _ cl ↦ whirPG cl)` on `P17H`-keyed shapes.
* **`GWDcU sh cl h`**: `GWDc sh cl h` on `P17`'s opening constants, `GWDcG sh cl h` otherwise.
* **`openGoodC_U`**: `Stmt.openGoodC GWDcU whirAtU`; **`openGoodWU inst`**: for `(phasesWU inst).whir`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

/-- **The extractor's facts at `P17H`, at a given claim** (the `P17H` twin of `GWDc`): at `P17H`'s opening
constants, the history splits at `N₀` after one commitment, the rest is an accepting run of `whirPG cl`, and
`OpenSem` holds on it (level 0 from the start agreement `1060198 − 6`); elsewhere `True`. -/
def GWDcG (sh : Shape) (cl : StackClaim6) (h : List Ev) : Prop :=
  openKeyG sh = true → ∃ N₀, (commits (h.take N₀)).length = 1 ∧
    (whirPG cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem WtE chalE2 ladG (w₀ cl) cl.2 (1060198 - 6) (commits h) (h.drop N₀)

/-- **The final shape's opening carries its facts**: from one commitment, `whirPG cl` accepts only on histories
with the unfolded body of `GWDcG`, each group's escape at most `εI`. -/
theorem openGood_G (cl : StackClaim6) : Nonempty (Spec (whirPG cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → ∃ N₀, (commits (h.take N₀)).length = 1 ∧
      (whirPG cl).after (h.drop N₀) = some (.ret true) ∧
      OpenSem WtE chalE2 ladG (w₀ cl) cl.2 (1060198 - 6) (commits h) (h.drop N₀)) Lvm6.εI 0 0) := by
  refine ⟨Spec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ l b, ((commits h₀).length = ladG.i + 1 ∧ h₀.length = N) →
      (whirPG cl).Reach h₀ l → (whirPG cl).after l = some (.ret b) →
      (whirPG cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha ↦ by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : ladG.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact (((ladSpecU ladG (1060198 - 6) ladG_ok (w₀ cl) cl.2 N).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
    le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirPG cl).after (h.drop N) = some (.ret b) ∧
      (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
        (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl

/-- **`GWDcG` for the final shape's opening** (unfolded `Stmt.openGoodC GWDcG (fun _ cl ↦ whirPG cl)`). -/
theorem openGood_GC : ∀ sh cl, Nonempty (Spec (whirPG cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWDcG sh cl h) Lvm6.εI 0 0) := fun _ cl ↦
  ⟨(openGood_G cl).some.mono (fun _ hp ↦ hp) (fun _ _ hp hb _ ↦ hp hb) le_rfl le_rfl le_rfl⟩

/-- **The extractor's facts for the two-shape opening**: `GWDc` on `P17`'s opening constants, the `P17H` twin
`GWDcG` otherwise. -/
def GWDcU (sh : Shape) (cl : StackClaim6) (h : List Ev) : Prop :=
  if openKey sh = true then GWDc sh cl h else GWDcG sh cl h

/-- `GWDcU` on `P17`'s opening constants. -/
theorem GWDcU_key {sh : Shape} (hk : openKey sh = true) (cl : StackClaim6) (h : List Ev) :
    GWDcU sh cl h = GWDc sh cl h := if_pos hk

/-- `GWDcU` off `P17`'s opening constants. -/
theorem GWDcU_nkey {sh : Shape} (hk : ¬ openKey sh = true) (cl : StackClaim6) (h : List Ev) :
    GWDcU sh cl h = GWDcG sh cl h := if_neg hk

/-- `GWDcU` at `P17H`, unfolded. -/
theorem GWDcU_P17H (cl : StackClaim6) (h : List Ev) :
    GWDcU P17H cl h ↔ ∃ N₀, (commits (h.take N₀)).length = 1 ∧
      (whirPG cl).after (h.drop N₀) = some (.ret true) ∧
      OpenSem WtE chalE2 ladG (w₀ cl) cl.2 (1060198 - 6) (commits h) (h.drop N₀) := by
  rw [GWDcU_nkey (by rw [openKey_P17H]; decide), GWDcG, openKeyG_P17H]
  exact ⟨fun H ↦ H rfl, fun H _ ↦ H⟩

/-- **`Stmt.openGoodC GWDcU whirAtU`**: from one commitment the two-shape opening accepts only on histories with
`GWDcU`, each group's escape at most `εI`. -/
theorem openGoodC_U : Stmt.openGoodC GWDcU whirAtU := by
  intro sh cl
  by_cases hk : openKey sh = true
  · rw [whirAtU_key hk]
    obtain ⟨S⟩ := X.openGoodC_W1 sh cl
    exact ⟨S.mono (fun _ hp ↦ hp) (fun b h hp hb ↦ by rw [GWDcU_key hk]; exact hp hb) le_rfl le_rfl le_rfl⟩
  · by_cases hg : openKeyG sh = true
    · have e : whirAtU sh cl = whirPG cl := by
        simp only [whirAtU, hk, hg, if_true, Bool.false_eq_true, if_false]
      rw [e]
      obtain ⟨S⟩ := openGood_GC sh cl
      exact ⟨S.mono (fun _ hp ↦ hp) (fun b h hp hb ↦ by rw [GWDcU_nkey hk]; exact hp hb) le_rfl le_rfl
        le_rfl⟩
    · have e : whirAtU sh cl = .fail := by
        simp only [whirAtU, hk, hg, Bool.false_eq_true, if_false]
      rw [e]
      exact ⟨Spec.fail⟩

end Lvm6.Whir

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The opening's good-history facts** (`HG`) for the two-shape phases. -/
theorem openGoodWU (inst : Hdr → Ty.TyInst6) : Stmt.openGoodC Whir.GWDcU (phasesWU inst).whir :=
  Whir.openGoodC_U

end Lvm6.V
