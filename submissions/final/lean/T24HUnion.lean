/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the T24 union's
  acceptance monotonicity (PR #78's `Lvm6UnionBV` at T24).

  * `VS6_isB`: the step driver `V.VS6` (any shape, any final check) rejects a version-3 (`isB`) proof (PR #78's
    `VS6H_isB` for `VS6`); `VSc24N_isB`: so does R10's T24 step verifier `VSc24N`.
  * `VScU3T24_isB`, `VScU3T24_not_isB`, `VScU3T24_of_VSc24N`, **`accV_mono3_24`**, **`Rel_mono3_24`**: what the
    T24 step verifier accepts, R11's T24 union `VScU3T24` accepts; `Rel (accV VSc24N) ⊆ Rel (accV VScU3T24)`
    (the lift `nodeB24` uses for the two children, PR #78's `accV_mono3`/`Rel_mono3`).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24HCopy

set_option autoImplicit false

namespace Lvm6.Cert.T24H

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6)

/-- **The step driver rejects a version-3 header**, at every shape (PR #78's `VS6H_isB` for `VS6`). -/
theorem VS6_isB (sh : V.VShape) (F : ByteArray → List V.NV → Bool) (vk c : Digest) (π : Proof)
    (h : isB π = true) : V.VS6 sh F vk c π = .ret false := by
  unfold V.VS6
  split
  · rename_i hs
    have hv : π.data.getD 7 0 ≠ V.magic6.getD 7 0 := by
      have : π.data.getD 7 0 = 0x03 := by simpa [isB] using h
      rw [this]; decide
    have e : ∀ l n, V.hdrOkWith l n sh.nStar vk c (π.extract 0 (V.hdrLen sh)) =
        V.hdrOkWithM V.magic6 l n sh.nStar vk c (π.extract 0 (V.hdrLen sh)) := fun _ _ ↦ rfl
    rw [e, V.hdrOkWithM_ver V.magic6 _ _ _ vk c π _ (by simp [V.hdrLen]; omega) hs hv, Bool.false_and,
      if_neg (by simp)]
  · rfl

theorem VSc24N_isB (Ti : TInst6) (P : V.PT) (vk c : Digest) (π : Proof) (h : isB π = true) :
    V.T24N.VSc24N Ti P vk c π = .ret false :=
  VS6_isB _ _ vk c π h

theorem VScU3T24_not_isB (Ti : TInst6) (P : V.PT) (vk c : Digest) (π : Proof) (h : isB π = false) :
    V.T24B.VScU3T24 Ti P vk c π = V.T24N.VSc24N Ti P vk c π := by
  simp only [V.T24B.VScU3T24, h, Bool.false_eq_true, if_false]

theorem VScU3T24_isB (Ti : TInst6) (P : V.PT) (vk c : Digest) (π : Proof) (h : isB π = true) :
    V.T24B.VScU3T24 Ti P vk c π = V.T24B.VSBcompact24 Ti P vk c π := by
  simp only [V.T24B.VScU3T24, h, if_true]

/-- **What the T24 step verifier accepts, the T24 union accepts** (on every trace). -/
theorem VScU3T24_of_VSc24N (Ti : TInst6) (P : V.PT) (vk c : Digest) (π : Proof) (T : Trace)
    (h : (V.T24N.VSc24N Ti P vk c π).runSeq T = some true) :
    (V.T24B.VScU3T24 Ti P vk c π).runSeq T = some true := by
  cases hB : isB π
  · rw [VScU3T24_not_isB Ti P vk c π hB]; exact h
  · rw [VSc24N_isB Ti P vk c π hB] at h
    cases T <;> simp [OProg.runSeq] at h

/-- **`accV` is monotone at T24** (PR #78's `accV_mono3`). -/
theorem accV_mono3_24 (Ti : TInst6) (P : V.PT) (vk c : Digest) (p : Signed)
    (h : accV (V.T24N.VSc24N Ti P) vk c p = true) : accV (V.T24B.VScU3T24 Ti P) vk c p = true := by
  unfold accV accWith at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Vwith_mono (VScU3T24_of_VSc24N Ti P) vk _ c p.π rfl p.tr h.2⟩

/-- **The relation is monotone at T24** (PR #78's `Rel_mono3`). -/
theorem Rel_mono3_24 (Ti : TInst6) (P : V.PT) (vk c : Digest) (w : Wit)
    (h : Rel (accV (V.T24N.VSc24N Ti P) vk) c w) : Rel (accV (V.T24B.VScU3T24 Ti P) vk) c w := by
  cases w with
  | leaf xs => rw [RecursionFast.Rel] at h ⊢; exact h
  | node c₁ c₂ p₁ p₂ =>
    rw [RecursionFast.Rel] at h ⊢
    exact ⟨h.1, accV_mono3_24 Ti P vk c₁ p₁ h.2.1, accV_mono3_24 Ti P vk c₂ p₂ h.2.2⟩

end Lvm6.Cert.T24H
