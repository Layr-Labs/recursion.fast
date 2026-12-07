-- New for H6 (L2, shape B): the final `S` branch (P17 + B). Shape B's proofs carry magic version 3 (SPEC-B §1:
-- `53 6C 76 6D 36 00 00 03`); the deployed two-shape branch `VScU` rejects every version-3 proof, so the three-shape
-- branch `VScU3 VSB` (`VSB` on version 3, `VSc6` otherwise) accepts everything `VSc6` accepts: the relation grows
-- monotonically (`Rel_mono3`), and every knowledge certificate lifts to a larger relation (`kcertMono`).
import Lvm6UnionAsm

/-!
# The three-shape `S` branch

* **`isB π`** (byte 7 is `3`), **`isBH x`** (the statement's), `isBH_take`; `magicB`.
* **`VS6H_isB`**, **`VS6M_isB`**, **`VSc6_isB`**, **`VScF_isB`**, **`VScU_isB`**: the deployed branches reject
  version 3 outright.
* **`VScU3 VSB`** `= if isB π then VSB else VSc6` (P17 + B; `P17H` dropped); `VScU3_not_isB`, `VScU3_isB`, **`VScU3_of_VSc6`**,
  **`accV_mono3`**, **`Rel_mono3`**.
* **`kcertMono`**: a knowledge certificate into `R` is one into any `R' ⊇ R`.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## Version 3 -/

/-- Shape B's magic (version 3). -/
def magicB : List UInt8 := [0x53, 0x6C, 0x76, 0x6D, 0x36, 0x00, 0x00, 0x03]

/-- **A version-3 proof**: byte 7 is `3`. -/
def isB (π : Proof) : Bool := π.data.getD 7 0 == 0x03

/-- **A version-3 statement** (header bytes): byte 7 is `3`. -/
def isBH (x : List UInt8) : Bool := x.getD 7 0 == 0x03

/-- **The statement's version byte is the proof's.** -/
theorem isBH_take (π : Proof) (n : ℕ) (hn : 8 ≤ n) : isBH (π.data.toList.take n) = isB π := by
  simp only [isBH, isB, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_take,
    show 7 < n by omega, if_true, Array.getElem?_toList]

theorem isF_of_isB {π : Proof} (h : isB π = true) : V.isF π = false := by
  have : π.data.getD 7 0 = 0x03 := by simpa [isB] using h
  simp [V.isF, this]

theorem isFH_of_isBH {x : List UInt8} (h : isBH x = true) : V.isFH x = false := by
  have : x.getD 7 0 = 0x03 := by simpa [isBH] using h
  unfold V.isFH
  rw [this]; decide

/-! ## The deployed branches reject version 3 -/

/-- **Today's driver rejects a version-3 header**, at every shape. -/
theorem VS6H_isB (sh : V.VShape) (F : ByteArray → List V.NV → Bool) (vk c : Digest) (π : Proof)
    (h : isB π = true) : V.VS6H sh F vk c π = .ret false := by
  rw [← V.VS6M_magic6]
  unfold V.VS6M
  split
  · rename_i hs
    have hv : π.data.getD 7 0 ≠ V.magic6.getD 7 0 := by
      have : π.data.getD 7 0 = 0x03 := by simpa [isB] using h
      rw [this]; decide
    rw [V.hdrOkWithM_ver V.magic6 _ _ _ vk c π _ (by simp [V.hdrLen]; omega) hs hv, Bool.false_and,
      if_neg (by simp)]
  · rfl

/-- `VSc6` rejects a version-3 proof. -/
theorem VSc6_isB (vk c : Digest) (π : Proof) (h : isB π = true) : VSc6 vk c π = .ret false := by
  unfold VSc6
  split
  · exact VS6H_isB _ _ vk c π h
  · rfl

/-- **The deployed two-shape branch rejects a version-3 proof.** -/
theorem VScU_isB (vk c : Digest) (π : Proof) (h : isB π = true) : VScU vk c π = .ret false := by
  rw [VScU_not_isF vk c π (isF_of_isB h)]
  exact VSc6_isB vk c π h

/-! ## The final branch: `P17` and shape B -/

/-- **The final `S` branch** (P17 + B): version 3 → `VSB`, otherwise the deployed `P17` branch `VSc6` (which rejects
versions 2 and 3). `P17H` is no longer accepted: the stream's last step is shape B. -/
def VScU3 (VSB : SProg) : SProg := fun vk c π => if isB π then VSB vk c π else VSc6 vk c π

theorem VScU3_not_isB (VSB : SProg) (vk c : Digest) (π : Proof) (h : isB π = false) :
    VScU3 VSB vk c π = VSc6 vk c π := by
  simp only [VScU3, h, Bool.false_eq_true, if_false]

theorem VScU3_isB (VSB : SProg) (vk c : Digest) (π : Proof) (h : isB π = true) :
    VScU3 VSB vk c π = VSB vk c π := by
  simp only [VScU3, h, if_true]

/-- **What the deployed `P17` branch accepts, the final branch accepts** (on every trace). -/
theorem VScU3_of_VSc6 (VSB : SProg) (vk c : Digest) (π : Proof) (T : Trace)
    (h : (VSc6 vk c π).runSeq T = some true) : (VScU3 VSB vk c π).runSeq T = some true := by
  cases hB : isB π
  · rw [VScU3_not_isB VSB vk c π hB]; exact h
  · rw [VSc6_isB vk c π hB] at h
    cases T <;> simp [OProg.runSeq] at h

/-- **`accV` is monotone**: the deployed acceptance implies the final acceptance. -/
theorem accV_mono3 (VSB : SProg) (vk c : Digest) (p : Signed) (h : accV VSc6 vk c p = true) :
    accV (VScU3 VSB) vk c p = true := by
  unfold accV accWith at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Vwith_mono (VScU3_of_VSc6 VSB) vk _ c p.π rfl p.tr h.2⟩

/-- **The relation is monotone**: `Rel (accV VSc6) ⊆ Rel (accV (VScU3 VSB))`. -/
theorem Rel_mono3 (VSB : SProg) (vk c : Digest) (w : Wit) (h : Rel (accV VSc6 vk) c w) :
    Rel (accV (VScU3 VSB) vk) c w := by
  cases w with
  | leaf xs => rw [RecursionFast.Rel] at h ⊢; exact h
  | node c₁ c₂ p₁ p₂ =>
    rw [RecursionFast.Rel] at h ⊢
    exact ⟨h.1, accV_mono3 VSB vk c₁ p₁ h.2.1, accV_mono3 VSB vk c₂ p₂ h.2.2⟩

/-- **A knowledge certificate into `R` is one into every larger relation.** -/
def kcertMono {S : Scheme} {R R' : Digest → Wit → Prop} (K : KCert S R) (hR : ∀ c w, R c w → R' c w) :
    KCert S R' :=
  ⟨K.cert, K.ε, K.cert_ε, K.ε_lt_one, K.B, K.εB, K.εB_lt_one, K.B_nil, K.B_read, K.B_commit, K.B_group, K.ext,
    fun hok hr ha hB hB' hD => hR _ _ (K.extract hok hr ha hB hB' hD)⟩

theorem kcertMono_ext {S : Scheme} {R R' : Digest → Wit → Prop} (K : KCert S R) (hR : ∀ c w, R c w → R' c w) :
    (kcertMono K hR).ext = K.ext := rfl

theorem kcertMono_ε {S : Scheme} {R R' : Digest → Wit → Prop} (K : KCert S R) (hR : ∀ c w, R c w → R' c w) :
    (kcertMono K hR).ε = K.ε := rfl

theorem kcertMono_εB {S : Scheme} {R R' : Digest → Wit → Prop} (K : KCert S R) (hR : ∀ c w, R c w → R' c w) :
    (kcertMono K hR).εB = K.εB := rfl

theorem εFS_kcertMono {S : Scheme} {R R' : Digest → Wit → Prop} (K : KCert S R) (hR : ∀ c w, R c w → R' c w) :
    Scheme.εFS (kcertMono K hR) = Scheme.εFS K := rfl

end Lvm6.Cert
