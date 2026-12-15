import Lvm6Cert
import Lvm6LeafWhir

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps

/-! ## Version 3 (Shape B) and Version 4 (`Pure-Leaf_16`) -/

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

theorem isLeaf_of_isB {π : Proof} (h : isB π = true) : Lvm6.Leaf.isLeaf π = false := by
  simp only [isB, beq_iff_eq] at h
  simp only [Lvm6.Leaf.isLeaf, h]; decide

theorem isB_of_isLeaf {π : Proof} (h : Lvm6.Leaf.isLeaf π = true) : isB π = false := by
  simp only [Lvm6.Leaf.isLeaf, beq_iff_eq] at h
  simp only [isB, h]; decide

theorem isLeafH_of_isBH {x : List UInt8} (h : isBH x = true) : Lvm6.Leaf.isLeafH x = false := by
  simp only [isBH, beq_iff_eq] at h
  simp only [Lvm6.Leaf.isLeafH, h]; decide

theorem isBH_of_isLeafH {x : List UInt8} (h : Lvm6.Leaf.isLeafH x = true) : isBH x = false := by
  simp only [Lvm6.Leaf.isLeafH, beq_iff_eq] at h
  simp only [isBH, h]; decide

/-- `VS6` rejects a version-3 proof. -/
theorem VS6_isB (sh : V.VShape) (F : ByteArray → List V.NV → Bool) (vk c : Digest) (π : Proof)
    (h : isB π = true) : V.VS6 sh F vk c π = .ret false := by
  rw [← V.VS6H_eq, ← V.VS6M_magic6]
  unfold V.VS6M
  split
  · rename_i hs
    have hv : π.data.getD 7 0 ≠ V.magic6.getD 7 0 := by
      have : π.data.getD 7 0 = 0x03 := by simpa [isB] using h
      rw [this]; decide
    rw [V.hdrOkWithM_ver V.magic6 _ _ _ vk c π _ (by simp [V.hdrLen]; omega) hs hv, Bool.false_and,
      if_neg (by simp)]
  · rfl

/-- `fallbackVerifier` rejects a version-3 proof. -/
theorem fallbackVerifier_isB (sh : V.VShape) (F : ByteArray → List V.NV → Bool) (vk c : Digest) (π : Proof)
    (h : isB π = true) : fallbackVerifier sh F vk c π = .ret false := by
  unfold fallbackVerifier
  split
  · rename_i hsz
    have hb : isB (π.extract 0 rawBytes) = true := by
      have h7 : 7 < rawBytes := by decide
      have h7π : 7 < π.size := by rw [hsz]; decide
      have h7ex : (π.extract 0 rawBytes).data.getD 7 0 = π.data.getD 7 0 := by
        rw [ByteArray.data_extract, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
        have hs : 7 < (π.data.extract 0 rawBytes).size := by
          rw [Array.size_extract]; change 7 < min rawBytes π.size - 0; omega
        rw [Array.getElem?_eq_getElem hs, Array.getElem?_eq_getElem h7π, Array.getElem_extract]
      unfold isB at h ⊢
      rwa [h7ex]
    dsimp only
    rw [VS6_isB sh F vk c (π.extract 0 rawBytes) hb]
    cases fallbackAnswerTape π <;> rfl
  · rfl

/-- `VSc6` rejects a version-3 proof. -/
theorem VSc6_isB (vk c : Digest) (π : Proof) (h : isB π = true) : VSc6 vk c π = .ret false := by
  unfold VSc6
  split
  · exact fallbackVerifier_isB _ _ vk c π h
  · rfl

/-- `fallbackVerifier` rejects a version-4 (`Pure-Leaf_16`) proof. -/
theorem fallbackVerifier_isLeaf (sh : V.VShape) (F : ByteArray → List V.NV → Bool) (vk c : Digest) (π : Proof)
    (h : Lvm6.Leaf.isLeaf π = true) : fallbackVerifier sh F vk c π = .ret false := by
  unfold fallbackVerifier
  split
  · rename_i hsz
    have hl : Lvm6.Leaf.isLeaf (π.extract 0 rawBytes) = true := by
      have h7 : 7 < rawBytes := by decide
      have h7π : 7 < π.size := by rw [hsz]; decide
      have h7ex : (π.extract 0 rawBytes).data.getD 7 0 = π.data.getD 7 0 := by
        rw [ByteArray.data_extract, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
        have hs : 7 < (π.data.extract 0 rawBytes).size := by
          rw [Array.size_extract]; change 7 < min rawBytes π.size - 0; omega
        rw [Array.getElem?_eq_getElem hs, Array.getElem?_eq_getElem h7π, Array.getElem_extract]
      unfold Lvm6.Leaf.isLeaf at h ⊢
      rwa [h7ex]
    dsimp only
    rw [Lvm6.Leaf.VS6_isLeaf sh F vk c (π.extract 0 rawBytes) hl]
    cases fallbackAnswerTape π <;> rfl
  · rfl

/-- `VSc6` rejects a version-4 (`Pure-Leaf_16`) proof. -/
theorem VSc6_isLeaf (vk c : Digest) (π : Proof) (h : Lvm6.Leaf.isLeaf π = true) :
    VSc6 vk c π = .ret false := by
  unfold VSc6
  split
  · exact fallbackVerifier_isLeaf _ _ vk c π h
  · rfl

/-- `VLeaf` rejects a version-3 (Shape B) proof. -/
theorem VLeaf_isB (vk c : Digest) (π : Proof) (h : isB π = true) :
    Lvm6.Leaf.VLeaf vk c π = .ret false :=
  Lvm6.Leaf.VLeaf_not_isLeaf vk c π (isLeaf_of_isB h)

/-! ## The 3-format final `S` branch: Shape B (`0x03`), `Pure-Leaf_16` (`0x04`), and `P17` fallback (`0x02`) -/

/-- **The 3-format `S` branch** (`A3b`): version 3 → `VSB`, version 4 → `VLeaf`, otherwise `VSc6`. -/
def VScU4 (VSB : SProg) : SProg :=
  fun vk c π => if isB π then VSB vk c π else if Lvm6.Leaf.isLeaf π then Lvm6.Leaf.VLeaf vk c π else VSc6 vk c π

theorem VScU4_isB (VSB : SProg) (vk c : Digest) (π : Proof) (h : isB π = true) :
    VScU4 VSB vk c π = VSB vk c π := by
  simp only [VScU4, h, ite_true]

theorem VScU4_isLeaf (VSB : SProg) (vk c : Digest) (π : Proof) (h : Lvm6.Leaf.isLeaf π = true) :
    VScU4 VSB vk c π = Lvm6.Leaf.VLeaf vk c π := by
  simp only [VScU4, isB_of_isLeaf h, h, Bool.false_eq_true, ite_false, ite_true]

theorem VScU4_other (VSB : SProg) (vk c : Digest) (π : Proof) (hB : isB π = false)
    (hL : Lvm6.Leaf.isLeaf π = false) :
    VScU4 VSB vk c π = VSc6 vk c π := by
  simp only [VScU4, hB, hL, Bool.false_eq_true, ite_false]

theorem queries_VScU4 (VSB : SProg) (hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm)
    (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VScU4 VSB vk c π).queries H).length ≤ qVlvm := by
  unfold VScU4
  split
  · exact hqB H vk c π
  · split
    · exact Lvm6.Leaf.queries_VLeaf H vk c π
    · exact queries_VSc6 H vk c π

/-- **What the deployed `P17` branch accepts, `VScU4` accepts** (on every trace). -/
theorem VScU4_of_VSc6 (VSB : SProg) (vk c : Digest) (π : Proof) (T : Trace)
    (h : (VSc6 vk c π).runSeq T = some true) : (VScU4 VSB vk c π).runSeq T = some true := by
  cases hB : isB π
  · cases hL : Lvm6.Leaf.isLeaf π
    · rw [VScU4_other VSB vk c π hB hL]; exact h
    · rw [VSc6_isLeaf vk c π hL] at h
      cases T <;> simp [OProg.runSeq] at h
  · rw [VSc6_isB vk c π hB] at h
    cases T <;> simp [OProg.runSeq] at h

/-- **What the `Pure-Leaf_16` branch accepts, `VScU4` accepts** (on every trace). -/
theorem VScU4_of_VLeaf (VSB : SProg) (vk c : Digest) (π : Proof) (T : Trace)
    (h : (Lvm6.Leaf.VLeaf vk c π).runSeq T = some true) : (VScU4 VSB vk c π).runSeq T = some true := by
  cases hL : Lvm6.Leaf.isLeaf π
  · rw [Lvm6.Leaf.VLeaf_not_isLeaf vk c π hL] at h
    cases T <;> simp [OProg.runSeq] at h
  · rw [VScU4_isLeaf VSB vk c π hL]; exact h

/-- **`Vwith` is monotone in its `S` branch**: if every `S`-branch run `VA` accepts, `VB` accepts, then every run
of `Vwith VA` that accepts, `Vwith VB` accepts (the `W` branch's children by induction on the size). -/
theorem Vwith_mono {VA VB : SProg}
    (hAB : ∀ vk c π T, (VA vk c π).runSeq T = some true → (VB vk c π).runSeq T = some true) (vk : Digest) :
    ∀ n (c : Digest) (π : Proof), π.size = n → ∀ T : Trace,
      (Vwith VA vk c π).runSeq T = some true → (Vwith VB vk c π).runSeq T = some true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c π hn T h
    rw [Vwith] at h ⊢
    by_cases hS : isS π = true
    · rw [if_pos hS] at h ⊢; exact hAB vk c π T h
    · rw [if_neg hS] at h ⊢
      rcases hd : RecursionFast.WitnessSending.decodeF π with _ | ⟨xs⟩ | ⟨c₁, c₂, p₁, p₂⟩
      · rw [hd] at h; cases T <;> simp [OProg.runSeq] at h
      · rw [hd] at h; exact h
      · rw [hd] at h
        dsimp only at h ⊢
        by_cases he : RecursionFast.WitnessSending.encodeF (.node c₁ c₂ p₁ p₂) = π
        · rw [dif_pos he] at h ⊢
          cases T with
          | cons _ _ => simp [OProg.runSeq] at h
          | nil =>
            simp only [OProg.runSeq, Option.some.injEq, Bool.and_eq_true, accWith, decide_eq_true_eq] at h ⊢
            obtain ⟨⟨hc, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩⟩, ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩⟩ := h
            have hs := RecursionFast.WitnessSending.size_child_lt c₁ c₂ p₁ p₂
            rw [← RecursionFast.WitnessSending.encodeF_eq, he, hn] at hs
            exact ⟨⟨hc, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, ih _ hs.1 c₁ p₁.π rfl p₁.tr a5⟩⟩,
              ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, ih _ hs.2 c₂ p₂.π rfl p₂.tr b5⟩⟩
        · rw [dif_neg he] at h; cases T <;> simp [OProg.runSeq] at h

/-- **`accV` is monotone (`P17` → `VScU4`)**. -/
theorem accV_mono4_P17 (VSB : SProg) (vk c : Digest) (p : Signed) (h : accV VSc6 vk c p = true) :
    accV (VScU4 VSB) vk c p = true := by
  unfold accV accWith at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Vwith_mono (VScU4_of_VSc6 VSB) vk _ c p.π rfl p.tr h.2⟩

/-- **`accV` is monotone (`Pure-Leaf_16` → `VScU4`)**. -/
theorem accV_mono4_Leaf (VSB : SProg) (vk c : Digest) (p : Signed) (h : accV Lvm6.Leaf.VLeaf vk c p = true) :
    accV (VScU4 VSB) vk c p = true := by
  unfold accV accWith at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Vwith_mono (VScU4_of_VLeaf VSB) vk _ c p.π rfl p.tr h.2⟩

/-- **The relation is monotone (`P17` → `VScU4`)**. -/
theorem Rel_mono4_P17 (VSB : SProg) (vk c : Digest) (w : Wit) (h : Rel (accV VSc6 vk) c w) :
    Rel (accV (VScU4 VSB) vk) c w := by
  cases w with
  | leaf xs => rw [RecursionFast.Rel] at h ⊢; exact h
  | node c₁ c₂ p₁ p₂ =>
    rw [RecursionFast.Rel] at h ⊢
    exact ⟨h.1, accV_mono4_P17 VSB vk c₁ p₁ h.2.1, accV_mono4_P17 VSB vk c₂ p₂ h.2.2⟩

/-- **The relation is monotone (`Pure-Leaf_16` → `VScU4`)**. -/
theorem Rel_mono4_Leaf (VSB : SProg) (vk c : Digest) (w : Wit) (h : Rel (accV Lvm6.Leaf.VLeaf vk) c w) :
    Rel (accV (VScU4 VSB) vk) c w := by
  cases w with
  | leaf xs => rw [RecursionFast.Rel] at h ⊢; exact h
  | node c₁ c₂ p₁ p₂ =>
    rw [RecursionFast.Rel] at h ⊢
    exact ⟨h.1, accV_mono4_Leaf VSB vk c₁ p₁ h.2.1, accV_mono4_Leaf VSB vk c₂ p₂ h.2.2⟩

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
