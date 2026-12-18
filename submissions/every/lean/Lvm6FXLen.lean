-- New for P17F (LEAN stream, X): `len6G`, the twin of `Lvm6Len.len6_whirAt` at the final shape `P17H`: an accepted
-- `S` proof of `schemeOf (prog6 Φ) P17H` has `piLen_P17H = 168,024` bytes, for phases that follow `P17H`'s schedule
-- and whose opening opens `tPG i` positions (the final shape's ladder `whirPG` does: `qlen_whirPG`).
import Lvm6Len
import Lvm6UnionDefs

/-!
# `Len` at `P17H`

* `tPG i`: the openings of level `i` at `P17H` (54, 31, 22, 18).
* **`opB_PG`** (kernel): `opB` of `sched6 P17H`'s operations is `bodyLen P17H`.
* **`noOpn_partsG`** (kernel): §6.1–§6.5's operations at `P17H` open no commitment.
* **`qlen_whirPG`**: `whirPG`'s queries open `tPG i` positions; **`qlen_whirAtU_P17H`** for the two-shape opening.
* **`len6G`**: `π.size = 168024` from `PhasesFollow Φ P17H` and the opening's `QLen`; **`len6G_whirAtU`** for phases
  whose opening is `whirAtU`.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Protocol.Compile Lvm.FS
open LeanVM.Parameters LeanVM.Protocol.Whir.Sound Lvm.E2V

/-- The openings of level `i` at `P17H`. -/
def tPG (i : ℕ) : ℕ := (P17H.levs.getD i default).t

/-- **The byte count of the `P17H` schedule** is `bodyLen P17H`. -/
theorem opB_PG : opB (V.capOfL P17H.levs) (V.occL P17H.levs) tPG [] (V.widths (sched6 P17H))
    (opsOf P17H.levs (sched6 P17H)) = bodyLen P17H := by
  decide +kernel

/-- The parts before §6.6 open no commitment at `P17H`. -/
theorem noOpn_partsG : noOpnB (opsOf P17H.levs P17H.commitPart) = true ∧
    noOpnB (opsOf P17H.levs P17H.treePart) = true ∧ noOpnB (opsOf P17H.levs P17H.spongePart) = true ∧
    noOpnB (opsOf P17H.levs (P17H.subT.typed ++ P17H.subT.bus)) = true ∧
    noOpnB (opsOf P17H.levs P17H.ringPart) = true := by
  decide +kernel

namespace Whir

/-- H3: `qlen_ladP_finE` at the final level's index `i` (`finEOfI`). -/
theorem qlen_ladP_finEI {t : ℕ → ℕ} (pl : PLv) (i κ ℓ h kq t' c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t' ≤ (kq + 1) * c)
    (h4 : (finEOfI pl i κ ℓ h kq t' c gq hκ hℓ hℓ' hh hc hch ht).Fv.t = t i) (w : WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (ladP chalE2 (.fin (finEOfI pl i κ ℓ h kq t' c gq hκ hℓ hℓ' hh hc hch ht)) w σ) :=
  QLen.bind' (qlen_of_follows (follows_roundsP 10 ℓ) (noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_readFs (2 ^ κ + ℓ)) (noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (follows_grp gq kq) (noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans h4, fun _ ↦ trivial⟩) fun _ ↦
    qlen_ite (fun _ ↦ qlen_of_follows (follows_sumP 2 _ _ κ [] _) (noOpn_sum κ)) fun _ ↦ trivial

/-- **Each level of `ladG` opens `tPG` positions of its commitment** (`P17H`: levels 0–2 and the final level 3). -/
theorem ladG_t : midG0.L.t = tPG midG0.i ∧ midG1.L.t = tPG midG1.i ∧ midG2.L.t = tPG midG2.i ∧
    finG.Fv.t = tPG 3 := by
  rw [midG0_eq, midG1_eq, midG2_eq, finG_eq]
  decide +kernel

/-- **The final shape's opening opens `tPG i` positions.** -/
theorem qlen_whirPG (cl : (List E2 → E2) × E2) : QLen tPG (whirPG cl) :=
  qlen_ladP_mid midG0 _ ladG_t.1 (fun _ _ ↦ qlen_ladP_mid midG1 _ ladG_t.2.1 (fun _ _ ↦
    qlen_ladP_mid midG2 _ ladG_t.2.2.1 (fun w σ ↦ by
      have h3 := ladG_t.2.2.2
      rw [finG_eq] at h3 ⊢
      exact qlen_ladP_finEI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 w σ) _ _) _ _) _ _

end Whir

/-- The two-shape opening at `P17H` opens `tPG i` positions. -/
theorem qlen_whirAtU_P17H (cl : StackClaim6) : QLen tPG (whirAtU P17H cl) := by
  rw [whirAtU_P17H]
  exact Whir.qlen_whirPG cl

section Prog

variable {Φ : Phases}

/-- **The composed program at `P17H` opens `tPG i` positions.** -/
theorem qlen_prog6G (hF : PhasesFollow Φ P17H) (hW : ∀ cl, QLen tPG (Φ.whir P17H cl)) (vk : Digest)
    (x : List UInt8) : QLen tPG (prog6 Φ P17H vk x) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := noOpn_partsG
  unfold prog6 rest6 batchJ
  exact QLen.bind' (qlen_of_follows hF.commit (noOpn_of _ n1)) fun _ ↦
    QLen.bind' (qlen_of_follows (hF.tree _) (noOpn_of _ n2)) fun _ ↦
    QLen.bind' (qlen_of_follows (hF.sponge _) (noOpn_of _ n3)) fun _ ↦
    QLen.bind' (qlen_of_follows (hF.typed _) (noOpn_of _ n4)) fun _ ↦
    QLen.bind' (QLen.bind' (qlen_of_follows (follows_require _) (noOpn_of [] rfl)) fun _ ↦
      qlen_of_follows (hF.ring _ _) (noOpn_of _ n5)) fun _ ↦ hW _

/-- **`len6G`**: an accepted `S` proof of `schemeOf (prog6 Φ) P17H` has `168,024` bytes, when the phases follow
`P17H`'s schedule and the opening's queries open `tPG i` positions. -/
theorem len6G (hF : PhasesFollow Φ P17H) (hW : ∀ cl, QLen tPG (Φ.whir P17H cl)) :
    ∀ vk c (π : RecursionFast.Proof) L, Lvm.T.isS π = true → ((schemeOf (prog6 Φ) P17H vk).V c π).runLog L = some true →
      π.size = 168024 := by
  intro vk c π L _ hacc
  set S := schemeOf (prog6 Φ) P17H vk with hS
  rw [Scheme.runLog_V] at hacc
  rcases hx : S.hdr π with _ | ⟨x, body⟩
  · rw [hx] at hacc; simp at hacc
  · rw [hx] at hacc
    simp only at hacc
    split at hacc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hacc
      obtain ⟨e₀, -, e₁, -, ⟨b, h'⟩, hr, hb⟩ := hacc
      simp only at hb
      subst hb
      have hlen := Len.trun_len S L tPG (prog6 Φ P17H vk x) (opsOf P17H.levs (sched6 P17H))
        (V.widths (sched6 P17H)) e₁.2 [] [] body [] h' (prog6_sched Φ hF vk x)
        (qlen_prog6G hF hW vk x) (fun k ↦ by rw [nReads_nil, Nat.zero_add]; rfl) hr
      have hB : body.length = bodyLen P17H := by rw [hlen]; exact opB_PG
      have hx' : V.hdr6 (toV P17H) π = some (x, body) := hx
      unfold V.hdr6 at hx'
      split at hx'
      · rename_i hle
        try simp only [Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨-, rfl⟩ := hx'
        rw [List.length_drop, Array.length_toList] at hB
        have hp : piLenOf P17H = 168024 := piLen_P17H
        have hsz : π.size = π.data.size := rfl
        show π.size = 168024
        unfold piLenOf at hp
        have h1 : V.hdrLen (toV P17H) = hdrLen P17H := rfl
        rw [h1] at hle hB
        omega
      · simp at hx'
    · simp at hacc

/-- **`len6G` for phases whose opening is the two-shape `whirAtU`.** -/
theorem len6G_whirAtU (hF : PhasesFollow Φ P17H) (hw : Φ.whir = whirAtU) :
    ∀ vk c (π : RecursionFast.Proof) L, Lvm.T.isS π = true → ((schemeOf (prog6 Φ) P17H vk).V c π).runLog L = some true →
      π.size = 168024 :=
  len6G hF fun cl ↦ by rw [hw]; exact qlen_whirAtU_P17H cl

end Prog

end Lvm6
