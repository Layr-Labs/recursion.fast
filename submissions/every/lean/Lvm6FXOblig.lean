-- New for P17F (LEAN stream, X): the union extractor in the shapes the two-shape certificate consumes
-- (`Lvm6UnionSnd.certifiedU_of`): `ExtObligG` for `EXU (accV VScU) DD (decGOf frontIRG descG)` from the final shape's
-- descent obligations, and the certificate of the union submission modulo the descent's heap fact.
import Lvm6UnionSnd
import Lvm6FXFront

/-!
# The union extractor's obligations, as the certificate reads them

* **`len6G_ok`**: `len6G` for `schemeOf (prog6 Φ) P17H` with any header check `ok` (so for `schemeGM`, whose `ok` is the
  final magic's); **`lenGM`**: `ExtObligG.len` at `pzG`.
* **`Ex_hdrOk`**, **`hdrTapeOk`**: the replayed header's fields are on the tape, for any header check.
* **`ExtSpec6G_eq`**: `ExtSpec6G = ExtSpec6` (`hdrView` reads only `phiVars`, which `P17H` keeps).
* **`DescendsG descG`**: the final shape's heap fact (the twin of `descendsD`), the one open obligation.
* **`extObligG_of`**: `ExtObligG hB pzG (EXU (accV VScU) DD (decGOf frontIRG descG))` from `DescendsG descG`.
* **`certifiedUX`**: `CertificateR declared6 (submissionOf VScU EXU extXU)` from `DescOkG descG`,
  `sizeIR descG ≤ 287,715` and `DescendsG descG`.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 ExtSpec6G pick6 EX6D EXU extXU decGOf frontIRG preOutG pzG HeapHolds DescOkG HdrTape)
open scoped NNReal ENNReal

/-! ## Length, for any header check -/

/-- **`len6G` for any header check**: an accepted `S` proof of `schemeOf (prog6 Φ) P17H` with its `ok` replaced has
`168,024` bytes. -/
theorem len6G_ok {Φ : Phases} (hF : PhasesFollow Φ P17H) (hW : ∀ cl, QLen tPG (Φ.whir P17H cl))
    (ok' : Digest → List UInt8 → Bool) :
    ∀ vk c (π : RecursionFast.Proof) L, isS π = true →
      (({ schemeOf (prog6 Φ) P17H vk with ok := ok' } : Scheme).V c π).runLog L = some true → π.size = 168024 := by
  intro vk c π L _ hacc
  set S : Scheme := { schemeOf (prog6 Φ) P17H vk with ok := ok' } with hS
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

/-- **`ExtObligG.len`**: the final magic's scheme at the certificate's phases accepts only `pzG`-byte proofs. -/
theorem lenGM (hB : V.staticOk6 V.base6 = true) :
    ∀ vk L c π, isS π = true → ((schemeGM (prog6 (ΦU hB)) vk).V c π).runLog L = some true → π.size = pzG :=
  fun vk L c π hS h => len6G_ok (V.phasesFollowWU _) (fun cl => qlen_whirAtU_P17H cl) _ vk c π L hS h

/-! ## The header on the tape, for any header check -/

/-- The header bytes `Ex` replays are the first `hdrLen` bytes of the proof (any shape, any header check). -/
theorem Ex_hdrOk {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape} {vk : Digest}
    (ok' : Digest → List UInt8 → Bool) {c : Digest} {π : RecursionFast.Proof} {L : Log} {x : List UInt8}
    {h : List Ev}
    (hE : ({ schemeOf prog sh vk with ok := ok' } : Scheme).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV sh)) ∧ V.hdrLen (toV sh) ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : ({ schemeOf prog sh vk with ok := ok' } : Scheme).hdr π = V.hdr6 (toV sh) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV sh) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    refine ⟨?_, hs⟩
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-- **The replayed header's fields are on the tape** (any shape, any header check). -/
theorem hdrTapeOk {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape} {vk : Digest}
    (ok' : Digest → List UInt8 → Bool) (c : Digest) (π : RecursionFast.Proof) (L : Log) (x : List UInt8)
    (h : List Ev)
    (hE : ({ schemeOf prog sh vk with ok := ok' } : Scheme).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView sh x) := by
  obtain ⟨rfl, hH⟩ := Ex_hdrOk ok' hE
  have h136 : 136 ≤ V.hdrLen (toV sh) := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact X.tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact X.tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact X.tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView sh (π.data.toList.take (V.hdrLen (toV sh)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact X.tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

/-- `ExtSpec6G` is `ExtSpec6`: `hdrView` reads only `phiVars`, which `P17H` keeps from `P17`. -/
theorem ExtSpec6G_eq : ExtSpec6G = ExtSpec6 := rfl

/-! ## The obligations -/

/-- **The final shape's heap fact** (the twin of `descendsD`, open): on a final-magic replay of a `pzG`-byte `S` proof
on the domain, with no `Bad` and the good-history fact `ExtU` at `P17H`, the state before the output holds the
pinned stack of `Whir.IDG`. -/
def DescendsG (hB : V.staticOk6 V.base6 = true) (descG : XIR) : Prop :=
  ∀ vk c π L x h, isS π = true → π.size = pzG → W.InDomW c π L → ¬ Bad L →
    (schemeGM (prog6 (ΦU hB)) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
    ExtU Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) Whir.GWDcU x h →
    Inv (preOutG frontIRG descG (extractorInput c π L)).M ∧ (preOutG frontIRG descG (extractorInput c π L)).o = #[] ∧
      HeapHolds (preOutG frontIRG descG (extractorInput c π L)).M (pick6 Whir.IDG h)

/-- **`ExtObligG` for the union extractor** from the final shape's heap fact. -/
theorem extObligG_of (hB : V.staticOk6 V.base6 = true) {descG : XIR} (hD : DescendsG hB descG) :
    ExtObligG hB pzG (EXU (accV VScU) DD (decGOf frontIRG descG)) where
  len := lenGM hB
  dom vk c π L x h hS hl hDom hBad hE hU := by
    obtain ⟨hI, hO, hH⟩ := hD vk c π L x h hS hl hDom hBad hE hU
    exact X.extEqG_tape _ _ _ h (hdrTapeOk _ c π L x h hE) hS hl hDom hI hO hH
  out c π L hS _ hDom := by rw [EXU, if_pos hS, if_neg hDom]

/-- **The `P17` side of the union extractor** at the certificate's `DD`. -/
theorem hEA_U (decG : XIR) : ∀ c π L, π.size = X.pz6 → EXU (accV VScU) DD decG c π L = EX6D (accV VScU) DD c π L :=
  fun _ _ _ hs => X.EXU_P17 _ _ _ hs

/-- **The union submission is certified** given the final shape's descent: its structural obligations `DescOkG`, at
most `287,715` statements, and its heap fact `DescendsG` (at every guard witness), and the certificate's message
format. -/
theorem certifiedUX {descG : XIR} (hG : DescOkG descG) (hsz : sizeIR descG ≤ 287715)
    (hD : ∀ hB : V.staticOk6 V.base6 = true, DescendsG hB descG)
    (hF : ∀ (hB : V.staticOk6 V.base6 = true) vk, Nonempty (Scheme.Fmt (KU hB vk))) :
    CertificateR declared6 (submissionOf VScU (EXU (accV VScU) DD (decGOf frontIRG descG))
      (extXU DD (decGOf frontIRG descG))) :=
  certifiedU_of pzG (X.computesUG _ X.descOk6_FDep hG) (X.sizeUG hsz) (X.wBranchU _ _ _) (hEA_U _)
    (fun hB => extObligG_of hB (hD hB)) hF

end Lvm6.Cert
