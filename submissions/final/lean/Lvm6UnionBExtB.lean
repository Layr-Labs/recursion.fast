-- New for H6 (L2, shape B): the version-3 extraction obligation `extB` of `ObligB`, discharged for the final extractor
-- `EXU3 (accV (VScU3 VSB)) DD decG (decBOf frontIRB descBc)` from (i) shape B's certificate's extraction map being
-- `witOfB (hdrView P17B x) (pick6 IDB h)`, (ii) its program following B's operations, (iii) its header check pinning
-- the key, and (iv) the B opening facts on available version-3 logs (pinned history, a tied multiaffine claim, `GWB`)
-- — the parts L1's certificate provides. The length of an accepted shape-B proof (`lenB`, 131,784 bytes) and the
-- header words on the tape are proved here.
import Lvm6XBClose
import Lvm6UnionBCert

/-!
# Version-3 extraction

* `opB_PB` (kernel), **`lenB`**: an accepted `schemeBU` proof of a version-3 header following B's operations has
  `pzB` bytes.
* `Ex_hdrB`, **`hdrTapeB`**: the replayed header's fields are on the tape.
* **`extB_of`**: `extB` for `EXU3 … (decBOf frontIRB descBc)`.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (HdrTape DescOkG pick6)
open Lvm6.XB (EXU3 decBOf frontIRB pzB descBc witOfB preOutB HeapHoldsB tPB)
open scoped NNReal ENNReal

/-- **The byte count of shape B's schedule** is `bodyLenB P17B`. -/
theorem opB_PB : opB (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B))
    (opsOf (levsB P17B) (sched6B P17B)) = bodyLenB P17B := by
  decide +kernel

section Len

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- The shape-B scheme's widths at a statement are `sched6B P17B`'s. -/
theorem rwB (x : List UInt8) (k : ℕ) :
    ((schemeBU Φ vk P₂ ok₂).atS x).rw k = (V.widths (sched6B P17B)).getD k 8 := by
  show max 1 (V.rwOf (sched6B P17B) k) = _
  rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf]

/-- **An accepted shape-B proof has `pzB` bytes**, for a program following B's operations with `tPB` openings. -/
theorem lenB (hFB : ∀ x, isBH x = true → Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) ∧ QLen tPB (P₂ x))
    (c : Digest) (π : RecursionFast.Proof) (L : Log) (hb : isB π = true)
    (hacc : ((schemeBU Φ vk P₂ ok₂).V c π).runLog L = some true) : π.size = pzB := by
  set S := schemeBU Φ vk P₂ ok₂ with hS
  rw [Scheme.runLog_V] at hacc
  rcases hx : S.hdr π with _ | ⟨x, body⟩
  · rw [hx] at hacc; simp at hacc
  · rw [hx] at hacc
    simp only at hacc
    split at hacc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hacc
      obtain ⟨e₀, -, e₁, -, ⟨b, h'⟩, hr, hb'⟩ := hacc
      simp only at hb'
      subst hb'
      have hx' : V.hdr6 (toV P17) π = some (x, body) := hx
      have hxb : isBH x = true := by rw [isBH_of_hdr hx']; exact hb
      obtain ⟨hF, hQ⟩ := hFB x hxb
      have hlen := Len.trun_len (S.atS x) L tPB (P₂ x) (opsOf (levsB P17B) (sched6B P17B))
        (V.widths (sched6B P17B)) e₁.2 [] [] body [] h' hF hQ
        (fun k ↦ by rw [nReads_nil, Nat.zero_add]; exact rwB Φ vk P₂ ok₂ x k) hr
      have hB : body.length = bodyLenB P17B := by rw [hlen]; exact opB_PB
      unfold V.hdr6 at hx'
      split at hx'
      · rename_i hle
        try simp only [Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨-, rfl⟩ := hx'
        rw [List.length_drop, Array.length_toList] at hB
        have hp : piLenOfB P17B = 100720 := piLen_P17B
        have hsz : π.size = π.data.size := rfl
        show π.size = 100720
        unfold piLenOfB at hp
        have h1 : V.hdrLen (toV P17) = 824 := rfl
        have h2 : hdrLen P17B = 824 := rfl
        rw [h1] at hle hB
        omega
      · simp at hx'
    · simp at hacc

/-- The header bytes `schemeBU`'s `Ex` replays are the first 824 bytes of the proof. -/
theorem Ex_hdrB {c : Digest} {π : RecursionFast.Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV P17)) ∧ V.hdrLen (toV P17) ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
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

/-- **The replayed header's fields are on the tape** (shape B's header has `P17`'s layout). -/
theorem hdrTapeB (c : Digest) (π : RecursionFast.Proof) (L : Log) (x : List UInt8) (h : List Ev)
    (hE : (schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17B x) := by
  obtain ⟨rfl, hH⟩ := Ex_hdrB Φ vk P₂ ok₂ hE
  have h136 : 136 ≤ V.hdrLen (toV P17) := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact X.tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact X.tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact X.tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17B (π.data.toList.take (V.hdrLen (toV P17)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact X.tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

end Len

/-! ## `extB` -/

section ExtB

variable (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (P₂ : List UInt8 → VerifierProgram Bool)
  (ok₂ : Digest → List UInt8 → Bool)

/-- **`extB` for the final extractor** (`ObligB`'s last field), from shape B's certificate facts. -/
theorem extB_of (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (decG : XIR)
    (hKext : ∀ c x h, KB.ext c x h = witOfB (hdrView P17B x) (pick6 Whir.IDB h))
    (hFB : ∀ x, isBH x = true → Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) ∧ QLen tPB (P₂ x))
    (hkey : ∀ c x, ok₂ c x = true → (hdrView P17 x).vk = vk)
    (hExt : ∀ L c π x h, isS π = true → isB π = true → L.length ≤ logCap →
      Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1 → ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true →
      (schemeBU (ΦU hB) vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      Whir.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 23 ∧
        (∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h) ∧ Whir.GWB cl h) :
    ∀ L c π, isS π = true → isB π = true → L.length ≤ logCap →
      Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1 → ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true →
      (∃ w, EXU3 (accV (VScU3 VSB)) DD decG (decBOf frontIRB descBc) c π L = some w ∧
          Rel (accV (VScU3 VSB) vk) c w) ∨
        EXU3 (accV (VScU3 VSB)) DD decG (decBOf frontIRB descBc) c π L =
          (scheme3 (ΦU hB) vk P₂ ok₂).Ex (K3 hB VSB P₂ ok₂ vk KB).ext c π L := by
  intro L c π hS hb hl hμ hacc3
  have hFC : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x) :=
    fun x hx => commitsIn_of_follows _ _ (hFB x hx).1 fun _ _ h => h
  have hacc : ((schemeBU (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true := by
    rwa [V3_on (ΦU hB) vk P₂ ok₂ hFC c π hb] at hacc3
  have hlen : π.size = pzB := lenB (ΦU hB) vk P₂ ok₂ hFB c π L hb hacc
  obtain ⟨w, hw, hR⟩ := Scheme.final_law (K3 hB VSB P₂ ok₂ vk KB) L c π hμ hacc3
  have hw' := hw
  rw [X.Ex_map] at hw'
  obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have hp : (schemeBU (ΦU hB) vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (Ex3_on (ΦU hB) vk P₂ ok₂ hFC (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb).symm.trans
      hp3
  have hxb : isBH x = true := by
    rw [(Ex_hdrB (ΦU hB) vk P₂ ok₂ hp).1, isBH_take π _ (by simp only [V.hdrLen]; omega)]; exact hb
  have hK3 : (K3 hB VSB P₂ ok₂ vk KB).ext c x h = witOfB (hdrView P17B x) (pick6 Whir.IDB h) := by
    have e := UB.kcert3_ext (S₀ := schemeU1 (ΦU hB) vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
      (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3 (ΦU hB) vk) (cB := V.capOfL (levsB P17B))
      (oB := V.occL (levsB P17B)) (rB := fun _ => some (V.rwOf (sched6B P17B))) (K1 hB VSB vk) KB c x h
    simp only [hxb, ↓reduceIte] at e
    unfold K3
    rw [e]
    exact hKext c x h
  by_cases hD : W.InDomW c π L
  · right
    obtain ⟨hpin, cl, hma, ht, hgw⟩ := hExt L c π x h hS hb hl hμ hacc3 hp
    obtain ⟨hI, hO, hH⟩ := XB.descendsB (ΦU hB) vk P₂ ok₂ (hFB x hxb).1 (hFB x hxb).2 hp hlen hD
      (Scheme.mu_lt_one hμ).1 hpin hma ht hgw
    rw [hw, XB.extEqB_tape _ DD decG (pick6 Whir.IDB h) (hdrView P17B x) (hdrTapeB (ΦU hB) vk P₂ ok₂ c π L x h hp)
      hS hlen hD hI hO hH, hK3]
  · left
    have hok : (schemeBU (ΦU hB) vk P₂ ok₂).ok c x = true := X.Ex_ok hp
    have hk : X.hdrKey6 π = vk := by
      have hx : x = π.data.toList.take (hdrLen P17) := (Ex_hdrB (ΦU hB) vk P₂ ok₂ hp).1
      rw [X.hdrKey6, ← hx]
      exact hkey c x hok
    rw [XB.EXU3, if_pos hS, if_neg hD, hk]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

end ExtB

/-! ## What remains for L1: `ObligL1` -/

/-- **Shape B's obligations owned by the verifier side** (L1): a program and header check with the key pinned, a
knowledge certificate of `schemeBU` within the deployed bounds whose extraction map is `witOfB (hdrView P17B x)
(pick6 IDB h)`, the program following B's operations, the refinement of `VSB`, and the B opening facts on available
version-3 logs. -/
def ObligL1 (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (vk : Digest) : Prop :=
  ∃ (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk))),
    KB.ε ≤ (K0 hB VSB vk).ε ∧ KB.εB ≤ (K0 hB VSB vk).εB ∧
    (∀ c x h, KB.ext c x h = witOfB (hdrView P17B x) (pick6 Whir.IDB h)) ∧
    (∀ x, isBH x = true → Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) ∧ QLen tPB (P₂ x)) ∧
    (∀ c x, ok₂ c x = true → (hdrView P17 x).vk = vk) ∧
    (∀ L c π, isS π = true → isB π = true → (VSB vk c π).runLog L = some true →
      ((schemeBU (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true) ∧
    (∀ L c π x h, isS π = true → isB π = true → L.length ≤ logCap →
      Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1 → ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true →
      (schemeBU (ΦU hB) vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      Whir.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 23 ∧
        (∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h) ∧ Whir.GWB cl h)

/-- **`ObligB` for the final extractor from L1's obligations.** -/
theorem obligB_of (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (vk : Digest) (decG : XIR)
    (h : ObligL1 hB VSB vk) :
    ObligB hB VSB (EXU3 (accV (VScU3 VSB)) DD decG (decBOf frontIRB descBc)) vk := by
  obtain ⟨P₂, ok₂, KB, h1, h2, hK, hF, hk, hR, hE⟩ := h
  exact ⟨P₂, ok₂, KB, h1, h2, hF, hR, extB_of hB VSB P₂ ok₂ vk KB decG hK hF hk hE⟩

/-- **The final submission (P17 + B) is certified** from L1's obligations: the deployed `P17` descent, the dead
`P17H` branch as deployed, and the shape-B branch `decBOf frontIRB descBc`. -/
theorem certifiedFinal (VSB : SProg) (hBoff : ¬ V.guard6 = true → VSB = W.VSoff)
    (hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm)
    (hO : ∀ (hB : V.staticOk6 V.base6 = true) vk, ObligL1 hB VSB vk) :
    CertificateR XB.declared6B (XB.submissionOfB (VScU3 VSB)
      (EXU3 (accV (VScU3 VSB)) DD (X.decGOf X.frontIRG XG.descG) (decBOf frontIRB descBc))
      (XB.extXU3 DD (X.decGOf X.frontIRG XG.descG) (decBOf frontIRB descBc))) :=
  certifiedU3X VSB hBoff hqB XB.descOkGBc XB.sizeIR_descBc fun hB vk => obligB_of hB VSB vk _ (hO hB vk)


end Lvm6.Cert
