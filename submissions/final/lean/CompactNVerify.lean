-- Short-nonce Shape-B verifier (`VSBshort`): rebuild the compact proof from the short one (`expandProof`) and run
-- the compact verifier `VSBcompact` on it.
-- Proves: `VSBshort_off`, `queries_VSBshort`, and `VSBshort_replays` (an accepted short proof of size `pzBN` yields
-- the canonical raw proof that `VSBdeployed` accepts on the same log, agreeing with the short proof on every plain
-- run and, zero-extended, on every short nonce: `ShortMatches`).
import CompactNCodec

set_option autoImplicit false

namespace Lvm6.CompactN

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB

/-- **The deployed short Shape-B verifier**: a proof of exactly `pzBN` bytes, expanded and given to the compact
verifier. -/
def VSBshort : Lvm.T.SProg := fun vk c π =>
  if π.size = pzBN then VSBcompact vk c (expandProof π) else .ret false

/-! ## 1. Guard-off rejection and the query bound -/

theorem VSBshort_off (h : ¬ V.guard6 = true) : VSBshort = W.VSoff := by
  funext vk c π
  have e : ∀ x, VSBcompact vk c x = OProg.ret false := fun x => by rw [VSBcompact_off h]; rfl
  show (if π.size = pzBN then VSBcompact vk c (expandProof π) else OProg.ret false) = OProg.ret false
  rw [e]
  split <;> rfl

theorem queries_VSBshort (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSBshort vk c π).queries H).length ≤ qVlvm := by
  unfold VSBshort
  split
  · exact queries_VSBcompact H vk c _
  · simp [OProg.queries]

/-! ## 2. The short proof against the raw proof -/

/-- The plain runs of the layout: `(raw start, raw stop, short offset)`. -/
def regionsN : List (Nat × Nat × Nat) :=
  rows.filterMap fun r => match r.pc with
    | .plain d n => some (r.raw, r.raw + n, d)
    | .nonce _ _ => none

/-- The short nonces of the layout: `(raw offset, short offset, width)`. -/
def noncesN : List (Nat × Nat × Nat) :=
  rows.filterMap fun r => match r.pc with
    | .nonce a w => some (r.raw, a, w)
    | .plain _ _ => none

/-- **`raw` agrees with the short proof `π`**: on every plain run, and on every short nonce zero-extended to its
word. -/
def ShortMatches (π raw : ByteArray) : Prop :=
  π.size = pzBN ∧ raw.size = XB.pzB ∧
    (∀ r ∈ regionsN, raw.extract r.1 r.2.1 = π.extract r.2.2 (r.2.2 + (r.2.1 - r.1))) ∧
    (∀ n ∈ noncesN, raw.extract n.1 (n.1 + 8) = π.extract n.2.1 (n.2.1 + n.2.2) ++ zeros (8 - n.2.2))

theorem regions_bounds :
    regions.all (fun c => decide (c.2.1 ≤ XB.pzB) && decide (c.1 ≤ c.2.1) &&
      decide (c.2.2 + (c.2.1 - c.1) ≤ frontBytes)) = true := by
  decide

theorem expandProof_front {π : ByteArray} (hπ : π.size = pzBN) :
    (expandProof π).extract 0 frontBytes = expandFront (π.extract 0 frontN) := by
  have hs : (π.extract 0 frontN).size = frontN := by
    rw [ByteArray.size_extract, hπ]; decide
  have := ByteArray.extract_prefix (expandFront (π.extract 0 frontN)) (π.extract frontN pzBN)
  rw [expandFront_size hs] at this
  exact this

/-- **Every row of the layout, read off `raw`**: its bytes are the piece's, read from the short front. -/
theorem row_raw {π raw : ByteArray} (hπ : π.size = pzBN)
    (hM : FrontMatches ((expandProof π).extract 0 frontBytes) raw) {r : Row} (hr : r ∈ rows) :
    raw.extract r.raw (r.raw + r.pc.size) = chunk (π.extract 0 frontN) r.pc := by
  have hs : (π.extract 0 frontN).size = frontN := by
    rw [ByteArray.size_extract, hπ]; decide
  rw [expandProof_front hπ] at hM
  obtain ⟨hfs, hrs, hreg⟩ := hM
  have hin := List.all_eq_true.mp rows_facts.2.2.2.2 r hr
  obtain ⟨c, hc, hcr⟩ := List.any_eq_true.mp hin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcr
  have hb := List.all_eq_true.mp regions_bounds c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨b1, b2⟩, b3⟩ := hb
  have heq := hreg c hc
  have hL := Lvm6.CompactB.ByteArray.extract_extract raw c.1 (r.raw - c.1) c.2.1 r.pc.size (by omega) (by rw [hrs]; exact b1)
  have hR := Lvm6.CompactB.ByteArray.extract_extract (expandFront (π.extract 0 frontN)) c.2.2 (r.raw - c.1)
    (c.2.2 + (c.2.1 - c.1)) r.pc.size (by omega) (by rw [hfs]; exact b3)
  rw [heq, hR] at hL
  have e1 : c.1 + (r.raw - c.1) = r.raw := by omega
  rw [e1, ← h3] at hL
  rw [← hL]
  exact expand_row hs hr

/-- **The short proof matches the raw proof** its expansion matches. -/
theorem shortMatches_of_front {π raw : ByteArray} (hπ : π.size = pzBN)
    (hM : FrontMatches ((expandProof π).extract 0 frontBytes) raw) : ShortMatches π raw := by
  have hfN : frontN ≤ π.size := by rw [hπ]; decide
  refine ⟨hπ, hM.2.1, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hx
    have hok := List.all_eq_true.mp rows_facts.2.2.2.1 r hr
    have h := row_raw hπ hM hr
    cases hp : r.pc with
    | nonce a w => rw [hp] at he; cases he
    | plain d n =>
      rw [hp] at he h hok
      cases he
      simp only [Piece.ok, decide_eq_true_eq] at hok
      simp only [Piece.size, chunk] at h
      have hx := Lvm6.CompactB.ByteArray.extract_extract π 0 d frontN n (by simp only [frontN]; omega) hfN
      simp only [Nat.zero_add] at hx
      show raw.extract r.raw (r.raw + n) = π.extract d (d + (r.raw + n - r.raw))
      rw [h, hx]
      congr 1
      omega
  · obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hx
    have hok := List.all_eq_true.mp rows_facts.2.2.2.1 r hr
    have h := row_raw hπ hM hr
    cases hp : r.pc with
    | plain d n => rw [hp] at he; cases he
    | nonce a w =>
      rw [hp] at he h hok
      cases he
      simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [Piece.size, chunk] at h
      have hx := Lvm6.CompactB.ByteArray.extract_extract π 0 a frontN w (by omega) hfN
      simp only [Nat.zero_add] at hx
      show raw.extract r.raw (r.raw + 8) = π.extract a (a + w) ++ zeros (8 - w)
      rw [h, hx]

/-! ## 3. Replay theorem -/

/-- **Main replay theorem for `VSBshort`**: every proof accepted by `VSBshort` on log `L` has exact size `pzBN`
and yields a canonical unpacked `raw` proof of size `pzB` that it matches (`ShortMatches`) and that `VSBdeployed`
accepts on the same log `L`. -/
theorem VSBshort_replays (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (VSBshort vk c π).runLog L = some true) :
    π.size = pzBN ∧
      ∃ raw : Proof,
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        ShortMatches π raw ∧
        (V.VSBdeployed vk c raw).runLog L = some true := by
  unfold VSBshort at hacc
  split at hacc
  · rename_i hsz
    obtain ⟨-, raw, hS, hB, hrs, hFM, hdep⟩ := VSBcompact_replays L vk c (expandProof π) hacc
    exact ⟨hsz, raw, hS, hB, hrs, shortMatches_of_front hsz hFM, hdep⟩
  · simp [OProg.runLog] at hacc

end Lvm6.CompactN
