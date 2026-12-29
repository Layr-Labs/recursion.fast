-- New for every H(0) (Δ6 R-C, proofs): the deployed H(0) bridge (`Stmt.fastVerifierH_on`, `Stmt.deployedBridgeH`;
-- ← `fastVerifier_on`) and `Stmt.expanded_acceptsH` (← `expanded_accepts`, `SmallCapsCertLogic`): the decoder at a
-- layout replays its raw proof on the same log (compact branch through `RestoredAt` at a layout with `Layout.rawOk`
-- and the slow decoder `verifyWithL`, ← `SmallCapsRestore`/`SmallCapsTransportLog`; fallback `fallback_replaysL`).
-- One module for the five former parts (bridge, restore, transport, fast, expanded) to save files.
-- Δ6 swap: the leader modules named here as sources (`SmallCapsCertLogic`) were removed in the swap.
import SmallCapsCertH
import Lvm6VM2FH
import SmallCapsTransportLog
import SmallCapsChildAccH


/-!
# The deployed H(0) bridge (Δ6 R-C)

* **`fastVerifierH_on_proof : Stmt.fastVerifierH_on`**: behind `guard6H`, the template `fastVerifierAt` at the H(0)
  slots is the decoder `runSmallCapsFastL layoutH` over `toVH P17H` deciding by `FBH` at the guard's instance, and
  `FBH` there is `F6H` at `inst6H base6H` (`fastDecisionH_eq`), which is `layeredVSH`'s decision.
* **`deployedBridgeH_proof : Stmt.deployedBridgeH`**: with the wrapper lemmas `VwithS_eq`, `VwithT_eq`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6 Lvm6.V

/-- **R-C, `Stmt.fastVerifierH_on` holds.** -/
theorem fastVerifierH_on_proof : Stmt.fastVerifierH_on := fun h ↦ by
  have hG : guard6HG base6H = true := h
  have hi : inst6FG guard6HG guard6HG_ok base6H hG = inst6FH base6H (guard6H_ok h) := by
    unfold inst6FG inst6FH inst6FOf inst6H inst6Of
    rfl
  funext vk c p
  rw [fastVerifierH_at]
  unfold fastVerifierAt layeredVSH
  rw [dite_eq_left hG, hi, fastDecisionH_eq h vk]
  rfl

/-- **R-C, `Stmt.deployedBridgeH` holds.** -/
theorem deployedBridgeH_proof : Stmt.deployedBridgeH := fun h ↦ by
  rw [VTw.VwithS_eq, VTw.VwithT_eq, fastVerifierH_on_proof h]

end Multiproof.SmallCaps


/-!
# `RestoredAt` at a layout

* **`Layout.rawOk y`**: the frames' raw starts `sᵢ` and the opening sizes `bᵢ` are three spans in order within the
  raw proof, and `y`'s frames, regions, weave offsets, opening sizes and front size are `spansLayout`'s of them
  (`rawOk_spec`). Checked at `layoutH` and `layoutP17` (`rawOk_H`, `rawOk_P17`); `rawOk_neg` a rejection.
* **`restoredAt_size`**, **`restoredAt_region`**, **`field_restoredAt`**, **`payload_restoredAt`**: the leader's
  `restored_size`, `field_restored_at`, `field_restored`, `payload_restored` at a layout with `rawOk`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast

/-- **A layout's raw part is the one its spans give**: with `sᵢ` the frames' raw starts and `bᵢ` the opening sizes,
the spans are in order within the raw proof, and the frames, regions, weave offsets `(s₀, g₂, g₃)`, opening sizes and
front size are `spansLayout`'s of the three spans (`g₂ = s₀ + (s₁ − s₀ − b₀)`, `g₃ = g₂ + (s₂ − s₁ − b₁)`). -/
def Layout.rawOk (y : Layout) : Bool :=
  let s0 := (y.frames.getD 0 default).start
  let s1 := (y.frames.getD 1 default).start
  let s2 := (y.frames.getD 2 default).start
  let b0 := y.opens.getD 0 0
  let b1 := y.opens.getD 1 0
  let b2 := y.opens.getD 2 0
  let g2 := s0 + (s1 - (s0 + b0))
  let g3 := g2 + (s2 - (s1 + b1))
  decide (s0 + b0 ≤ s1 ∧ s1 + b1 ≤ s2 ∧ s2 + b2 ≤ y.rawBytes) &&
    decide (y.frames = #[⟨s0, s0, b0, 0⟩, ⟨g2 - s0, s1, b1, s0⟩, ⟨g3 - g2, s2, b2, g2⟩]) &&
    decide (y.regions = [(0, s0, 0), (s0 + b0, s1, s0), (s1 + b1, s2, g2), (s2 + b2, y.rawBytes, g3)]) &&
    decide (y.weave = (s0, g2, g3)) && decide (y.opens = [b0, b1, b2]) &&
    decide (y.frontBytes = g3 + (y.rawBytes - (s2 + b2)))

/-- **The H(0) layout's raw part is its spans'.** -/
theorem rawOk_H : layoutH.rawOk = true := by decide +kernel

/-- **Control: the leader's layout's raw part is its spans'.** -/
theorem rawOk_P17 : layoutP17.rawOk = true := by decide +kernel

/-- **Control: a layout whose front size is not its spans' is rejected.** -/
theorem rawOk_neg : ({ layoutH with frontBytes := layoutH.frontBytes + 8 } : Layout).rawOk = false := by
  decide +kernel

/-- **What `rawOk` says**, with `g₂ g₃` the second and third weave offsets. -/
theorem rawOk_spec {y : Layout} (h : y.rawOk = true) : ∃ s0 b0 s1 b1 s2 b2 g2 g3 : Nat,
    g2 = s0 + (s1 - (s0 + b0)) ∧ g3 = g2 + (s2 - (s1 + b1)) ∧
    s0 + b0 ≤ s1 ∧ s1 + b1 ≤ s2 ∧ s2 + b2 ≤ y.rawBytes ∧
    y.frames = #[⟨s0, s0, b0, 0⟩, ⟨g2 - s0, s1, b1, s0⟩, ⟨g3 - g2, s2, b2, g2⟩] ∧
    y.regions = [(0, s0, 0), (s0 + b0, s1, s0), (s1 + b1, s2, g2), (s2 + b2, y.rawBytes, g3)] ∧
    y.weave = (s0, g2, g3) ∧ y.opens = [b0, b1, b2] ∧ y.frontBytes = g3 + (y.rawBytes - (s2 + b2)) := by
  simp only [Layout.rawOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨o1, o2, o3⟩, hf⟩, hr⟩, hw⟩, ho⟩, hb⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, o1, o2, o3, hf, hr, hw, ho, hb⟩

/-- An extract inside the middle piece of `head ++ piece ++ tail`. -/
theorem extract_piece (head piece tail : ByteArray) {off len : Nat} (lo : head.size ≤ off)
    (hi : off + len ≤ head.size + piece.size) :
    (head ++ piece ++ tail).extract off (off + len) = piece.extract (off - head.size) (off - head.size + len) := by
  have h := extract_middle head piece tail (off - head.size) len (by omega)
  rwa [show head.size + (off - head.size) = off by omega] at h

/-- An extract of a front slice is a front extract. -/
theorem extract_slice (front : ByteArray) {i j x len : Nat} (h : x + len ≤ j - i) (hj : i ≤ j) :
    (front.extract i j).extract x (x + len) = front.extract (i + x) (i + x + len) := by
  rw [ByteArray.extract_extract, Nat.min_eq_left (by omega), Nat.add_assoc]

/-- **A restored proof's pieces at a layout with `rawOk`**: three openings of the opening sizes, and the raw
proof the front's four slices with the openings between them. -/
theorem restoredAt_contents {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (hr : RestoredAt y front raw opened) : ∃ (s0 b0 s1 b1 s2 b2 g2 g3 : Nat) (a b c : ByteArray),
    g2 = s0 + (s1 - (s0 + b0)) ∧ g3 = g2 + (s2 - (s1 + b1)) ∧
    s0 + b0 ≤ s1 ∧ s1 + b1 ≤ s2 ∧ s2 + b2 ≤ y.rawBytes ∧
    y.frames = #[⟨s0, s0, b0, 0⟩, ⟨g2 - s0, s1, b1, s0⟩, ⟨g3 - g2, s2, b2, g2⟩] ∧
    y.regions = [(0, s0, 0), (s0 + b0, s1, s0), (s1 + b1, s2, g2), (s2 + b2, y.rawBytes, g3)] ∧
    front.size = g3 + (y.rawBytes - (s2 + b2)) ∧ opened = [a, b, c] ∧ a.size = b0 ∧ b.size = b1 ∧ c.size = b2 ∧
    raw = front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ b ++ front.extract g2 g3 ++ c ++
      front.extract g3 (g3 + (y.rawBytes - (s2 + b2))) := by
  obtain ⟨s0, b0, s1, b1, s2, b2, g2, g3, e2, e3, o1, o2, o3, hf, hrg, hw, ho, hb⟩ := rawOk_spec hy
  obtain ⟨hsize, hsizes, hraw⟩ := hr
  rw [ho] at hsizes
  rcases opened with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals simp at hsizes
  refine ⟨s0, b0, s1, b1, s2, b2, g2, g3, a, b, c, e2, e3, o1, o2, o3, hf, hrg, hsize.trans hb, rfl,
    hsizes.1, hsizes.2.1, hsizes.2.2, ?_⟩
  rw [hraw, weaveAt, hw, hb]
  rfl

/-- **A restored proof at a layout with `rawOk` has the layout's raw size** (`restored_size`). -/
theorem restoredAt_size {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (hr : RestoredAt y front raw opened) : raw.size = y.rawBytes := by
  obtain ⟨s0, b0, s1, b1, s2, b2, g2, g3, a, b, c, e2, e3, o1, o2, o3, -, -, hs, -, ha, hb, hc, rfl⟩ :=
    restoredAt_contents hy hr
  simp only [ByteArray.size_append, ByteArray.size_extract, hs, ha, hb, hc]
  omega

/-- **A raw field inside a region is the front's bytes at the region's front offset** (`field_restored_at`). -/
theorem restoredAt_region {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (hr : RestoredAt y front raw opened) {start stop dest off len : Nat} (mem : (start, stop, dest) ∈ y.regions)
    (lo : start ≤ off) (hi : off + len ≤ stop) :
    raw.extract off (off + len) = front.extract (dest + off - start) (dest + off - start + len) ∧
      stop ≤ raw.size := by
  have hsize := restoredAt_size hy hr
  obtain ⟨s0, b0, s1, b1, s2, b2, g2, g3, a, b, c, e2, e3, o1, o2, o3, -, hrg, hs, -, ha, hb, hc, hraw⟩ :=
    restoredAt_contents hy hr
  set F := g3 + (y.rawBytes - (s2 + b2)) with hF
  rw [hrg] at mem
  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at mem
  have sz : ∀ i j, j ≤ F → (front.extract i j).size = j - i := fun i j hj => by
    rw [ByteArray.size_extract, hs, Nat.min_eq_left hj]
  rcases mem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> subst start stop dest
  · have e : raw = ByteArray.empty ++ front.extract 0 s0 ++ (a ++ front.extract s0 g2 ++ b ++
        front.extract g2 g3 ++ c ++ front.extract g3 F) := by
      rw [hraw]; simp only [ByteArray.append_assoc, ByteArray.empty_append]
    refine ⟨?_, by omega⟩
    rw [e, extract_piece _ _ _ (by simp) (by simp only [ByteArray.size_empty, sz 0 s0 (by omega)]; omega),
      extract_slice _ (by simp only [ByteArray.size_empty]; omega) (by omega)]
    simp
  · have e : raw = front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ (b ++ front.extract g2 g3 ++ c ++
        front.extract g3 F) := by
      rw [hraw]; simp only [ByteArray.append_assoc]
    have hd : (front.extract 0 s0 ++ a).size = s0 + b0 := by
      rw [ByteArray.size_append, sz 0 s0 (by omega), ha]; omega
    refine ⟨?_, by omega⟩
    rw [e, extract_piece _ _ _ (by omega) (by rw [sz s0 g2 (by omega)]; omega), hd,
      extract_slice _ (by omega) (by omega)]
    congr 1 <;> omega
  · have e : raw = front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ b ++ front.extract g2 g3 ++ (c ++
        front.extract g3 F) := by
      rw [hraw]; simp only [ByteArray.append_assoc]
    have hd : (front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ b).size = s1 + b1 := by
      simp only [ByteArray.size_append, sz 0 s0 (by omega), sz s0 g2 (by omega), ha, hb]; omega
    refine ⟨?_, by omega⟩
    rw [e, extract_piece _ _ _ (by omega) (by rw [sz g2 g3 (by omega)]; omega), hd,
      extract_slice _ (by omega) (by omega)]
    congr 1 <;> omega
  · have e : raw = front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ b ++ front.extract g2 g3 ++ c ++
        front.extract g3 F ++ ByteArray.empty := by
      rw [hraw, ByteArray.append_empty]
    have hd : (front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ b ++ front.extract g2 g3 ++ c).size =
        s2 + b2 := by
      simp only [ByteArray.size_append, sz 0 s0 (by omega), sz s0 g2 (by omega), sz g2 g3 (by omega), ha, hb,
        hc]; omega
    refine ⟨?_, by omega⟩
    rw [e, extract_piece _ _ _ (by omega) (by rw [sz g3 F le_rfl]; omega), hd,
      extract_slice _ (by omega) (by omega)]
    congr 1 <;> omega

/-- **A field `readFieldL` reads from a restored front is the raw proof's bytes there** (`field_restored`). -/
theorem field_restoredAt {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (hr : RestoredAt y front raw opened) {off len : Nat} {bytes : ByteArray}
    (h : readFieldL y front off len = some bytes) :
    bytes = raw.extract off (off + len) ∧ off + len ≤ raw.size := by
  unfold readFieldL at h
  cases hf : y.regions.find? (fun (start, stop, _) => start ≤ off && off + len ≤ stop) with
  | none => rw [hf] at h; cases h
  | some region =>
    obtain ⟨start, stop, dest⟩ := region
    rw [hf] at h
    have inList := List.mem_of_find?_eq_some hf
    have bounds := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    obtain ⟨eq, fit⟩ := restoredAt_region hy hr inList bounds.1 bounds.2
    change (if dest + off - start + len ≤ front.size then
      some (front.extract (dest + off - start) (dest + off - start + len)) else none) = _ at h
    split at h
    · cases h
      exact ⟨eq.symm, by omega⟩
    · cases h

/-- **A restored opening is the raw proof's bytes at its frame** (`payload_restored`). -/
theorem payload_restoredAt {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (hr : RestoredAt y front raw opened) (i : Nat) {f : Frame} (hf : y.frames[i]? = some f)
    {out : ByteArray} (ho : opened[i]? = some out) :
    raw.extract f.start (f.start + out.size) = out ∧ f.start + out.size ≤ raw.size := by
  have hsize := restoredAt_size hy hr
  obtain ⟨s0, b0, s1, b1, s2, b2, g2, g3, a, b, c, e2, e3, o1, o2, o3, hfr, -, hs, rfl, ha, hb, hc, hraw⟩ :=
    restoredAt_contents hy hr
  set F := g3 + (y.rawBytes - (s2 + b2)) with hF
  have sz : ∀ i j, j ≤ F → (front.extract i j).size = j - i := fun i j hj => by
    rw [ByteArray.size_extract, hs, Nat.min_eq_left hj]
  rw [hfr] at hf
  rcases i with _ | _ | _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
    change some (⟨s0, s0, b0, 0⟩ : Frame) = some f at hf
    cases hf
    subst ho
    dsimp only
    have e : raw = ByteArray.empty ++ front.extract 0 s0 ++ a ++ (front.extract s0 g2 ++ b ++
        front.extract g2 g3 ++ c ++ front.extract g3 F) := by
      rw [hraw]; simp only [ByteArray.append_assoc, ByteArray.empty_append]
    refine ⟨?_, by simp only [ha]; omega⟩
    rw [e, extract_piece _ _ _ (by simp [sz 0 s0 (by omega)]) (by simp [sz 0 s0 (by omega)])]
    simp [sz 0 s0 (by omega), ByteArray.extract_zero_size]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ho
    change some (⟨g2 - s0, s1, b1, s0⟩ : Frame) = some f at hf
    cases hf
    subst ho
    dsimp only
    have e : raw = front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ b ++ (front.extract g2 g3 ++ c ++
        front.extract g3 F) := by
      rw [hraw]; simp only [ByteArray.append_assoc]
    have hd : (front.extract 0 s0 ++ a ++ front.extract s0 g2).size = s1 := by
      simp only [ByteArray.size_append, sz 0 s0 (by omega), sz s0 g2 (by omega), ha]; omega
    refine ⟨?_, by simp only [hb]; omega⟩
    rw [e, extract_piece _ _ _ (by rw [hd]) (by rw [hd]), hd]
    simp [ByteArray.extract_zero_size]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ho
    change some (⟨g3 - g2, s2, b2, g2⟩ : Frame) = some f at hf
    cases hf
    subst ho
    dsimp only
    have e : raw = front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ b ++ front.extract g2 g3 ++ c ++
        front.extract g3 F := hraw
    have hd : (front.extract 0 s0 ++ a ++ front.extract s0 g2 ++ b ++ front.extract g2 g3).size = s2 := by
      simp only [ByteArray.size_append, sz 0 s0 (by omega), sz s0 g2 (by omega), sz g2 g3 (by omega), ha, hb]
      omega
    refine ⟨?_, by simp only [hc]; omega⟩
    rw [e, extract_piece _ _ _ (by rw [hd]) (by rw [hd]), hd]
    simp [ByteArray.extract_zero_size]
  · simp at ho

end Multiproof.SmallCaps


/-!
# The compact branch at a layout (Δ6 R-C)

The leader's chain `verifyCompactFast_eq`, `verifyCompact_replays`, `verifyWith_restored` at a layout `y` with
`Layout.rawOk` and a header within the first region (`hdrLen shape ≤ y.weave.1`):

* **`primitivesL y`**, **`finishL y`**, **`verifyWithL y`**: the leader's slow `primitives`, `finish`, `verifyWith`
  at `y`'s frames, regions, cap reader, final-coefficient offset, opening sizes and weave (proof helpers: the
  deployed decoder is the fast `verifyWithFastL`).
* **`verifyWithL_restored`**, **`verifyWithL_replays`**: a slow run returning `(raw, opened)` restores `raw` from the
  front and the openings (`RestoredAt y`), and `VS6` accepts `raw` on the same log.
* **`verifyWithFastL_eq`**: for a value-extensional decision, the fast decoder is the slow one's success bit.
* **`verifyCompactFastL_restored`**: a proof the fast compact decoder accepts on a log has a front, a raw proof and
  openings with `RestoredAt y`, and `VS6` accepts the raw proof on the same log.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V
open RecursionFast.Multiproof

/-! ## The slow decoder at a layout -/

/-- **`primitives` at `y`** (proof helper): the slow driver's primitives reading the front through `y`'s regions,
opening at `y`'s frames, checking caps with `capHitL y` and recovering tails with `rowTailOfL y`; it keeps every
opening's bytes. -/
def primitivesL (y : Layout) (front : ByteArray) (levs : List Lev) : Prims Step where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun width s k =>
    let old := s.cursor
    match readFieldL y front old.off width with
    | none => .ret none
    | some bytes =>
      let cursor := {old with
        off := old.off + width
        nr := old.nr + 1
        buf := old.buf ++ bytes
        acc := .rd old.off width :: old.acc}
      k {s with cursor := cursor}
  draw := fun chk upd s k =>
    let old := s.cursor
    if 32 + old.buf.size ≤ queryCap then
      .query (digestBytes old.st ++ old.buf) fun a =>
        let value := answerBits a
        if chk value then
          let cursor := {old with
            st := a
            buf := ByteArray.empty
            ps := upd old.ps value
            acc := .draw a :: old.acc}
          k {s with cursor := cursor}
        else .ret none
    else .ret none
  cap := fun ht w s k =>
    let old := s.cursor
    let size := 32 * 2 ^ capOfL levs ht w
    match readFieldL y front old.off size with
    | none => .ret none
    | some bytes =>
      let cursor := {old with
        off := old.off + size
        buf := old.buf ++ bytes
        caps := old.caps ++ [(old.off, ht, w)]
        acc := .cap ht w :: old.acc}
      k {s with cursor := cursor}
  reset := fun s k => k {s with cursor := {s.cursor with ps := []}}
  opn := fun i s k =>
    let old := s.cursor
    match old.caps[i]?, y.frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      let zeros := 0
      if s.openings.size ≠ i ∨ old.off ≠ f.start ∨ old.ps.length > 128 ∨ path > 23 then .ret none
      else
        let tail := rowTailOfL y front old.acc i
        let p := openCompressed path zeros tail.bytes lb tail.fill old.ps s.read
        p.bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitL y front co ht lv o.position o.current) then
              let output := encodeOpenings opened
              if output.size ≠ f.bytes ∨ output.size ≠ old.ps.length * record then .ret none else
                let os := (List.range old.ps.length).map fun row => old.off + row * record
                let updated := {old with off := old.off + output.size, acc := .rows i old.ps wd oc lb os :: old.acc}
                k { cursor := updated, read := next, openings := s.openings.push output }
            else .ret none
    | _, _ => .ret none

/-- **`finish` at `y`** (proof helper): the openings have `y.opens`' sizes, the walk ends at `y.rawBytes`, and the
decision accepts the woven raw proof (`weaveAt y`); returns it with the openings. -/
def finishL (y : Layout) (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) :
    OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ y.opens ∨ s.cursor.off ≠ y.rawBytes then .ret none else
    let full := weaveAt y front s.openings
    .ret (if F full s.cursor.acc then some (full, s.openings.toList) else none)

/-- **`verifyWith` at `y`** (proof helper): the slow compact decoder at `y` from an expanded front and the payload. -/
def verifyWithL (y : Layout) (shape : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg (Option Decoded) :=
  if front.size = y.frontBytes then
    let header := front.extract 0 (hdrLen shape)
    if hdrOkWith leafStmtF nodeStmtF shape.nStar vk c header && decide (32 + hdrLen shape ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (digestBytes a₀ ++ header) fun st =>
          let cursor : NS := ⟨hdrLen shape, ByteArray.empty, st, [], [], [], 0⟩
          let initial : Driver := ⟨cursor, ⟨payload, 0, none⟩, #[]⟩
          (primitivesL y front shape.levs).walk shape.levs shape.sched initial (finishL y front F)
    else .ret none
  else .ret none

/-! ## The slow decoder restores and replays -/

/-- `walk_forwards` at `y`. -/
theorem walk_forwardsL (y : Layout) (front : Proof) (levs : List Lev) (actions : List Lvm6.V.Item) :
    Forwards ((primitivesL y front levs).walk levs actions) := by
  let P := primitivesL y front levs
  refine Schedule.walk P P levs (fun a _ => Forwards a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro s k log out h
    exact ⟨s, h⟩
  · intro a b _ _ ha hb s k log out h
    obtain ⟨s', tail⟩ := ha _ _ _ _ h
    exact hb _ _ _ _ tail
  · intro w s k log out h
    simp only [P, primitivesL] at h
    split at h
    · simp [OProg.runLog] at h
    · exact ⟨_, h⟩
  · intro chk upd s k log out h
    simp only [P, primitivesL] at h
    split at h
    · rw [log_query] at h
      cases e : logDigest log (digestBytes s.cursor.st ++ s.cursor.buf) with
      | none => simp [e] at h
      | some d =>
        simp only [e, Option.bind] at h
        split at h
        · exact ⟨_, h⟩
        · simp [OProg.runLog] at h
    · simp [OProg.runLog] at h
  · intro ht wd s k log out h
    simp only [P, primitivesL] at h
    split at h
    · simp [OProg.runLog] at h
    · exact ⟨_, h⟩
  · intro s k log out h
    exact ⟨_, h⟩
  · intro i s k log out h
    simp only [P, primitivesL] at h
    split at h
    · rename_i co ht wd f _ _
      split at h
      · simp [OProg.runLog] at h
      · rw [RecursionFast.Multiproof.runLog_bind] at h
        cases e : (openCompressed (ht-capOfL levs ht wd) 0
            (rowTailOfL y front s.cursor.acc i).bytes (8*min (occL levs ht wd) wd)
            (rowTailOfL y front s.cursor.acc i).fill s.cursor.ps s.read).runLog log with
        | none => simp [e] at h
        | some result =>
          cases result with
          | none => simp [e, Option.bind, OProg.runLog] at h
          | some batch =>
            obtain ⟨opened, next⟩ := batch
            simp only [e, Option.bind] at h
            split at h
            · split at h
              · simp [OProg.runLog] at h
              · exact ⟨_, h⟩
            · simp [OProg.runLog] at h
    · simp [OProg.runLog] at h

/-- `read_refines` at `y`. -/
theorem read_refinesL {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (restored : RestoredAt y front raw opened) (levs : List Lev) (w : Nat) :
    Refines raw opened ((primitivesL y front levs).rd w) ((PN raw levs).rd w) := by
  intro k k' hk s log h
  simp only [primitivesL] at h
  cases bytes : readFieldL y front s.cursor.off w with
  | none => simp [bytes, OProg.runLog] at h
  | some b =>
    simp only [bytes] at h
    obtain ⟨rfl, fit⟩ := field_restoredAt hy restored bytes
    simp only [PN, if_neg (show ¬raw.size - s.cursor.off < w by omega)]
    exact hk _ log h

/-- `cap_refines` at `y`. -/
theorem cap_refinesL {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (restored : RestoredAt y front raw opened) (levs : List Lev) (ht w : Nat) :
    Refines raw opened ((primitivesL y front levs).cap ht w) ((PN raw levs).cap ht w) := by
  intro k k' hk s log h
  simp only [primitivesL] at h
  cases bytes : readFieldL y front s.cursor.off (32 * 2 ^ capOfL levs ht w) with
  | none => simp [bytes, OProg.runLog] at h
  | some b =>
    simp only [bytes] at h
    obtain ⟨rfl, fit⟩ := field_restoredAt hy restored bytes
    simp only [PN, if_neg (show ¬raw.size < s.cursor.off + 32 * 2 ^ capOfL levs ht w by omega)]
    exact hk _ log h

private theorem byte_get_in_boundsL (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b.get! i = b[i] := by
  rcases b with ⟨data⟩
  exact getElem!_pos data i hi

/-- `capHit_of_packed` at `y`. -/
theorem capHitL_of_packed {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (restored : RestoredAt y front raw opened) (co ht lv p : Nat) (top : Digest)
    (hc : capHitL y front co ht lv p top = true) :
    Lvm6.V.capHit raw co ht lv p top = true := by
  unfold capHitL at hc
  dsimp only at hc
  split at hc
  · rename_i hIdx
    split at hc
    · contradiction
    · rename_i bytes hf
      obtain ⟨eq, fits⟩ := field_restoredAt hy restored hf
      have hBytes : bytes = digestBytes top := of_decide_eq_true hc
      rw [eq] at hBytes
      unfold Lvm6.V.capHit
      simp only [hIdx, decide_true, Bool.true_and, decide_eq_true_eq]
      apply Vector.ext
      intro j hj
      let start :=  co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv))
      simp only [digestAt, Vector.getElem_ofFn]
      change raw.get! (start + j) = top[j]
      have hb : start + j < raw.size := by dsimp only [start]; omega
      have hSlice : j < (raw.extract start (start + 32)).size := by
        rw [ByteArray.size_extract, Nat.min_eq_left fits, Nat.add_sub_cancel_left]
        exact hj
      have hTop : j < (digestBytes top).size := by simpa [digestBytes, ByteArray.size] using hj
      have he := congrArg (fun b : ByteArray => b[j]!) hBytes
      change (raw.extract start (start + 32))[j]! = (digestBytes top)[j]! at he
      rw [getElem!_pos (raw.extract start (start + 32)) j hSlice, ByteArray.getElem_extract,
        getElem!_pos (digestBytes top) j hTop] at he
      rw [byte_get_in_boundsL _ _ hb]
      exact he
  · contradiction

/-- `open_refines` at `y`. -/
theorem open_refinesL {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (restored : RestoredAt y front raw opened) (levs : List Lev) (i : Nat) :
    Refines raw opened ((primitivesL y front levs).opn i) ((PN raw levs).opn i) := by
  intro k k' hk s log run
  simp only [primitivesL] at run
  split at run
  · rename_i co ht wd frame hc hf
    split at run
    · simp [OProg.runLog] at run
    · rename_i fits
      rw [RecursionFast.Multiproof.runLog_bind] at run
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let tail := rowTailOfL y front s.cursor.acc i
      cases hp : (openCompressed (ht-lv) 0
          tail.bytes lb tail.fill s.cursor.ps s.read).runLog log with
      | none => simp [lv, oc, lb, tail] at hp; simp [hp] at run
      | some result =>
        cases result with
        | none =>
          simp [lv, oc, lb, tail] at hp
          simp [hp, Option.bind, OProg.runLog] at run
        | some batch =>
          obtain ⟨paths, next⟩ := batch
          have hRun : (openCompressed (ht - capOfL levs ht wd) 0
              (rowTailOfL y front s.cursor.acc i).bytes (8 * min (occL levs ht wd) wd)
              (rowTailOfL y front s.cursor.acc i).fill s.cursor.ps s.read).runLog log =
              some (some (paths, next)) := hp
          simp only [hRun, Option.bind] at run
          split at run
          · rename_i capPass
            split at run
            · simp [OProg.runLog] at run
            · obtain ⟨pref, cont⟩ := hk _ log run
              obtain ⟨pre, elem⟩ := prefix_push s.openings (encodeOpenings paths) opened pref
              have start : s.cursor.off = frame.start := by tauto
              have idx : s.openings.size = i := by tauto
              rw [idx] at elem
              obtain ⟨data, bounds⟩ := payload_restoredAt hy restored i hf elem
              have pos := openCompressed_positions _ _ _ _ _ _ _ _ _ _ hp
              have valid : ∀ p ∈ paths, ValidOpening log raw co ht lv lb p := by
                intro p hm
                have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp capPass p hm)
                exact ⟨(of_decide_eq_true h.1).1, (of_decide_eq_true h.1).2,
                  openCompressed_good _ _ _ _ _ _ _ _ _ _ hp p hm, capHitL_of_packed hy restored _ _ _ _ _ h.2⟩
              refine ⟨pre, ?_⟩
              simp only [PN, hc]
              rw [← pos]
              apply open_replayLog _ _ _ _ _ _ paths
              · exact valid
              · rw [← encodeOpenings_eq, start]; exact bounds
              · rw [← encodeOpenings_eq, start]; exact data
              · rw [← encodeOpenings_eq]
                simpa only [← pos, List.length_map, Slices.offsets] using cont
          · simp [OProg.runLog] at run
  · simp [OProg.runLog] at run

/-- `walk_refines` at `y`. -/
theorem walk_refinesL {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (restored : RestoredAt y front raw opened) (levs : List Lev) (actions : List Lvm6.V.Item) :
    Refines raw opened ((primitivesL y front levs).walk levs actions) ((PN raw levs).walk levs actions) :=
  Schedule.walk (primitivesL y front levs) (PN raw levs) levs _ (skip_refines front raw opened levs)
    (seq_refines front raw opened levs) (read_refinesL hy restored levs) (draw_refines front raw opened levs)
    (cap_refinesL hy restored levs) (reset_refines front raw opened levs) (open_refinesL hy restored levs) actions

/-- `finish_good` at `y`. -/
theorem finish_goodL {y : Layout} {front raw : Proof} {opened : List ByteArray} {s : Driver}
    {log : Log} {F : ByteArray → List NV → Bool}
    (h : (finishL y front F s).runLog log = some (some (raw, opened))) :
    opened = s.openings.toList ∧ s.openings.toList.map ByteArray.size = y.opens ∧
      raw = weaveAt y front s.openings ∧ s.cursor.off = y.rawBytes ∧ F raw s.cursor.acc = true := by
  unfold finishL at h
  split at h
  · simp [OProg.runLog] at h
  · rename_i good
    simp only [OProg.runLog] at h
    split at h
    · rename_i accepted
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by tauto, rfl, by tauto, accepted⟩
    · simp at h

/-- `finish_supports` at `y`. -/
theorem finish_supportsL {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (restored : RestoredAt y front raw opened) (F : ByteArray → List NV → Bool) :
    Supports raw opened (finishL y front F)
      (fun ns => .ret (F raw ns.acc && decide (raw.size ≤ ns.off))) := by
  intro s log h
  obtain ⟨rfl, _, _, off, good⟩ := finish_goodL h
  refine ⟨⟨[], by simp⟩, ?_⟩
  simp [OProg.runLog, restoredAt_size hy restored, off, good]

/-- The header of a restored proof is the front's, for a header within the first region. -/
theorem hdr_restoredAt {y : Layout} (hy : y.rawOk = true) {front raw : Proof} {opened : List ByteArray}
    (hr : RestoredAt y front raw opened) {n : Nat} (hn : n ≤ y.weave.1) :
    raw.extract 0 n = front.extract 0 n ∧ n ≤ raw.size ∧ n ≤ front.size := by
  obtain ⟨s0, b0, s1, b1, s2, b2, g2, g3, e2, e3, o1, o2, o3, -, hrg, hw, -, hb⟩ := rawOk_spec hy
  rw [hw] at hn
  have mem : (0, s0, 0) ∈ y.regions := by rw [hrg]; simp
  obtain ⟨eq, fit⟩ := restoredAt_region hy hr (off := 0) (len := n) mem le_rfl (by simpa using hn)
  simp only [Nat.zero_add, Nat.sub_zero] at eq
  refine ⟨eq, by omega, ?_⟩
  rw [hr.1, hb]
  omega

/-- `verifyWith_restored` at `y`. -/
theorem verifyWithL_restored {y : Layout} {shape : VShape} {F : ByteArray → List NV → Bool}
    {vk c : Digest} {front payload raw : Proof} {log : Log} {opened : List ByteArray}
    (ok : (verifyWithL y shape F vk c front payload).runLog log = some (some (raw, opened))) :
    RestoredAt y front raw opened := by
  unfold verifyWithL at ok
  split at ok
  · rename_i size
    dsimp only at ok
    split at ok
    · rw [log_query, Option.bind_eq_some_iff] at ok
      obtain ⟨a, ha, ok⟩ := ok
      rw [log_query, Option.bind_eq_some_iff] at ok
      obtain ⟨st, hs, ok⟩ := ok
      let initial : Driver := ⟨⟨hdrLen shape, ByteArray.empty, st, [], [], [], 0⟩, ⟨payload, 0, none⟩, #[]⟩
      obtain ⟨last, done⟩ := walk_forwardsL y front shape.levs shape.sched initial _ log _ ok
      obtain ⟨eqOpen, sizes, eqRaw, _, _⟩ := finish_goodL done
      refine ⟨size, eqOpen ▸ sizes, ?_⟩
      simpa [eqOpen] using eqRaw
    · simp [OProg.runLog] at ok
  · simp [OProg.runLog] at ok

/-- `verifyWith_replays` at `y`. -/
theorem verifyWithL_replays {y : Layout} (hy : y.rawOk = true) (shape : VShape) (F : ByteArray → List NV → Bool)
    (hk : hdrLen shape ≤ y.weave.1) (vk c : Digest) (front payload : Proof)
    (log : Log) (raw : Proof) (opened : List ByteArray)
    (ok : (verifyWithL y shape F vk c front payload).runLog log = some (some (raw, opened))) :
    (VS6 shape F vk c raw).runLog log = some true := by
  have restored := verifyWithL_restored ok
  unfold verifyWithL at ok
  split at ok
  · dsimp only at ok
    split at ok
    · rename_i good
      rw [log_query, Option.bind_eq_some_iff] at ok
      obtain ⟨a, ha, ok⟩ := ok
      rw [log_query, Option.bind_eq_some_iff] at ok
      obtain ⟨st, hs, ok⟩ := ok
      let initial : Driver := ⟨⟨hdrLen shape, ByteArray.empty, st, [], [], [], 0⟩, ⟨payload, 0, none⟩, #[]⟩
      obtain ⟨hdr, fit, -⟩ := hdr_restoredAt hy restored hk
      have goodRaw : hdrOkWith leafStmtF nodeStmtF shape.nStar vk c (raw.extract 0 (hdrLen shape)) &&
          decide (32 + hdrLen shape ≤ queryCap) := by simpa only [hdr] using good
      have replay := walk_refinesL hy restored shape.levs shape.sched _ _ (finish_supportsL hy restored F)
        initial log ok
      unfold VS6 driveN
      rw [if_pos fit, if_pos goodRaw, log_query, ha]
      simp only [Option.bind]
      rw [hdr, log_query, hs]
      exact replay.2
    · simp [OProg.runLog] at ok
  · simp [OProg.runLog] at ok

end Multiproof.SmallCaps


/-!
# The fast compact decoder at a layout (Δ6 R-C)

* **`verifyWithFastL_eq`**: for a decision value-extensional at the header's length (`ValExt`), at a layout with
  `rawOk` and a header within its first region, `verifyWithFastL y` is `verifyWithL y`'s success bit. The
  simulation (`FastMatchL`, `EntryMatchL`, `walk_stepEqL`) is the leader's at `y`'s regions and frames.
* **`verifyCompactFastL_restored`**: the compact branch of `runSmallCapsFastL y`: an accepted proof's expanded front,
  raw proof and openings are restored at `y` and `VS6` accepts the raw proof on the same log.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V
open RecursionFast.Multiproof

private theorem extract_append_prefixL (a b : ByteArray) {i j : Nat} (hij : i ≤ j) (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le (by omega : i ≤ a.size),
    Nat.sub_eq_zero_of_le h]
  simp

private theorem extract_of_prefixL {front view : ByteArray}
    (hv : view.extract 0 front.size = front) {pos len : Nat} (h : pos + len ≤ front.size) :
    view.extract pos (pos + len) = front.extract pos (pos + len) := by
  rw [← hv, ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left h]

private theorem records_length_pureL (lb path : Nat) : ∀ (opened : List Prefix),
    (∀ p ∈ opened, p.row.size = lb ∧ p.siblingsRev.length = path) →
    (records opened).size = opened.length * (lb + 32 * path)
  | [], _ => by simp [records]
  | p :: ps, h => by
    have hp := h p (by simp)
    have hr : (record p).size = lb + 32 * path := by
      rw [record, ByteArray.size_append, pathBytes_size, hp.1, List.length_reverse, hp.2]
    rw [records, ByteArray.size_append, hr, records_length_pureL lb path ps (fun q hq => h q (by simp [hq])),
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem records_extract_rowL (lb path : Nat) : ∀ (opened : List Prefix),
    (∀ p ∈ opened, p.row.size = lb ∧ p.siblingsRev.length = path) →
    ∀ k (hk : k < opened.length),
      (records opened).extract (k * (lb + 32 * path)) (k * (lb + 32 * path) + lb) = opened[k].row
  | [], _, k, hk => by cases hk
  | p :: ps, h, 0, _ => by
    have hp := h p (by simp)
    simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero, records, record, ByteArray.append_assoc]
    rw [extract_append_prefixL p.row _ (Nat.zero_le _) (by omega), ← hp.1, ByteArray.extract_zero_size]
  | p :: ps, h, k + 1, hk => by
    have hp := h p (by simp)
    have hr : (record p).size = lb + 32 * path := by
      rw [record, ByteArray.size_append, pathBytes_size, hp.1, List.length_reverse, hp.2]
    have hk' : k < ps.length := by simpa using hk
    have hstep : (k + 1) * (lb + 32 * path) = (record p).size + k * (lb + 32 * path) := by
      rw [hr, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [records, hstep, Nat.add_assoc, ByteArray.extract_append_size_add]
    exact records_extract_rowL lb path ps (fun q hq => h q (by simp [hq])) k hk'

private theorem concatRows_sizeL (lb : Nat) : ∀ (opened : List Prefix),
    (∀ p ∈ opened, p.row.size = lb) → (concatRows opened).size = opened.length * lb
  | [], _ => by simp [concatRows]
  | p :: ps, h => by
    rw [concatRows, ByteArray.size_append, h p (by simp),
      concatRows_sizeL lb ps (fun q hq => h q (by simp [hq])), List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

private theorem concatRows_extract_rowL (lb : Nat) : ∀ (opened : List Prefix),
    (∀ p ∈ opened, p.row.size = lb) →
    ∀ k (hk : k < opened.length),
      (concatRows opened).extract (k * lb) (k * lb + lb) = opened[k].row
  | [], _, k, hk => by cases hk
  | p :: ps, h, 0, _ => by
    have hp := h p (by simp)
    simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero, concatRows]
    rw [extract_append_prefixL p.row _ (Nat.zero_le _) (by omega), ← hp, ByteArray.extract_zero_size]
  | p :: ps, h, k + 1, hk => by
    have hp := h p (by simp)
    have hk' : k < ps.length := by simpa using hk
    have hstep : (k + 1) * lb = p.row.size + k * lb := by rw [hp, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [concatRows, hstep, Nat.add_assoc, ByteArray.extract_append_size_add]
    exact concatRows_extract_rowL lb ps (fun q hq => h q (by simp [hq])) k hk'

private theorem forall₂_impL {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | [], [], List.Forall₂.nil => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h hr => List.Forall₂.cons (hRS _ _ h) (forall₂_impL hRS hr)

private theorem forall₂_appendL {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ m₁ : List α} {l₂ m₂ : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R m₁ m₂ → List.Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂)
  | [], _, [], _, List.Forall₂.nil, hm => hm
  | _ :: _, _, _ :: _, _, List.Forall₂.cons h hr, hm => List.Forall₂.cons h (forall₂_appendL hr hm)

private theorem forall₂_map_rangeL {α β : Type} {R : α → β → Prop} {f : Nat → α} {g : Nat → β} :
    ∀ n, (∀ k, k < n → R (f k) (g k)) → List.Forall₂ R ((List.range n).map f) ((List.range n).map g)
  | 0, _ => List.Forall₂.nil
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    exact forall₂_appendL (forall₂_map_rangeL n fun k hk => h k (by omega))
      (List.Forall₂.cons (h n (by omega)) List.Forall₂.nil)

/-- `readField_eq_pos` at `y`. -/
theorem readFieldL_eq_posL (y : Layout) (front : ByteArray) (off size : Nat) :
    readFieldL y front off size =
      (readFieldPosL y front.size off size).map fun pos => front.extract pos (pos + size) := by
  unfold readFieldL readFieldPosL
  generalize y.regions.find? (fun (start, stop, _) => start ≤ off && off + size ≤ stop) = res
  cases res with
  | none => rfl
  | some r =>
    obtain ⟨start, stop, dest⟩ := r
    change (if dest + off - start + size ≤ front.size then
      some (front.extract (dest + off - start) (dest + off - start + size)) else none) = _
    split <;> simp [*]

private theorem readFieldPosL_bounds {y : Layout} {frontSize off size pos : Nat}
    (h : readFieldPosL y frontSize off size = some pos) : pos + size ≤ frontSize := by
  unfold readFieldPosL at h
  cases hf : y.regions.find? (fun (start, stop, _) => start ≤ off && off + size ≤ stop) with
  | none => rw [hf] at h; cases h
  | some r =>
    rw [hf] at h
    dsimp only at h
    split at h
    · rename_i hle
      cases h
      exact hle
    · cases h

/-- `EntryMatch` at `y` (proof helper): a slow transcript entry and a fast one read the same bytes (the slow one at
`y`'s regions or frames, the fast one in the view). -/
private def EntryMatchL (y : Layout) (front : ByteArray) (openings : Array ByteArray) (view : ByteArray) :
    NV → NV → Prop
  | .rd o w, .rd pos w' =>
    w = w' ∧ readFieldL y front o w = some (front.extract pos (pos + w)) ∧
    pos + w ≤ front.size ∧ view.extract pos (pos + w) = front.extract pos (pos + w)
  | .draw a, .draw a' => a = a'
  | .cap ht w, .cap ht' w' => ht = ht' ∧ w = w'
  | .rows i ps wd oc lb os, .rows i' ps' wd' oc' lb' os' =>
    i = i' ∧ ps = ps' ∧ wd = wd' ∧ oc = oc' ∧ lb = lb' ∧
    ∃ (f : Frame) (out : ByteArray),
      y.frames[i]? = some f ∧ openings[i]? = some out ∧
      List.Forall₂ (fun o o' =>
        f.start ≤ o ∧ o - f.start + lb ≤ out.size ∧
        o' + lb ≤ view.size ∧
        view.extract o' (o' + lb) = out.extract (o - f.start) (o - f.start + lb)) os os'
  | _, _ => False

private theorem entryMatch_monoL {y : Layout} {front : ByteArray} {openings : Array ByteArray} {view extra : ByteArray}
    {out : ByteArray} {e₁ e₂ : NV} (hvf : front.size ≤ view.size) (h : EntryMatchL y front openings view e₁ e₂) :
    EntryMatchL y front (openings.push out) (view ++ extra) e₁ e₂ := by
  match e₁, e₂, h with
  | .rd o w, .rd pos _, ⟨rfl, hrf, hle, hve⟩ =>
    refine ⟨rfl, hrf, hle, ?_⟩
    have hvs : pos + w ≤ view.size := by omega
    rw [extract_append_prefixL view extra (Nat.le_add_right _ _) hvs, hve]
  | .draw _, .draw _, h => exact h
  | .cap _ _, .cap _ _, h => exact h
  | .rows i _ _ _ lb _, .rows _ _ _ _ _ _, ⟨rfl, rfl, rfl, rfl, rfl, f, out', hf, ho, hos⟩ =>
    have hi : i < openings.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at ho
      cases ho
    refine ⟨rfl, rfl, rfl, rfl, rfl, f, out', hf, ?_, ?_⟩
    · rw [← ho]; simp [Array.getElem?_push, hi]; intro h; omega
    · refine forall₂_impL (fun _ _ hab => ?_) hos
      refine ⟨hab.1, hab.2.1, by rw [ByteArray.size_append]; omega, ?_⟩
      rw [extract_append_prefixL view extra (Nat.le_add_right _ _) hab.2.2.1]
      exact hab.2.2.2

private theorem entryMatch_draw_iffL {y : Layout} {front : ByteArray} {openings : Array ByteArray} {view : ByteArray}
    {e₁ e₂ : NV} (h : EntryMatchL y front openings view e₁ e₂) :
    ∀ d, e₁ = .draw d ↔ e₂ = .draw d := by
  intro d
  match e₁, e₂, h with
  | .rd _ _, .rd _ _, _ => simp
  | .draw _, .draw _, h => subst h; simp
  | .cap _ _, .cap _ _, _ => simp
  | .rows _ _ _ _ _ _, .rows _ _ _ _ _ _, _ => simp

private theorem forall₂_dropL {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => List.Forall₂.nil
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons _ hr => forall₂_dropL n hr

private theorem takeRound_eq_none_or_someL {R : NV → NV → Prop}
    (hD : ∀ a b, R a b → ∀ d, a = .draw d ↔ b = .draw d) :
    ∀ {l₁ l₂ : List NV}, List.Forall₂ R l₁ l₂ →
      (L2Recover.takeRound l₁ = none ∧ L2Recover.takeRound l₂ = none) ∨
      ∃ r rest₁ rest₂, L2Recover.takeRound l₁ = some (r, rest₁) ∧
        L2Recover.takeRound l₂ = some (r, rest₂) ∧ List.Forall₂ R rest₁ rest₂
  | [], [], _ => Or.inl ⟨rfl, rfl⟩
  | [a₁], [a₂], _ => Or.inl ⟨by cases a₁ <;> rfl, by cases a₂ <;> rfl⟩
  | a₁ :: b₁ :: r₁, a₂ :: b₂ :: r₂, List.Forall₂.cons ha (List.Forall₂.cons hb hr) => by
    cases a₁ with
    | draw d₁ =>
      have ha₂ : a₂ = .draw d₁ := (hD _ _ ha d₁).mp rfl
      subst ha₂
      cases b₁ with
      | draw d₂ =>
        have hb₂ : b₂ = .draw d₂ := (hD _ _ hb d₂).mp rfl
        subst hb₂
        exact Or.inr ⟨_, _, _, rfl, rfl, forall₂_dropL 5 hr⟩
      | rd _ _ =>
        cases b₂ with
        | draw d₂ => exact absurd ((hD _ _ hb d₂).mpr rfl) (by simp)
        | _ => exact Or.inl ⟨rfl, rfl⟩
      | cap _ _ =>
        cases b₂ with
        | draw d₂ => exact absurd ((hD _ _ hb d₂).mpr rfl) (by simp)
        | _ => exact Or.inl ⟨rfl, rfl⟩
      | rows _ _ _ _ _ _ =>
        cases b₂ with
        | draw d₂ => exact absurd ((hD _ _ hb d₂).mpr rfl) (by simp)
        | _ => exact Or.inl ⟨rfl, rfl⟩
    | rd _ _ =>
      cases a₂ with
      | draw d₁ => exact absurd ((hD _ _ ha d₁).mpr rfl) (by simp)
      | _ => exact Or.inl ⟨rfl, rfl⟩
    | cap _ _ =>
      cases a₂ with
      | draw d₁ => exact absurd ((hD _ _ ha d₁).mpr rfl) (by simp)
      | _ => exact Or.inl ⟨rfl, rfl⟩
    | rows _ _ _ _ _ _ =>
      cases a₂ with
      | draw d₁ => exact absurd ((hD _ _ ha d₁).mpr rfl) (by simp)
      | _ => exact Or.inl ⟨rfl, rfl⟩

private theorem rowTailOfL_of_forall₂ {y : Layout} {front : ByteArray} {openings : Array ByteArray} {view : ByteArray}
    {acc₁ acc₂ : List NV} (h : List.Forall₂ (EntryMatchL y front openings view) acc₁ acc₂) (i : Nat) :
    rowTailOfL y front acc₁ i = rowTailOfL y front acc₂ i := by
  unfold rowTailOfL
  split
  · have hctx : buildCtxL y front acc₁ = buildCtxL y front acc₂ := by
      unfold buildCtxL
      rcases takeRound_eq_none_or_someL (fun _ _ hab => entryMatch_draw_iffL hab) (forall₂_dropL 266 h)
        with ⟨e₁, e₂⟩ | ⟨r4, t4₁, t4₂, e₁, e₂, hr4⟩
      · rw [e₁, e₂]
      · rw [e₁, e₂]; dsimp only
        rcases takeRound_eq_none_or_someL (fun _ _ hab => entryMatch_draw_iffL hab) hr4
          with ⟨e₁, e₂⟩ | ⟨r3, t3₁, t3₂, e₁, e₂, hr3⟩
        · rw [e₁, e₂]
        · rw [e₁, e₂]; dsimp only
          rcases takeRound_eq_none_or_someL (fun _ _ hab => entryMatch_draw_iffL hab) hr3
            with ⟨e₁, e₂⟩ | ⟨r2, t2₁, t2₂, e₁, e₂, hr2⟩
          · rw [e₁, e₂]
          · rw [e₁, e₂]; dsimp only
            rcases takeRound_eq_none_or_someL (fun _ _ hab => entryMatch_draw_iffL hab) hr2
              with ⟨e₁, e₂⟩ | ⟨r1, t1₁, t1₂, e₁, e₂, hr1⟩
            · rw [e₁, e₂]
            · rw [e₁, e₂]; dsimp only
              rcases takeRound_eq_none_or_someL (fun _ _ hab => entryMatch_draw_iffL hab) hr1
                with ⟨e₁, e₂⟩ | ⟨r0, _, _, e₁, e₂, _⟩
              · rw [e₁, e₂]
              · rw [e₁, e₂]
    rw [hctx]
  · rfl

/-- `FastMatch` at `y` (proof helper): a slow and a fast driver state agree. -/
private structure FastMatchL (y : Layout) (front : ByteArray) (s : Driver) (sf : DriverFast) : Prop where
  off : s.cursor.off = sf.off
  buf : s.cursor.buf = sf.buf
  st : s.cursor.st = sf.st
  caps : s.cursor.caps = sf.caps
  ps : s.cursor.ps = sf.ps
  nr : s.cursor.nr = sf.nr
  read : s.read = sf.read
  sizes : s.openings.toList.map ByteArray.size = sf.openSizes.toList
  viewPre : front.size ≤ sf.view.size ∧ sf.view.extract 0 front.size = front
  acc : List.Forall₂ (EntryMatchL y front s.openings sf.view) s.cursor.acc sf.fastAcc

/-- `StepEq` at `y` (proof helper): a slow and a fast step agree on matching states. -/
private def StepEqL (y : Layout) (front : ByteArray) (p : Step) (q : StepFast) : Prop :=
  ∀ k kf, (∀ s sf, FastMatchL y front s sf → (k s).bind (fun r => .ret r.isSome) = kf sf) →
    ∀ s sf, FastMatchL y front s sf → (p s k).bind (fun r => .ret r.isSome) = q sf kf

private theorem walk_stepEqL (y : Layout) (front : ByteArray) (levs : List Lev) (actions : List Lvm6.V.Item) :
    StepEqL y front ((primitivesL y front levs).walk levs actions)
      ((primitivesFastL y front levs).walk levs actions) := by
  refine Schedule.walk (primitivesL y front levs) (primitivesFastL y front levs) levs (StepEqL y front)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro k kf hk s sf hm; exact hk s sf hm
  · intro a b x₁ x₂ ha hb k kf hk; exact ha _ _ (hb k kf hk)
  · intro w k kf hk s sf hm
    simp only [primitivesL, primitivesFastL, hm.off, readFieldL_eq_posL]
    cases hp : readFieldPosL y front.size sf.off w with
    | none => rfl
    | some pos =>
      simp only [Option.map_some]
      have hle := readFieldPosL_bounds hp
      have hrf : readFieldL y front sf.off w = some (front.extract pos (pos + w)) := by
        rw [readFieldL_eq_posL, hp]; rfl
      refine hk _ _ ⟨rfl, by rw [hm.buf, pushSlice_eq], hm.st, hm.caps, hm.ps,
        by rw [hm.nr], hm.read, hm.sizes, hm.viewPre, List.Forall₂.cons ?_ hm.acc⟩
      exact ⟨rfl, hrf, hle, extract_of_prefixL hm.viewPre.2 hle⟩
  · intro chk upd k kf hk s sf hm
    simp only [primitivesL, primitivesFastL, hm.buf, hm.st]
    split
    · simp only [OProg.bind]
      congr 1
      funext a
      split
      · refine hk _ _ ⟨hm.off, rfl, rfl, hm.caps, by rw [hm.ps], hm.nr, hm.read, hm.sizes, hm.viewPre,
          List.Forall₂.cons rfl hm.acc⟩
      · rfl
    · rfl
  · intro ht wd k kf hk s sf hm
    simp only [primitivesL, primitivesFastL, hm.off, readFieldL_eq_posL]
    cases hp : readFieldPosL y front.size sf.off (32 * 2 ^ capOfL levs ht wd) with
    | none => rfl
    | some pos =>
      simp only [Option.map_some]
      refine hk _ _ ⟨rfl, by rw [hm.buf, pushSlice_eq], hm.st, by rw [hm.caps],
        hm.ps, hm.nr, hm.read, hm.sizes, hm.viewPre, List.Forall₂.cons ⟨rfl, rfl⟩ hm.acc⟩
  · intro k kf hk s sf hm
    exact hk _ _ ⟨hm.off, hm.buf, hm.st, hm.caps, rfl, hm.nr, hm.read, hm.sizes, hm.viewPre, hm.acc⟩
  · intro i k kf hk s sf hm
    have hsz : s.openings.size = sf.openSizes.size := by
      have := congrArg List.length hm.sizes
      simpa using this
    simp only [primitivesL, primitivesFastL, hm.caps, hsz, hm.off, hm.ps, hm.read]
    cases hc : sf.caps[i]? with
    | none => rfl
    | some entry =>
      obtain ⟨co, ht, wd⟩ := entry
      cases hf : y.frames[i]? with
      | none => rfl
      | some f =>
        dsimp only
        split
        · rfl
        · rename_i hguard
          have hi : i = s.openings.size := by omega
          have hstart : sf.off = f.start := by omega
          rw [rowTailOfL_of_forall₂ hm.acc i, OProg.bind_assoc]
          let lv := capOfL levs ht wd
          let oc := occL levs ht wd
          let lb := 8 * min oc wd
          let path := ht - lv
          let recSz := lb + 32 * path
          let tail := rowTailOfL y front sf.fastAcc i
          refine oprog_bind_congr_holds (openCompressed_holds path 0 tail.bytes lb tail.fill sf.ps sf.read) ?_
          intro res hres
          cases res with
          | none => rfl
          | some batch =>
            obtain ⟨opened, next⟩ := batch
            rcases hres with ⟨hlen, hsibs⟩
            dsimp only
            split
            · rename_i hall
              have hall' : ∀ o ∈ opened, o.row.size = lb ∧ o.siblingsRev.length = path := by
                intro o ho
                have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall o ho)
                exact ⟨(of_decide_eq_true hb.1).1, hsibs o ho⟩
              have houtSz : (encodeOpenings opened).size = opened.length * recSz := by
                rw [encodeOpenings_eq]
                exact records_length_pureL lb path opened hall'
              rw [houtSz]
              split
              · rfl
              · rename_i hszOk
                have hview : pushRows sf.view opened = sf.view ++ concatRows opened := pushRows_eq sf.view opened
                have hviewPre' : front.size ≤ (pushRows sf.view opened).size ∧
                    (pushRows sf.view opened).extract 0 front.size = front := by
                  rw [hview, ByteArray.size_append,
                    extract_append_prefixL sf.view _ (Nat.zero_le _) hm.viewPre.1, hm.viewPre.2]
                  exact ⟨Nat.le_trans hm.viewPre.1 (Nat.le_add_right _ _), rfl⟩
                have hsizes' : (s.openings.push (encodeOpenings opened)).toList.map ByteArray.size =
                    (sf.openSizes.push (opened.length * recSz)).toList := by
                  simp [Array.toList_push, hm.sizes, houtSz]
                have haccOld : List.Forall₂
                    (EntryMatchL y front (s.openings.push (encodeOpenings opened)) (pushRows sf.view opened))
                    s.cursor.acc sf.fastAcc := by
                  rw [hview]
                  exact forall₂_impL (fun _ _ he => entryMatch_monoL hm.viewPre.1 he) hm.acc
                have hrowEntry : EntryMatchL y front (s.openings.push (encodeOpenings opened))
                    (pushRows sf.view opened)
                    (.rows i sf.ps wd oc lb ((List.range sf.ps.length).map fun row => sf.off + row * recSz))
                    (.rows i sf.ps wd oc lb ((List.range sf.ps.length).map fun row => sf.view.size + row * lb)) := by
                  refine ⟨rfl, rfl, rfl, rfl, rfl, f, encodeOpenings opened, hf, ?_, ?_⟩
                  · simp [hi]
                  · refine forall₂_map_rangeL sf.ps.length fun r hr => ?_
                    have hro : r < opened.length := by omega
                    have hlbRec : lb ≤ recSz := Nat.le_add_right _ _
                    have hmul : (r + 1) * recSz ≤ opened.length * recSz :=
                      Nat.mul_le_mul_right recSz (by omega)
                    have hmulL : (r + 1) * lb ≤ opened.length * lb :=
                      Nat.mul_le_mul_right lb (by omega)
                    refine ⟨by omega, ?_, ?_, ?_⟩
                    · rw [houtSz, hstart, Nat.add_sub_cancel_left]
                      have : r * recSz + recSz = (r + 1) * recSz := by
                        rw [Nat.add_mul, Nat.one_mul]
                      omega
                    · rw [hview, ByteArray.size_append, concatRows_sizeL lb opened (fun o ho => (hall' o ho).1)]
                      have : r * lb + lb = (r + 1) * lb := by rw [Nat.add_mul, Nat.one_mul]
                      omega
                    · rw [hview, Nat.add_assoc, ByteArray.extract_append_size_add,
                        concatRows_extract_rowL lb opened (fun o ho => (hall' o ho).1) r hro,
                        hstart, Nat.add_sub_cancel_left, encodeOpenings_eq,
                        records_extract_rowL lb path opened hall' r hro]
                exact hk _ _ ⟨rfl, hm.buf, hm.st, rfl, rfl, hm.nr, rfl,
                  hsizes', hviewPre', List.Forall₂.cons hrowEntry haccOld⟩
            · rfl

private theorem entryMatch_sameBytesL {y : Layout} (hy : y.rawOk = true) {front raw : ByteArray}
    {openings : Array ByteArray} {view : ByteArray}
    {hdr : Nat} (hhdr : hdr ≤ y.weave.1) (hr : RestoredAt y front raw openings.toList)
    (hv : front.size ≤ view.size ∧ view.extract 0 front.size = front)
    {acc₁ acc₂ : List NV} (hacc : List.Forall₂ (EntryMatchL y front openings view) acc₁ acc₂) :
    SameBytes hdr raw view acc₁ acc₂ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, -, hfit⟩ := hdr_restoredAt hy hr hhdr
    have h2 : view.extract 0 hdr = front.extract 0 hdr := by
      simpa using extract_of_prefixL hv.2 (pos := 0) (len := hdr) (by simpa using hfit)
    rw [h1, h2]
  · refine forall₂_impL (fun e₁ e₂ h => ?_) hacc
    match e₁, e₂, h with
    | .rd _ _, .rd _ _, ⟨rfl, hrf, _, hve⟩ =>
      exact ⟨rfl, by rw [hve, (field_restoredAt hy hr hrf).1]⟩
    | .draw _, .draw _, h => exact h
    | .cap _ _, .cap _ _, h => exact h
    | .rows i _ _ _ lb _, .rows _ _ _ _ _ _, ⟨rfl, rfl, rfl, rfl, rfl, f, out, hf, ho, hos⟩ =>
      have ho' : openings.toList[i]? = some out := by simpa using ho
      have hp := (payload_restoredAt hy hr i hf ho').1
      refine ⟨rfl, rfl, rfl, rfl, rfl, forall₂_impL (fun o o' hao => ?_) hos⟩
      rw [hao.2.2.2, ← hp, ByteArray.extract_extract]
      have eq1 : f.start + (o - f.start) = o := Nat.add_sub_of_le hao.1
      have eq2 : f.start + (o - f.start + lb) = o + lb := by omega
      rw [eq1, Nat.min_eq_left (by omega), eq2]

/-- **`verifyWithFast_eq` at `y`**: for a decision value-extensional at the header's length, the fast decoder at `y`
is the slow decoder's success bit. -/
theorem verifyWithFastL_eq {y : Layout} (hy : y.rawOk = true) (shape : VShape) (hhdr : hdrLen shape ≤ y.weave.1)
    (F : ByteArray → List NV → Bool) (hExt : ValExt (hdrLen shape) F)
    (vk c : Digest) (front payload : Proof) :
    (verifyWithL y shape F vk c front payload).bind (fun r => .ret r.isSome) =
      verifyWithFastL y shape F vk c front payload := by
  unfold verifyWithL verifyWithFastL
  split
  · rename_i hsize
    dsimp only
    split
    · simp only [OProg.bind]
      congr 1; funext a₀
      congr 1; funext st
      refine walk_stepEqL y front shape.levs shape.sched (finishL y front F) (finishFastL y F) ?_ _ _ ?_
      · intro s sf hm
        unfold finishL finishFastL
        rw [hm.sizes, hm.off]
        split
        · rfl
        · rename_i hok
          have hsz : s.openings.toList.map ByteArray.size = y.opens := by
            rw [hm.sizes]
            exact Classical.byContradiction fun h => hok (Or.inl h)
          have hr : RestoredAt y front (weaveAt y front s.openings) s.openings.toList :=
            ⟨hsize, hsz, by rw [Array.toArray_toList]⟩
          have hsb := entryMatch_sameBytesL hy hhdr hr hm.viewPre hm.acc
          have hfeq := hExt _ _ _ _ hsb
          dsimp only [OProg.bind]
          rw [hfeq]
          cases F sf.view sf.fastAcc <;> rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨Nat.le_refl _, ByteArray.extract_zero_size⟩, List.Forall₂.nil⟩
    · rfl
  · rfl

/-- **The compact branch at a layout** (`verifyCompactFast_eq`, `verifyCompact_replays`, `verifyWith_restored` at
`y`): a proof the fast compact decoder at `y` accepts on a log, for a value-extensional decision and a header within
`y`'s first region, has an expanded front (`expandFrontWL y`), a raw proof and openings restored at `y`, and `VS6`
accepts the raw proof on the same log. -/
theorem verifyCompactFastL_restored {y : Layout} (hy : y.rawOk = true) {shape : VShape}
    (hhdr : hdrLen shape ≤ y.weave.1) {F : ByteArray → List NV → Bool} (hExt : ValExt (hdrLen shape) F)
    {vk c : Digest} {π : Proof} {L : Log} (pass : (verifyCompactFastL y shape F vk c π).runLog L = some true) :
    ∃ front raw opened, expandFrontWL y (Inplace30.restoreHead π) = some front ∧ RestoredAt y front raw opened ∧
      (VS6 shape F vk c raw).runLog L = some true := by
  unfold verifyCompactFastL at pass
  cases hx : expandFrontWL y (Inplace30.restoreHead π) with
  | none => rw [hx] at pass; simp [OProg.runLog] at pass
  | some front =>
    rw [hx] at pass
    dsimp only at pass
    split at pass
    · rw [← verifyWithFastL_eq hy shape hhdr F hExt, RecursionFast.Multiproof.runLog_bind,
        Option.bind_eq_some_iff] at pass
      obtain ⟨result, success, ok⟩ := pass
      cases result with
      | none => simp [OProg.runLog] at ok
      | some decoded =>
        obtain ⟨raw, opened⟩ := decoded
        exact ⟨front, raw, opened, rfl, verifyWithL_restored success,
          verifyWithL_replays hy shape F hhdr vk c front _ L raw opened success⟩
    · simp [OProg.runLog] at pass

end Multiproof.SmallCaps


/-!
# `expanded_accepts` at H(0) (Δ6 R-C)

* **`F6H_valExt`** (← `F6_valExt`): `F6H` reads the proof only at the header and the transcript's offsets.
* **`fallback_replaysL`** (← `fallback_replays`): the fallback at a layout whose trace order `toRawItemL y` reaches
  every index replays the raw prefix on the log.
* **`runSmallCapsFastL_raw`** (← `runSmallCaps_log`): a proof `runSmallCapsFastL y` accepts on a log has a raw proof
  (`RawOfAt y`) that `VS6` accepts on the same log, at a layout with `rawOk`, a header within its first region, a
  surjective trace order and a value-extensional decision.
* **`F6H_whirAt`**: at `P17H` (which has `P17`'s opening constants) the certificate's opening `whirAt Whir.whirP` and
  V's `V.whirV` give the same decision.
* **`expanded_acceptsH_proof : Stmt.expanded_acceptsH`**: with `fastVerifierH_on_proof`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6 Lvm6.V Multiproof.Plan
open LeanVM.Protocol.Compile (VerifierProgram)

/-! ## `F6H` is value-extensional -/

private theorem map_slice_eqH {α : Type} (g : List UInt8 → α) {π₁ π₂ : ByteArray} {lb : Nat} :
    ∀ {os₁ os₂ : List Nat},
      List.Forall₂ (fun o₁ o₂ => π₁.extract o₁ (o₁ + lb) = π₂.extract o₂ (o₂ + lb)) os₁ os₂ →
      os₁.map (fun o => g (((Lvm.Replay.bl π₁).drop o).take lb)) =
      os₂.map (fun o => g (((Lvm.Replay.bl π₂).drop o).take lb))
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ho hr => by
    have hb := congrArg Lvm.Replay.bl ho
    rw [Lvm.Replay.bl_extract, Lvm.Replay.bl_extract, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hb
    rw [List.map_cons, List.map_cons, hb, map_slice_eqH g hr]

private theorem forall₂_map_eqH {α β γ : Type} {R : α → β → Prop} {f₁ : α → γ} {f₂ : β → γ}
    (hR : ∀ a b, R a b → f₁ a = f₂ b) :
    ∀ {l₁ l₂}, List.Forall₂ R l₁ l₂ → l₁.map f₁ = l₂.map f₂
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => congrArg₂ List.cons (hR _ _ h) (forall₂_map_eqH hR hr)

private theorem nv_val_eqH {π₁ π₂ : ByteArray} {e₁ e₂ : NV}
    (h : match e₁, e₂ with
      | .rd o₁ w₁, .rd o₂ w₂ => w₁ = w₂ ∧ π₁.extract o₁ (o₁ + w₁) = π₂.extract o₂ (o₂ + w₂)
      | .draw a₁, .draw a₂ => a₁ = a₂
      | .cap ht₁ w₁, .cap ht₂ w₂ => ht₁ = ht₂ ∧ w₁ = w₂
      | .rows i₁ ps₁ wd₁ oc₁ lb₁ os₁, .rows i₂ ps₂ wd₂ oc₂ lb₂ os₂ =>
        i₁ = i₂ ∧ ps₁ = ps₂ ∧ wd₁ = wd₂ ∧ oc₁ = oc₂ ∧ lb₁ = lb₂ ∧
        List.Forall₂ (fun o₁ o₂ => π₁.extract o₁ (o₁ + lb₁) = π₂.extract o₂ (o₂ + lb₂)) os₁ os₂
      | _, _ => False) :
    NV.val π₁ e₁ = NV.val π₂ e₂ := by
  cases e₁ <;> cases e₂ <;> try exact False.elim h
  · obtain ⟨rfl, hex⟩ := h
    have hb := congrArg Lvm.Replay.bl hex
    rw [Lvm.Replay.bl_extract, Lvm.Replay.bl_extract, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hb
    change Val.e _ = Val.e _
    rw [hb]
  · subst h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, hos⟩ := h
    exact congrArg (Val.rows _ _) (map_slice_eqH (Lvm.FS.padRowOf Lvm.FS.kOfBytes _ _) hos)

/-- **`F6H` is value-extensional** (`F6_valExt` at H(0)): it reads the proof only at the header and at the
transcript's offsets. -/
theorem F6H_valExt (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) (vk : Digest) :
    ValExt (hdrLen (toVH sh)) (F6H typed ring whir sh vk) := by
  intro π₁ π₂ acc₁ acc₂ ⟨hhdr, hacc⟩
  have h1 : (Lvm.Replay.bl π₁).take (hdrLen (toVH sh)) = (Lvm.Replay.bl π₂).take (hdrLen (toVH sh)) := by
    have := congrArg Lvm.Replay.bl hhdr
    simpa [Lvm.Replay.bl_extract] using this
  have h2 : acc₁.map (NV.val π₁) = acc₂.map (NV.val π₂) :=
    forall₂_map_eqH (fun _ _ he => nv_val_eqH he) hacc
  exact congrArg₂ (fun x y => V.replay (prog6H typed ring whir sh vk x) y.reverse) h1 h2

/-! ## The fallback at a layout -/

/-- `agrees_canonical` at `y`: a log agreeing with the physical order of a trace of `y.qS` entries agrees with the
trace, when every index is some index's raw item. -/
theorem agrees_canonicalL (y : Layout) (hsurj : ∀ i < y.qS, ∃ j < y.qS, toRawItemL y j = i) {L : Log}
    {tr : Trace} (length : tr.length = y.qS) (matching : agrees L (physicalOrderL y tr)) : agrees L tr := by
  intro e he
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp he
  have bound : i < y.qS := by rwa [length] at hi
  obtain ⟨j, hj, hji⟩ := hsurj i bound
  have inOrder : j < (physicalOrderL y tr).length := by simp [physicalOrderL, hj]
  have eq' : (physicalOrderL y tr)[j] = e := by
    rw [← List.getD_eq_getElem _ default inOrder, physicalOrderL, toCanonical_at _ _ _ hj, hji,
      List.getD_eq_getElem _ default hi]
    exact eq
  exact matching _ (eq' ▸ List.getElem_mem inOrder)

/-- **`fallback_replays` at `y`** (log direction): a proof the fallback at `y` accepts on a log has its raw prefix
accepted by `VS6` on the same log. -/
theorem fallback_replaysL (y : Layout) (hsurj : ∀ i < y.qS, ∃ j < y.qS, toRawItemL y j = i) (shape : VShape)
    (decision : ByteArray → List NV → Bool) (vk c : Digest) (proof : Proof) (L : Log)
    (h : (fallbackVerifierL y shape decision vk c proof).runLog L = some true) :
    (VS6 shape decision vk c (proof.extract 0 y.rawBytes)).runLog L = some true := by
  unfold fallbackVerifierL at h
  split at h
  · dsimp only at h
    split at h
    · rename_i t eq
      obtain ⟨valid, count⟩ := predict_seq _ eq
      have length : t.length = y.qS := by simpa [fallbackAnswerTapeL] using count
      exact runLog_of_matching_seq _ valid (agrees_canonicalL y hsurj length (compareAnswers_agrees h))
    · simp [OProg.runLog] at h
  · simp [OProg.runLog] at h

/-! ## The decoder at a layout -/

/-- **`runSmallCaps_log` at `y`**: a proof the decoder at `y` accepts on a log has a raw proof at `y` (`RawOfAt`)
that `VS6` accepts on the same log; at a layout with `rawOk`, a header within its first region, a trace order
reaching every index, and a value-extensional decision. -/
theorem runSmallCapsFastL_raw {y : Layout} (hy : y.rawOk = true)
    (hsurj : ∀ i < y.qS, ∃ j < y.qS, toRawItemL y j = i) {shape : VShape} (hhdr : hdrLen shape ≤ y.weave.1)
    {f : ByteArray → List NV → Bool} (hExt : ValExt (hdrLen shape) f) {vk c : Digest} {π : Proof} {L : Log}
    (pass : (runSmallCapsFastL y shape f vk c π).runLog L = some true) :
    ∃ raw, RawOfAt y π raw ∧ (VS6 shape f vk c raw).runLog L = some true := by
  unfold runSmallCapsFastL at pass
  split at pass
  · rename_i size
    obtain ⟨front, raw, opened, hx, hr, hv⟩ := verifyCompactFastL_restored hy hhdr hExt pass
    exact ⟨raw, .compact size hx hr, hv⟩
  · have size : π.size = y.fallbackBytes := by
      by_contra no
      simp [fallbackVerifierL, no, OProg.runLog] at pass
    exact ⟨_, .fallback size, fallback_replaysL y hsurj _ _ _ _ _ _ pass⟩

/-! ## H(0) -/

/-- The H(0) header lies within the H(0) layout's first region. -/
theorem hdrLen_H : hdrLen (toVH P17H) ≤ layoutH.weave.1 := by decide +kernel

/-- The H(0) trace order reaches every index (`orders_atH`). -/
theorem toRawItemL_H_surj : ∀ i < layoutH.qS, ∃ j < layoutH.qS, toRawItemL layoutH j = i :=
  fun _ hi => ⟨_, (orders_atH hi).1, (orders_atH hi).2.2.2⟩

/-- **The compact branch at H(0)**: `verifyCompactFastL_restored` at `layoutH` and `toVH P17H`. -/
theorem verifyCompactFastL_restoredH {f : ByteArray → List NV → Bool} (hExt : ValExt (hdrLen (toVH P17H)) f)
    {vk c : Digest} {π : Proof} {L : Log}
    (pass : (verifyCompactFastL layoutH (toVH P17H) f vk c π).runLog L = some true) :
    ∃ front raw opened, expandFrontWL layoutH (Inplace30.restoreHead π) = some front ∧ RestoredAt layoutH front raw opened ∧
      (VS6 (toVH P17H) f vk c raw).runLog L = some true :=
  verifyCompactFastL_restored rawOk_H hdrLen_H hExt pass

/-- `P17H` has `P17`'s opening constants. -/
theorem openKey_P17H : openKey P17H = true := by decide +kernel

/-- **At `P17H` the certificate's opening is V's**: `F6H` with `whirAt Whir.whirP` is `F6H` with `V.whirV`. -/
theorem F6H_whirAt (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6) :
    F6H typed ring (whirAt Whir.whirP) P17H = F6H typed ring V.whirV P17H := by
  have hw : whirAt Whir.whirP P17H = V.whirV P17H := funext fun _ => if_pos openKey_P17H
  funext vk π acc
  simp only [F6H, prog6H, prog6, rest6, batchJ, phases6H, hw]

/-- **R-C, `Stmt.expanded_acceptsH` holds** (`expanded_accepts` at H(0)). -/
theorem expanded_acceptsH_proof : Stmt.expanded_acceptsH := by
  unfold Stmt.expanded_acceptsH Stmt.expanded_acceptsAt
  intro guard vk c π L pass
  rw [fastVerifierH_on_proof guard] at pass
  unfold layeredVSH at pass
  obtain ⟨raw, hraw, hv⟩ := runSmallCapsFastL_raw rawOk_H toRawItemL_H_surj hdrLen_H
    (F6H_valExt _ _ _ _ _) pass
  refine ⟨raw, hraw, ?_⟩
  change (V.VS6 (toVH P17H) (F6H _ ringPhase6 (whirAt Whir.whirP) P17H vk) vk c raw).runLog L = some true
  rw [F6H_whirAt]
  exact hv

end Multiproof.SmallCaps
