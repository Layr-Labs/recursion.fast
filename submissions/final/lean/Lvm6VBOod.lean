-- New for H6 (shape B, helper L1e); L14: the two OOD pairs of a shape-B history. Shape B's §6.1 draws two
-- independent `M = 23`-coordinate points in one group (`G(0) D(45)`: 46 draws, `z₀` the first 23, `z₀'` the next 23),
-- then reads `y₀` and `y₀'`: after the commitment, the bind and the nonce, the points sit at offsets 3 and 26 and the
-- values at offsets 49 and 50. Imports only `Lvm6WhirIface`, so the seam module `Lvm6WOBOpen` can use it.
import Lvm6WhirIface

/-!
# The OOD pair at shape B

* `oodZB h` (the first 23 draws after the commitment, its bind and the nonce), `oodZB1 h` (the next 23),
  `oodYB h`, `oodYB1 h` (the two reads after them), **`claim0B h = (eqPt z₀, y₀)`**,
  **`claim1B h = (eqPt z₀', y₀')`**, **`HasOodB h`** (the 51 events of §6.1 are in), `HasOodB.append`,
  **`claim0B_append`**, **`claim1B_append`**, `firstCommit_pre` (a commit-free prefix shifts the position).
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- The first shape-B OOD point: the first 22 draws after the commitment and nonce (no `.B` separator). -/
def oodZB (h : List Ev) : List E2 := ((h.drop (firstCommit h + 2)).take 22).map evVal

/-- The second shape-B OOD point: the next 22 draws of the same group. -/
def oodZB1 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 24)).take 22).map evVal

/-- The first shape-B OOD value: the first read after the group. -/
def oodYB (h : List Ev) : E2 := (h[firstCommit h + 46]?.map evVal).getD 0

/-- The second shape-B OOD value: the second read after the group. -/
def oodYB1 (h : List Ev) : E2 := (h[firstCommit h + 47]?.map evVal).getD 0

/-- **Claim 0 of a shape-B history**: `q̃(z₀) = y₀` on 22 variables. -/
def claim0B (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZB h) pt, oodYB h)

/-- **Claim 1 of a shape-B history**: `q̃(z₀') = y₀'` on 22 variables. -/
def claim1B (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZB1 h) pt, oodYB1 h)

/-- The shape-B history holds its OOD answers (§6.1's 48 events: commit, nonce, 44 draws, 2 reads). -/
def HasOodB (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 48 ≤ h.length

theorem HasOodB.append {h : List Ev} (hp : HasOodB h) (l : List Ev) : HasOodB (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1, by
    rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0B_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : claim0B (h ++ l) = claim0B h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim0B oodZB oodYB
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem claim1B_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : claim1B (h ++ l) = claim1B h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim1B oodZB1 oodYB1
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-- A commit-free prefix shifts the first commitment. -/
theorem firstCommit_pre : ∀ {p : List Ev} (l : List Ev), commits p = [] →
    firstCommit (p ++ l) = p.length + firstCommit l
  | [], l, _ => by simp
  | Ev.commit _ _ _ :: _, _, hc => by simp [commits] at hc
  | Ev.read _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.sample _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.grind _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.query _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega

end Lvm6.Whir
