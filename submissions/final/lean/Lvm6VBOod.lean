-- New for H6 (shape B, helper L1e): the OOD pair of a shape-B history. Shape B's §6.1 reads `M = 23` coordinates
-- (`G(18) D(22)`: 23 draws), so its OOD value sits at offset 26 after the commitment (P17's `claim0`, 24 draws,
-- reads it at offset 27). Imports only `Lvm6WhirIface`, so the seam module `Lvm6WOBOpen` can use it.
import Lvm6WhirIface

/-!
# The OOD pair at shape B

* `oodZB h` (the 23 draws after the commitment, its bind and the nonce), `oodYB h` (the read after them),
  **`claim0B h = (eqPt z₀, y₀)`**, **`HasOodB h`** (the 27 events of §6.1 are in), `HasOodB.append`,
  **`claim0B_append`**, `firstCommit_pre` (a commit-free prefix shifts the position).
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- The shape-B OOD point: the 23 draws after the commitment, its bind and the nonce. -/
def oodZB (h : List Ev) : List E2 := ((h.drop (firstCommit h + 3)).take 23).map evVal

/-- The shape-B OOD value: the read after the point. -/
def oodYB (h : List Ev) : E2 := (h[firstCommit h + 26]?.map evVal).getD 0

/-- **Claim 0 of a shape-B history**: `q̃(z₀) = y₀` on 23 variables. -/
def claim0B (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZB h) pt, oodYB h)

/-- The shape-B history holds its OOD answer (§6.1's 27 events). -/
def HasOodB (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 27 ≤ h.length

theorem HasOodB.append {h : List Ev} (hp : HasOodB h) (l : List Ev) : HasOodB (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1, by
    rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0B_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : claim0B (h ++ l) = claim0B h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim0B oodZB oodYB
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
