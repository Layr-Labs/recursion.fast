-- Shape B samples both points jointly before either answer.
import Lvm6WhirIface
import Lvm6WhirPair
set_option autoImplicit false
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile

abbrev PinB := StackClaim6 × StackClaim6
def pinMA (c : PinB) : Prop := c.1.Multiaffine 23 ∧ c.2.Multiaffine 23
def pinHolds (c : PinB) (q : Stack) : Prop := c.1.Holds 23 q ∧ c.2.Holds 23 q

def pinClaims (z : List E2) (a b : E2) : PinB :=
  ((fun pt ↦ eqPt (List.ofFn (leftPt (k := 22) (gv z))) pt, a),
   (fun pt ↦ eqPt (List.ofFn (rightPt (k := 22) (gv z))) pt, b))

def oodZB (h : List Ev) : List E2 := ((h.drop (firstCommit h + 3)).take 46).map evVal
def oodYB (h : List Ev) (j : ℕ) : E2 := (h[firstCommit h + j]?.map evVal).getD 0
def claim0B (h : List Ev) : PinB := pinClaims (oodZB h) (oodYB h 49) (oodYB h 50)
def HasOodB (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 51 ≤ h.length

theorem HasOodB.append {h : List Ev} (hp : HasOodB h) (l : List Ev) : HasOodB (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1, by
    rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0B_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : claim0B (h ++ l) = claim0B h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim0B oodZB oodYB
  rw [hf, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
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
