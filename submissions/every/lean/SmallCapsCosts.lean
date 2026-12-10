import SmallCapsTransportLog
import Lvm6FormatP17

set_option autoImplicit false
set_option maxRecDepth 40000

namespace Multiproof.SmallCaps

open RecursionFast Lvm6 Lvm6.V
open RecursionFast.Multiproof

def queryCosts : Prims Nat where
  skip := 0
  seq := (· + ·)
  rd := fun _ => 0
  draw := fun _ _ => 1
  cap := fun _ _ => 0
  reset := 0
  opn := fun _ => 2816

def within (step : Step) (extra : Nat) : Prop :=
  ∀ H b k, (∀ s : Driver, ((k s).queries H).length ≤ b) →
    ∀ s : Driver, ((step s k).queries H).length ≤ extra + b

theorem walk_within (packed : Proof) (levs : List Lev) (actions : List Lvm6.V.Item) :
    within ((primitives packed levs).walk levs actions) (queryCosts.walk levs actions) := by
  let P := primitives packed levs
  refine Schedule.walk P queryCosts levs within ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro H b k hk s
    simpa only [P, primitives, queryCosts, Nat.zero_add] using hk s
  · intro f g a c hf hg H b k hk s
    have ht := hf H (c + b) _ (hg H b k hk) s
    simpa only [P, primitives, queryCosts, Nat.add_assoc] using ht
  · intro width H b k hk s
    simp only [P, primitives, queryCosts, Nat.zero_add]
    split
    · simp [OProg.queries]
    · exact hk _
  · intro chk upd H b k hk s
    simp only [P, primitives, queryCosts]
    split
    · simp only [OProg.queries, List.length_cons]
      split
      · let d := H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf)
        let next : NS := {s.cursor with
          st := d
          buf := ByteArray.empty
          ps := upd s.cursor.ps (Lvm.answerBits d)
          acc := .draw d :: s.cursor.acc}
        have hn := hk {s with cursor := next}
        simpa only [Nat.add_comm 1 b] using Nat.add_le_add_right hn 1
      · simp [OProg.queries]
    · simp [OProg.queries]
  · intro ht wd H b k hk s
    simp only [P, primitives, queryCosts, Nat.zero_add]
    split
    · simp [OProg.queries]
    · exact hk _
  · intro H b k hk s
    simpa only [P, primitives, queryCosts, Nat.zero_add] using hk {s with cursor := {s.cursor with ps := []}}
  · intro i H b k hk s
    simp only [P, primitives, queryCosts]
    split
    · rename_i co ht wd frame hc hf
      split
      · simp [OProg.queries]
      · rename_i okay
        rw [OProg.queries_bind, List.length_append]
        have once := openCompressed_queries_le H (ht - capOfL levs ht wd)
          (if i = 0 then 24 else 0) (rowTailOf packed s.cursor.acc i).bytes
          (8 * min (occL levs ht wd) wd) (rowTailOf packed s.cursor.acc i).fill s.cursor.ps s.read
        have bounded : s.cursor.ps.length * (ht - capOfL levs ht wd + 1) ≤ 2816 := by
          have h₁ : s.cursor.ps.length ≤ 128 := by omega
          have h₂ : ht - capOfL levs ht wd + 1 ≤ 22 := by omega
          exact Nat.mul_le_mul h₁ h₂
        apply Nat.add_le_add (once.trans bounded)
        split
        · simp [OProg.queries]
        · split
          · split
            · simp [OProg.queries]
            · exact hk _
          · simp [OProg.queries]
    · simp [OProg.queries]

theorem compactFinish_cost (front : Proof) (f : ByteArray → List NV → Bool)
    (H : ByteArray → Digest) (s : Driver) :
    ((finish front f s).queries H).length ≤ 0 := by
  unfold finish
  split
  · rfl
  · rfl

theorem compactVerifier_cost (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((verifyCompact shape f vk c π).queries H).length ≤ queryCosts.walk shape.levs shape.sched+2 := by
  unfold verifyCompact
  split
  · simp [OProg.queries]
  · rename_i front _
    unfold verifyWith
    split
    · dsimp only
      split
      · simp only [OProg.queries, List.length_cons]
        exact Nat.add_le_add_right (by
          simpa only [Nat.add_zero] using walk_within front shape.levs shape.sched H 0
            (finish front f) (compactFinish_cost front f H) _) 2
      · simp [OProg.queries]
    · simp [OProg.queries]

theorem shape_limit : queryCosts.walk (toV P17).levs (toV P17).sched+2 ≤ 16384 := by
  decide +kernel

end Multiproof.SmallCaps
