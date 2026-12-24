import SparsePack001

namespace Packed674.Unified.Emit
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.X Lvm6 Lvm6.X
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 100000

/-- After the initial six words come the header query length, the four
    words of chaining state and the tag. A and B occupy the next eight. -/
def nodeOut (tB sB : Nat) : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (outCpIR (tB+12) 8) (twice tB sB))

def witness (m : Mem) (tB sB : Nat) : Wit :=
  let j := child m tB sB
  .node (digW (wsAt (rd m) (tB+12) 4)) (digW (wsAt (rd m) (tB+16) 4)) j j

attribute [local irreducible] semXIR child twice RecursionFast.signedWords

theorem node_sem (I : Array Word) (s : St) (hs : Inv s.M) (tB sB : Nat)
    (ht : regs ≤ tB) (htw : tB + spec.totalWords < 2^40)
    (hb : regs ≤ sB) (hsw : sB + 597 < 2^64) :
    (semXIR I (nodeOut tB sB) s).o.toList = s.o.toList ++ witWords (witness s.M tB sB) := by
  let a := semXIR I (emit6IR (toWord 1)) s
  let b := semXIR I (outCpIR (tB+12) 8) a
  obtain ⟨o,f⟩ := emit6IR_sem I s hs (toWord 1)
  have f' : ∀ x, regs ≤ x → rd a.M x = rd s.M x := by
    intro x hx
    apply f
    simp only [regs] at hx
    unfold oW6
    omega
  have hi : Inv a.M := inv_sem _ (wf_emit6IR _) hs
  have small : 20 ≤ spec.totalWords := by decide
  obtain ⟨o',f2,hi'⟩ := outCpIR_sem I a hi (src := tB+12) (n := 8) (by omega) (by omega)
  have eq : child b.M tB sB = child s.M tB sB :=
    child_frame ht hb (fun x hx => (f2 x hx).trans (f' x hx))
  have headerWords : b.o.toList = s.o.toList ++ [toWord 1] ++ wsAt (rd s.M) (tB+12) 8 := by
    have e : wsAt (rd a.M) (tB+12) 8 = wsAt (rd s.M) (tB+12) 8 :=
      List.map_congr_left fun i _ => f' _ (by omega)
    change b.o.toList = a.o.toList ++ wsAt (rd a.M) (tB+12) 8 at o'
    change a.o.toList = s.o.toList ++ [toWord 1] at o
    exact o'.trans (congrArg₂ (fun u v : List Word => u ++ v) o e)
  rw [nodeOut,semXIR_seq,semXIR_seq]
  change (semXIR I (twice tB sB) b).o.toList = _
  have r := twice_sem I b hi' tB sB ht htw hb hsw
  rw [eq,headerWords,show 8 = 4+4 by decide,wsAt_add] at r
  have len (i : Nat) : (wsAt (rd s.M) i 4).length = 4 := by simp [wsAt]
  simp only [witness,witWords,packBytes_digW (len _),List.append_assoc,List.cons_append,
    List.nil_append] at r ⊢
  exact r

end Packed674.Unified.Emit
