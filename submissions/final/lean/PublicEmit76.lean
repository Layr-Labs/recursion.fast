import Child76Stack
import UnifiedCertificate
namespace Packed674.Columns14.PublicTagged.Encode
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm.QLink Lvm.QSig Lvm.Wots
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
open Lvm6.Subfield32.Static
open Trial.Entry.Child76 (spec76 out_ok packetWitness)
open Trial.Replay (plan)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000
def child (m : Mem) (tB sB : Nat) : Signed :=
  let tr := readTrace6 (blkLens spec76.trBlks) (fun u => rd m (tB+u))
  ⟨reassemble4 plan tr, tr, sigOf (rd m) sB⟩
def twice (tB sB : Nat) : XIR :=
  .seq (child4OutIR spec76 tB sB) (child4OutIR spec76 tB sB)
theorem child_frame {m m' : Mem} {tB sB : Nat} (ht : regs ≤ tB) (hb : regs ≤ sB)
    (frame : ∀ x, regs ≤ x → rd m' x = rd m x) :
    child m' tB sB = child m tB sB := by
  have same : (fun u => rd m' (tB+u)) = (fun u => rd m (tB+u)) :=
    funext fun u => frame _ (by omega)
  unfold child
  rw [same]
  simp (disch := omega) only [sigOf,wsAt,frame]
private theorem duplicate (p : XIR) (v : Mem → Signed)
    (stable : ∀ {m m' : Mem}, (∀ x, regs ≤ x → rd m' x = rd m x) → v m' = v m)
    (run : ∀ (I : Array Word) (s : St), Inv s.M →
      (semXIR I p s).o.toList = s.o.toList ++ RecursionFast.signedWords (v s.M) ∧
      (∀ x, regs ≤ x → rd (semXIR I p s).M x = rd s.M x) ∧ Inv (semXIR I p s).M)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    (semXIR I (.seq p p) s).o.toList =
       s.o.toList ++ RecursionFast.signedWords (v s.M) ++ RecursionFast.signedWords (v s.M) := by
  obtain ⟨o,f,h⟩ := run I s hs
  rw [semXIR_seq,(run I _ h).1,o,stable f]
theorem twice_sem (I : Array Word) (s : St) (hs : Inv s.M) (tB sB : Nat)
    (ht : regs ≤ tB) (htw : tB + spec76.totalWords < 2^40)
    (hb : regs ≤ sB) (hsw : sB + 597 < 2^64) :
    (semXIR I (twice tB sB) s).o.toList =
      s.o.toList ++ RecursionFast.signedWords (child s.M tB sB) ++ RecursionFast.signedWords (child s.M tB sB) := by
  unfold twice
  refine duplicate (child4OutIR spec76 tB sB) (fun m => child m tB sB) ?_ ?_ I s hs
  · intro m m' f
    exact child_frame ht hb f
  · intro i z hz
    unfold child
    exact child4OutIR_sem i out_ok z hz ht htw hb hsw
def nodeOut (tB sB : Nat) : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (outCpIR (tB+12) 8) (twice tB sB))
def witness (m : Mem) (tB sB : Nat) : Wit :=
  let j := child m tB sB
  .node (digW (wsAt (rd m) (tB+12) 4)) (digW (wsAt (rd m) (tB+16) 4)) j j
attribute [local irreducible] semXIR child twice RecursionFast.signedWords
theorem node_sem (I : Array Word) (s : St) (hs : Inv s.M) (tB sB : Nat)
    (ht : regs ≤ tB) (htw : tB + spec76.totalWords < 2^40)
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
  have small : 20 ≤ spec76.totalWords := by decide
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
open Lvm.Replay Packed674.Unified
attribute [local semireducible] child
private theorem initial : ∃ rest, blkLens spec76.trBlks = 984 :: rest := by
  refine ⟨(blkLens spec76.trBlks).tail, ?_⟩
  exact of_decide_eq_true (by decide +kernel)
private theorem header (m : Mem) (tB sB : Nat) :
    ∃ rest, bl (child m tB sB).π =
      wordsBytes (wsAt (rd m) (tB+11) 119) ++ rest := by
  have hp := plan4OutFacts_of_ok out_ok
  have h1 : plan.getD 1 default = ⟨.fs 0 0,32+952⟩ := by decide +kernel
  let W := fun i => rd m (tB+i)
  obtain ⟨r,hr⟩ := bl_reassemble4_hdr (readTrace6 (blkLens spec76.trBlks) W)
    plan hp.hP2 hp.hP0 ⟨952,h1⟩
  refine ⟨r, hr.trans ?_⟩
  obtain ⟨rest,eq⟩ := initial
  rw [eq]
  change (wordsBytes (wsAt W 7 123)).drop (8*4) ++ r = _
  rw [Lvm.X.wordsBytes_drop,wsAt_drop]
  have same : wsAt W (7+4) (123-4) = wsAt (rd m) (tB+11) 119 := by
    unfold wsAt
    apply List.map_congr_left
    intro i _
    simp [W,Nat.add_assoc]
  rw [same]
private theorem at_word (π : Proof) (m : Mem) (base k : Nat) (r : List UInt8)
    (bytes : bl π = wordsBytes (wsAt (rd m) base 119) ++ r) (hk : k+4 ≤ 119) :
    readDigestAt π (8*k) = digW (wsAt (rd m) (base+k) 4) := by
  have eq : ((bl π).drop (8*k)).take (8*4) =
      (digW (wsAt (rd m) (base+k) 4)).toList := by
    rw [bytes, List.drop_append_of_le_length (by
      simp [wordsBytes_length,wsAt]; omega), Lvm.X.wordsBytes_drop,wsAt_drop,
      List.take_append_of_le_length (by simp [wordsBytes_length,wsAt]; omega),
      Lvm.X.wordsBytes_take,wsAt_take _ _ _ _ (by omega),digW_toList (by simp [wsAt])]
  apply Vector.ext
  intro i hi
  have e := congrArg (fun l : List UInt8 => l.getD i 0) eq
  rw [getD_take' _ (by omega),Lvm6.X.getD_drop'] at e
  simpa [readDigestAt,Lvm.Replay.bl,Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,hi] using e
theorem binding (m : Mem) (tB sB : Nat) :
    witness m tB sB = packetWitness (child m tB sB) := by
  obtain ⟨r,hr⟩ := header m tB sB
  have a := at_word _ _ _ 1 r hr (by decide)
  have b := at_word _ _ _ 5 r hr (by decide)
  simp only [Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] at a b
  unfold witness packetWitness
  rw [a,b]
def emit := nodeOut tB6 (tB6+34643)
theorem measured : sizeIR emit ≤ 20000 ∧ cost emit 0 ≤ 4000000 ∧
    outs emit 0 ≤ outCap ∧ wellFormed emit = true ∧ fixed emit = true := by decide +kernel
theorem bounded (t : Nat) : WF emit ∧ NoLoopT emit ∧ cost emit t ≤ 4000000 ∧
    outs emit t ≤ outCap := by
  obtain ⟨_,hc,ho,w,f⟩ := measured
  have hf := (fixed_iff _).mp f
  have same (p : XIR) (h : NoLoopT p) : outs p t = outs p 0 := by
    induction p <;> simp_all only [NoLoopT,outs]
  refine ⟨(wellFormed_iff _).mp w,hf,?_,?_⟩
  · rw [cost_fixed _ t hf]; exact hc
  · rw [same _ hf]; exact ho
end Packed674.Columns14.PublicTagged.Encode
