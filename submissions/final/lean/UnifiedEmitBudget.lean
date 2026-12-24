import SparsePack027
import Subfield32Budget

namespace Packed674.Unified.Emit
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Lvm.X Lvm6 Lvm6.X
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out
open Lvm6.Subfield32.Static
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

private theorem traced (ls : List Nat) (W : Nat → Word)
    (aligned : ∀ l ∈ ls, l % 8 = 0) :
    (readTrace6 ls W).map (fun e => e.1.size) = 7 :: ls := by
  have rest (u : Nat) :
      ((walk u ls).map (fun x => entAt W x.1 x.2)).map (fun e => e.1.size) = ls := by
    induction ls generalizing u with
    | nil => rfl
    | cons l ls ih =>
      have h := aligned l (by simp)
      rw [walk,List.map_cons,List.map_cons,ih (fun x hx => aligned x (by simp [hx])) _]
      simp only [entAt,bArr_size,wordsBytes_length,length_wsAt,List.cons.injEq,and_true]
      omega
  rw [readTrace6,List.map_cons,rest]
  simp [q0Ent,wordBytes_length]

theorem trace_sizes_of_words (W : Nat → Word) :
    (readTrace6 (blkLens spec.trBlks) W).map (fun e => e.1.size) = lengths := by
  have f := plan4OutFacts_of_ok geometry.2.2.2
  exact (traced _ W (fun l hl => (f.hLens8 l hl).1)).trans
    (f.hPlens.symm.trans (eq_of_beq geometry.1))

theorem trace_sizes (m : Mem) (tB sB : Nat) :
    (child m tB sB).tr.map (fun e => e.1.size) = lengths :=
  trace_sizes_of_words (fun i => rd m (tB+i))

theorem accepted_size (m : Mem) (tB sB : Nat) (h : Header)
    (read : parse (child m tB sB).π = some h)
    (sig : SigOk h.vk (traceDigest (child m tB sB).tr) (child m tB sB).σ = true)
    (run : (replay decision h).runSeq (child m tB sB).tr = some true) :
    (witWords (witness m tB sB)).length = 112559 := by
  rw [binding m tB sB h read]
  apply outer_size _ _ _ _ sig _ (trace_sizes m tB sB)
  have valid : validHeader h = true := by
    cases hv : validHeader h
    · simp [replay,hv] at run
      cases ht : (child m tB sB).tr <;> simp [ht,OProg.runSeq] at run
    · rfl
  simp only [validHeader,Bool.and_eq_true,decide_eq_true_eq] at valid
  generalize (child m tB sB).π = p at read ⊢
  unfold parse at read
  split_ifs at read with bad
  cases Option.some.inj read
  have sz := valid.1.1.1
  rw [output_checked.1]
  omega

/-- Contiguous scratch region for the tagged trace and signature. -/
def emit := nodeOut tB6 (tB6+34875)

theorem measured : sizeIR emit = 15432 ∧ cost emit 0 = 3497228 ∧
    outs emit 0 = 115407 ∧ wellFormed emit = true ∧ fixed emit = true := by decide +kernel

theorem bounded (t : Nat) : WF emit ∧ NoLoopT emit ∧ cost emit t = 3497228 ∧
    outs emit t ≤ outCap := by
  obtain ⟨_,hc,ho,w,f⟩ := measured
  have hf := (fixed_iff _).mp f
  have same (p : XIR) (h : NoLoopT p) : outs p t = outs p 0 := by
    induction p <;> simp_all only [NoLoopT,outs]
  refine ⟨(wellFormed_iff _).mp w,hf,(cost_fixed _ t hf).trans hc,?_⟩
  rw [same _ hf,ho]
  decide

end Packed674.Unified.Emit
