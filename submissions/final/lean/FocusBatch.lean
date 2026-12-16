import FocusAnswers
namespace Lvm6.FocusWire.Frozen
open Lvm Lvm.FS Lvm.FS.Scheme Lvm6.CompactB Lvm.Bip.FocusTail
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm.E2V Lvm6 Lvm6.Params17BS
open RecursionFast (Log logCap)
open Weighted.Tree
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem snapshot_prefix {P D : Log} (len : (P ++ D).length ≤ logCap)
    (small : charge (P ++ D) < 1) : ∀ h, Whir.SnapOK h (snapshot P) := by
  intro h t ht wd W com
  refine le_trans (Finset.card_le_card ?_) (snapshot_ok len small h t ht wd W com)
  intro x hx
  obtain ⟨hr,hx⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hr,?_⟩
  unfold snapshot at *
  split
  · rename_i hlt
    rw [ite_eq_left hlt] at hx
    rw [history_append]
    generalize history D = xs
    induction xs with
    | nil => exact hx
    | cons e xs ih => exact affected_cons e ih
  · rename_i hge
    rwa [ite_eq_right hge] at hx

theorem cap_single {front : ByteArray} {co ht p : ℕ} {a b : RecursionFast.Digest}
    (hit : capHitFront front co ht 0 p a = true)
    (known : readField front co 32 = some (Lvm.digestBytes b)) : a = b := by
  unfold capHitFront at hit
  simp only [Nat.sub_zero,Nat.div_eq_of_lt (Nat.mod_lt p (by positivity : 0 < 2^ht)),
    Nat.mul_zero,Nat.add_zero,pow_zero,show 0 < 1 by decide,↓reduceIte,known,
    decide_eq_true_eq] at hit
  exact Vector.toArray_inj.mp (congrArg ByteArray.data hit.symm)

def decodedRows (S : Scheme) (ci : CapI) (out : List Prefix) :=
  out.map fun a => S.padRow ci a.row.data.toList

theorem compressed_answers (S : Scheme) (C : Log) (t : ℕ) (ci : CapI) (roots pin : Pins)
    (L : Log) (hl : L.length ≤ logCap) (safe : ¬failed (pathLabel roots) pin L)
    (ht : t < 3) (height : ci.ht = 26-t)
    (h : List Ev) (com : (commits h)[t]? =
      some (ci.ht,ci.wd,committedWord S C t ci (pin C t)))
    (σs : List Whir.Snap) (ps : List ℕ) (out : List Prefix)
    (front : ByteArray) (co omitted : ℕ) (restore : ℕ → ℕ → ByteArray → ByteArray)
    (r r' : Reader)
    (run : (openCompressed t (26-t) (26-t) 256 0 omitted restore ps r).runLog L =
      some (some (out,r')))
    (known : readField front co 32 = some (Lvm.digestBytes (pin C t)))
    (check : ∀ a ∈ out, a.position < 2^(26-t) ∧
      capHitFront front co (26-t) 0 a.position a.current = true)
    (trace : ∀ i (hi : i < ps.length), ∃ B D : Log,
      L = C ++ B ++ D ∧ σs[i / mchgDrawC t]? = some (snapshot (C ++ B)) ∧
      pin C t = roots (C ++ B ++ D.take 1) t ∧ Sample (C ++ B) D t ps[i]) :
    Whir.AnsOK h σs t ps (decodedRows S ci out) := by
  obtain ⟨pos,valid⟩ := openCompressed_runLog_ok _ _ _ _ _ _ _ _ _ _ _ _ run
  have size : out.length = ps.length := by simpa using congrArg List.length pos
  refine answers S C t ci roots pin L hl safe ht height h com σs ps _ (by simp [decodedRows,size]) ?_
  intro i hi
  obtain ⟨B,D,eq,snap,ann,s⟩ := trace i hi
  have io : i < out.length := by omega
  have mem := List.getElem_mem io
  obtain ⟨bound,hit⟩ := check _ mem
  have cap := cap_single hit known
  have idx : out[i].position = ps[i] := by
    have e := congrArg (fun l : List ℕ => l[i]?) pos
    simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem io] using e
  refine ⟨B,D,out[i],eq,snap,?_,cap,cap.trans ann,?_,valid _ mem,?_⟩
  · rw [← idx,height,Nat.mod_eq_of_lt bound]
  · rwa [idx]
  · simp [decodedRows,List.getD,List.getElem?_eq_getElem io]
#print axioms compressed_answers
#print axioms snapshot_prefix
end Lvm6.FocusWire.Frozen
