import FocusPot
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Finset Classical Lvm Lvm.FS Lvm.Bip.FocusTail
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Use the leftmost descendant as a representative for the path down to v. -/
def pathLabel (root : Pins) (P : Log) (v : Address) : ℕ :=
  let pos := v.index * 2^(26-v.tree-v.depth)
  ((keyAt P.dropLast v.tree pos (root P v.tree) v.depth).getD 0).val

/-- A node answer after a passing draw cannot match the label determined
by the canonical path at that draw. The load cutoff is discharged here. -/
theorem no_later {label : Label} {pin : Pins} {P D : Log} {q : ByteArray} {a : Digest}
    {v : Address} {k : ℕ} (hl : (P ++ (q,a)::D).length ≤ logCap)
    (safe : ¬failed label pin (P ++ (q,a)::D))
    (hq : relevant q) (hv : (project (q,a)).address = v)
    (ht : v.tree < 3) (hd : 0 < v.depth) (hh : v.depth ≤ 26-v.tree)
    (hj : v.index < 2^v.depth) (low : bits v.tree v.depth < 224)
    (draw : k ∈ draws v P) :
    (asWord (masked (bits v.tree v.depth) a)).val ≠ label (P.take (k+1)) v := by
  have hfb : ¬FullBad P := not_fullBad_of_append (fun h => safe (.inr (.inl h)))
  have hoff : ¬BadOff P := fun h => safe (.inl (badOff_mono h))
  have size : P.length < logCap := by simp only [List.length_append,List.length_cons] at hl; omega
  have height : ∀ t < 3, Bip.mchgTreeHt t = 26-t ∧ Focus.height t = 26-t := by
    intro t h
    interval_cases t <;> decide +kernel
  have cap := load_bound hfb hoff size ht hd (by rw [(height _ ht).1]; exact hh) hj
  have act : active v P q := ⟨hq,ht,hd,by rw [(height _ ht).2]; exact hh,low,cap⟩
  intro matchA
  apply safe
  refine .inr (.inr (.inr (.inl ⟨P,D,q,a,rfl,?_⟩)))
  unfold struck
  change (project (q,default)).address = v at hv
  rw [hv]
  refine ⟨act,mem_image.mpr ⟨k,draw,?_⟩⟩
  rw [mask_keep] at matchA
  exact matchA.symm
#print axioms no_later
end Lvm6.FocusWire.Frozen
