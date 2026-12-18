import SmallCapsPow
import Lvm6NodeSplitSim

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm6 Lvm6.Q
open Lvm6.Node.Split

/-- Equal local windows imply equal decoded entries even at different offsets. -/
theorem entryAt_of_window {first second : List UInt8} {a b size : Nat}
    (fit₁ : a + 40 + size ≤ first.length) (fit₂ : b + 40 + size ≤ second.length)
    (same : ∀ j < 40 + size, first.getD (a+j) 0 = second.getD (b+j) 0) :
    entryAt first a size = entryAt second b size := by
  unfold entryAt
  apply Prod.ext
  all_goals dsimp only
  · apply congrArg (fun l : List UInt8 => (⟨l.toArray⟩ : ByteArray))
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]
      omega
    · intro j h₁ h₂
      have hj : j < size := by simp only [List.length_take, List.length_drop] at h₁; omega
      rw [← List.getD_eq_getElem _ 0 h₁, ← List.getD_eq_getElem _ 0 h₂,
        getD_take_drop _ _ _ _ hj, getD_take_drop _ _ _ _ hj]
      simpa only [Nat.add_assoc] using same (8+j) (by omega)
  · apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn]
    simpa only [Nat.add_assoc] using same (8+size+j) (by omega)

theorem entryWords_eq {raw signed : List Word} {a b n off size : Nat}
    (fit : off + 40 + size ≤ 8*n)
    (rawFit : a+n ≤ raw.length) (signedFit : b+n ≤ signed.length)
    (same : ∀ j < n, raw.getD (a+j) 0 = signed.getD (b+j) 0) :
    entryAt (wordsBytes raw) (8*a+off) size = entryAt (wordsBytes signed) (8*b+off) size := by
  apply entryAt_of_window
  · rw [wordsBytes_length]
    omega
  · rw [wordsBytes_length]
    omega
  · intro j hj
    have hq : (off+j)/8 < n := by omega
    have hr : (off+j)%8 < 8 := Nat.mod_lt _ (by decide)
    have ha : a+(off+j)/8 < raw.length := by omega
    have hb : b+(off+j)/8 < signed.length := by omega
    rw [show 8*a+off+j = 8*(a+(off+j)/8)+(off+j)%8 by omega,
      show 8*b+off+j = 8*(b+(off+j)/8)+(off+j)%8 by omega,
      wordsBytes_getD ha hr, wordsBytes_getD hb hr, same _ hq]

/-- A row-major word view agrees with the signed trace at each mapped entry. -/
theorem canonicalEntries {raw physical : List Word}
    (agree : ∀ i < Lvm6.Plan2.planP2.length,
      entryAt (wordsBytes raw) (bOff6 Lvm6.Plan2.planP2 i) (Lvm6.Plan2.planP2.getD i default).len =
      entryAt (wordsBytes physical) (bOff6 signedPlan (toSigned i))
        (signedPlan.getD (toSigned i) default).len) :
    decode6 Lvm6.Plan2.planP2 raw = semanticTrace physical := by
  apply List.ext_getElem
  · simp [decode6_length, semanticTrace, Multiproof.Plan.toCanonical_length]
  · intro i hraw hsem
    have hi : i < Lvm6.Plan2.planP2.length := by simpa only [decode6_length] using hraw
    have hp : toSigned i < signedPlan.length := (signedSameEntry i hi).1
    have hphysical : toSigned i < (physicalTrace physical).length := by
      simpa only [physicalTrace, decode6_length] using hp
    rw [← List.getD_eq_getElem _ dflt hraw, decode6_getD _ _ hi, agree _ hi,
      ← decode6_getD _ _ hp, ← List.getD_eq_getElem _ default hsem]
    change (decode6 signedPlan physical).getD (toSigned i) dflt =
      (Multiproof.Plan.toCanonical Lvm6.Plan2.planP2.length toSigned (physicalTrace physical)).getD i default
    rw [Multiproof.Plan.toCanonical_at _ _ _ hi]
    change (physicalTrace physical).getD (toSigned i) dflt = _
    rw [List.getD_eq_getElem _ _ hphysical, List.getD_eq_getElem _ _ hphysical]

end Multiproof.SmallCaps
