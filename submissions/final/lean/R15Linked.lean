-- Both sides elaborated against the #229 definitions. No #140-only .olean is imported here.
import R15Audit
import R15Union
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Lvm6.H19.Linked
open RecursionFast Lvm Lvm.X Lvm6.X Lvm6.H19.Terminal Lvm6.CompactB.R15

def code := both Wide.decodeH
def machine := toProg XB.mem6B mpwX code

theorem actual_size : machine.body.size = 1023955 := both_size _ Wide.sizeH

theorem actual_headroom : machine.body.size ≤ progCap ∧ progCap - machine.body.size = 24621 := by
  rw [actual_size]; decide

theorem lens_eq : lens = Cert.lens24 := by
  rw [lens, lens24_blocks]
  rfl

theorem extracted {M : Mem} {q : Stack} (hQ : XB.HeapHoldsB M q) (t : ℕ) (ht : t < 2) :
    leftOf6 lens leafWidths (rd M) (colB6 + stream t) (colB6 + sig t) =
      Cert.signedChild24 (view page t q) := by
  rw [lens_eq, ← childB_view page t q, child]
  change leftOf6 Cert.lens24 Cert.leafLs24 _ _ _ = _
  refine leftOf6_congr (fun u hu => ?_) (fun j hj => ?_)
  · change u < 6 + lanesOf Cert.lens24 at hu
    have := hu.trans_le trace_bound
    rw [Nat.add_assoc, hQ _ (by unfold stream stride6; omega) (by unfold stream; omega)]
  · rw [Nat.add_assoc, hQ _ (by unfold sig stride6; omega) (by unfold sig; omega)]

theorem terminal_output (I : Array Word) (s : St) (hM : Inv s.M) (q : Stack) (hQ : XB.HeapHoldsB s.M q)
    (c' h : Digest) (hc : (List.range 4).map (fun j => I.getD (10+j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (6+i) 0 = (packBytes h.toList).getD i 0) :
    (semXIR I output s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h 131072)
      (Cert.signedChild24 (view page 0 q)) (Cert.signedChild24 (view page 1 q))) := by
  rw [(output_sem I s hM c' h hc hh).1, ← extracted hQ 0 (by decide), ← extracted hQ 1 (by decide)]
  rfl

#print axioms actual_size
#print axioms actual_headroom
#print axioms lens_eq
#print axioms extracted
#print axioms terminal_output
end Lvm6.H19.Linked
