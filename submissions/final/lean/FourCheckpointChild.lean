import FourCheckpointSponge
import SixCheckpointNode

set_option autoImplicit false

namespace Lvm6.KBB.Four
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6.SPB Lvm6.KsH Lvm6.PhB Lvm6.NodeB
open Lvm6.X Lvm6.XB Multiproof.SmallCaps Finset

theorem childMessage {t i l : ℕ} (ht : t<2) (hi : i<256) (hl : l<17) :
    childAddr (messageAddr t i l) = inputAddr t i l := by
  rw [childAddr,if_neg (by unfold messageAddr; omega),source_message ht hi hl]

theorem childResult {t i l : ℕ} (ht : t<2) (hi : i<256) (hl : l<17) :
    childAddr (messageAddr t i l+8*65536) = messageAddr t i l := by
  unfold childAddr messageAddr
  rw [if_pos (by omega)]
  omega

theorem childStream (q : Stack) {a : ℕ} (lo : 30*65536≤a) (hi : a<32*65536) :
    childStack q a = q a := by
  unfold childStack Function.comp childAddr messageSource
  rw [if_neg (by omega),if_neg (by omega)]

theorem childSponge (q : Stack) : Dup.dupS (childStack q) = logicalStack q := by
  funext a
  unfold Dup.dupS childStack logicalStack Function.comp childAddr
  apply congrArg q
  unfold messageSource Dup.dupAddr inputAddr freshRow
  split_ifs <;> omega

theorem childIO (q : Stack) (h : spongeGood q) : Six.ioGood (childStack q) := by
  unfold Six.ioGood
  rw [childSponge]
  exact h

private theorem slotHi (t : ℕ) : 30 ≤ streamSlotB t ∧ streamSlotB t ≤ 31 := by
  unfold streamSlotB
  split <;> decide

theorem childAccPoint (q : Stack) (t : ℕ) : accPtOf t (childStack q) = accPtOf t q := by
  unfold accPtOf
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  change j < 43 at hj'
  have := slotHi t
  unfold accCell stB
  rw [childStream _ (by omega) (by omega),childStream _ (by omega) (by omega)]

private theorem childSigned (q : Stack) {k : ℕ} (hlo : 30≤k) (hhi : k≤31) :
    childB (childStack q) k = childB q k := by
  have e (i : ℕ) (hi : i<65536) : stW (childStack q) (k*halfStrideB+i) = stW q (k*halfStrideB+i) := by
    unfold stW halfStrideB
    rw [childStream _ (by omega) (by omega)]
  have sig : sigOf (stW (childStack q)) (k*halfStrideB+31*2^11) =
      sigOf (stW q) (k*halfStrideB+31*2^11) := by
    refine sigOf_congr fun j hj => ?_
    simpa only [Nat.add_assoc] using e (31*2^11+j) (by omega)
  unfold childB storedLeft
  rw [sig,readTrace6_congr lensD (fun j hj => e _ (physicalWord_bounds (by decide)
      (by rw [lanesD] at hj; omega))),
    readTrace6_congr physicalLens (fun j hj => e j (by rw [physicalLens_size] at hj; omega))]

theorem childWitness (q : Stack) (x : Hdr) : witOfB x (childStack q) = witOfB x q := by
  unfold witOfB
  rw [childSigned q (k := 30) (by decide) (by decide),childSigned q (k := 31) (by decide) (by decide)]

theorem node {x : Hdr} {q : Stack} {yB : E2} (hB : V.staticOk6 V.base6 = true) (VSB : Lvm.T.SProg)
    (vk c : Digest) (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk) (hb : x.b = 1)
    (hsp : spongeGood q) (hty : Six.childRelation V.base6.Ti x yB (childStack q)) :
    Rel (Lvm.T.accV (Cert.VScU3 VSB) vk) c (witOfB x q) := by
  rw [← childWitness]
  exact Six.nodeIO hB VSB vk c hc hvk hb (childIO q hsp) hty

end Lvm6.KBB.Four
