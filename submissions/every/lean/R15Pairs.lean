import R15Program
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000
namespace Lvm6.Node.R14
open LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QC Lvm6.QK

noncomputable def pairWeight (q : Ring.Claim) (a b k c d l : ℕ) : Ring.Claim :=
  (fun x ↦ q.1 (x.take k ++ bitsF (a / 2^k) (24-k)) * eqAtF (x.drop k) (b / 2^k) +
    q.1 (x.take l ++ bitsF (c / 2^l) (24-l)) * eqAtF (x.drop l) (d / 2^l), q.2)

/-- The deployed pair evaluates two restricted logical claims at the supplied
extension-field coordinates and weights them by the physical high bits. -/
theorem pair14_ok {Pre : Mem → Prop} {q : Ring.Claim} {G : List C2 → Cell → BM C2}
    (a b k c d l : ℕ) (hc : ClaimAt Pre q G) :
    ClaimAt Pre (pairWeight q a b k c d l) (pair14 G a b k c d l) := by
  intro C M hP x gate hg
  unfold pair14
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦
    hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one ho ↦
    hsA_bind (hc C M hP _ gate hg) fun r hr ↦ hsA_bind (hc C M hP _ gate hg) fun s hs ↦
    hsA_of_hs (hs_bind (hs_eqAtG hz (ev2_one' ho) _ _) fun u hu ↦
      hs_bind (hs_eqAtG hz (ev2_one' ho) _ _) fun v hv ↦
      hs_bind (hs2_mul r u z) fun t ht ↦ hs_mono (hs2_mul s v t) fun y hy ↦ ?_)
  simp only [pairWeight, hy, ht, ev2_of_zero hz, hr, hs, List.map_append, List.map_take,
    bitC_map (ev2_of_zero hz) (ev2_one' ho), hu, hv, List.map_drop, add_zero]
  rw [add_comm]

noncomputable def laneSum14 (lam p : List E2) (N t n : ℕ) (v : E2) : Ring.Claim :=
  ((fun pt ↦ ∑ l ∈ Finset.range N, eqAtF lam l * eqPt (p ++ bitsF (t+l) n) pt), v)

theorem lanePairs (Pre : Mem → Prop) (lc pc : List C2) (lam p : List E2) (vY vI vX : E2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lam ∧ pc.map (ev2 M) = p) :
    ClaimAt Pre (pairWeight (laneSum14 lam p 25 (15*32) 11 vY)
        (30*H14) (11*H14) 17 (31*H14) (13*H14) 17)
      (pair14 (laneSumG lc pc 25 (15*32) 5 11) (30*H14) (11*H14) 17 (31*H14) (13*H14) 17) ∧
    ClaimAt Pre (laneSum14 lam p 25 (6*64) 11 vI) (laneSumG lc pc 25 (6*64) 6 11) ∧
    ClaimAt Pre (pairWeight (laneSum14 lam (p.take 10) 17 (17*2^8) 14 vX)
        (34*H14) (15*H14+16384) 14 (34*H14+16384) (15*H14+32768) 10)
      (pair14 (laneSumG lc (pc.take 10) 17 (17*2^8) 8 14)
        (34*H14) (15*H14+16384) 14 (34*H14+16384) (15*H14+32768) 10) := by
  refine ⟨pair14_ok _ _ _ _ _ _ (laneClaim_ok _ _ _ _ _ _ _ (by decide) (by decide) h),
    laneClaim_ok _ _ _ _ _ _ _ (by decide) (by decide) h, pair14_ok _ _ _ _ _ _
      (laneClaim_ok _ _ _ _ _ _ _ (by decide) (by decide) ?_)⟩
  intro M hP
  exact ⟨(h M hP).1, by rw [List.map_take, (h M hP).2]⟩

theorem pairRelay (Pre : Mem → Prop) (rrc : List C2) (rr : List E2) (vR : E2)
    (h : ∀ M, Pre M → rrc.map (ev2 M) = rr) :
    ClaimAt Pre (pairWeight
      (Ty.recClaimG 18 recOff24 ((Mb.BClaimG.point ⟨18,0⟩ rr vR).onStack))
      (28*H14) (9*H14) 17 (29*H14) (15*H14) 11)
      (pair14 (relayClaimGG 18 recOff24 rrc) (28*H14) (9*H14) 17 (29*H14) (15*H14) 11) :=
  pair14_ok _ _ _ _ _ _ (relayClaim_okG _ _ _ _ _ _ h)

theorem deck_offsets :
    ([(30*H14,11*H14,17),(31*H14,13*H14,17),(34*H14,15*H14+16384,14),
      (34*H14+16384,15*H14+32768,10),(28*H14,9*H14,17),(29*H14,15*H14,11)]
      : List (ℕ × ℕ × ℕ)).all (fun e ↦ aligned14 e.1 e.2.2 && movedAt e.1 == e.2.1) = true ∧
    (List.range 25).all (fun l ↦ aligned14 (30*H14+8192*l) 13) = true := by
  decide +kernel

#print axioms pair14_ok
#print axioms lanePairs
#print axioms pairRelay
#print axioms deck_offsets
end Lvm6.Node.R14
