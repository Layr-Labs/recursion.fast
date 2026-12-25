import SixCheckpointShape
import Lvm6KHead
import SixCheckpointJoin

section
-- SixCheckpointOpening
section
-- SixCheckpointHead
set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Multi-segment start mismatch table (`8 × 5 × 5` in a `2^9` cube) -/

section StartB

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)

/-- The expected lane at the end of one of the Boolean-indexed segments. -/
def expected (I : ℕ → ℕ → KeccakState) (inst output : List F) (m l : ℕ) : F :=
  if segIndexB m = 5 then output.getD l 0
  else stepMleK h inst (fun w ↦ laneWord (I (segIndexB m + 1) w) l)

def OpenTrueB (I : ℕ → ℕ → KeccakState) (inst segment rx ry output : List F) (committed : F) : Prop :=
  committed = ∑ m ∈ range 8, eqAtF segment m *
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * expected h I inst output m l

def startDeltaB (I : ℕ → ℕ → KeccakState) (inst output : List F) (u : ℕ) : F :=
  if (u / 8) % 8 < 5 ∧ u / 64 < 5 then
    stepMleK h inst (fun w ↦ laneWord (segStateB I (u % 8) 4 w) ((u / 8) % 8 + 5 * (u / 64))) +
      expected h I inst output (u % 8) ((u / 8) % 8 + 5 * (u / 64))
  else 0

/-- Boolean zeroes force the five actual links and the output of the sixth segment at the instance point. -/
theorem claims_of_zeroOnB (I : ℕ → ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDeltaB h I inst output) [] 9) :
    (∀ m < 5, ∀ l < 25, stepMleK h inst (fun w ↦ laneWord (segStateB I m 4 w) l) =
      stepMleK h inst (fun w ↦ laneWord (I (m + 1) w) l)) ∧
    (∀ l < 25, stepMleK h inst (fun w ↦ laneWord (segStateB I 5 4 w) l) = output.getD l 0) := by
  rw [zeroOnF_nil] at hz
  have lane (m l : ℕ) (hm : m < 6) (hl : l < 25) :
      stepMleK h inst (fun w ↦ laneWord (segStateB I m 4 w) l) = expected h I inst output m l := by
    have hh := hz (m + 8 * (l % 5 + 8 * (l / 5))) (by omega)
    rw [startDeltaB,
        show (m + 8 * (l % 5 + 8 * (l / 5))) % 8 = m by omega,
        show ((m + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8 = l % 5 by omega,
        show (m + 8 * (l % 5 + 8 * (l / 5))) / 64 = l / 5 by omega,
        show l % 5 + 5 * (l / 5) = l by omega, ite_eq_left (by omega)] at hh
    exact addF_eq_zero_iff.1 hh
  constructor
  · intro m hm l hl
    simpa [expected, segIndexB, show m < 6 by omega, show m ≠ 5 by omega] using lane m l (by omega) hl
  · intro l hl
    simpa [expected, segIndexB] using lane 5 l (by omega) hl

theorem zeroOn_of_firstB (I : ℕ → ℕ → KeccakState) {inst segment rx ry output : List F}
    (hi : inst.length = h) (hs : segment.length = 3) (hrx : rx.length = 3) (hry : ry.length = 3)
    (committed : F) (hopen : OpenTrueB h I inst segment rx ry output committed)
    (htrue : ClaimTrueB (statesOfB I 0) h (firstClaimB inst segment rx ry [] committed)) :
    ZeroOnF (startDeltaB h I inst output) (segment ++ rx ++ ry) 9 := by
  rw [zeroOnF_full _ (by simp [hs, hrx, hry])]
  rw [ClaimTrueB, firstClaimB_sum h I hi [] committed] at htrue
  change committed + ((eqKernelF segment).getD 5 0 + (eqKernelF segment).getD 7 0) * ([] : List F).getD 0 0 = _ at htrue
  simp only [List.getD_nil, mul_zero, add_zero] at htrue
  rw [OpenTrueB] at hopen
  have hsplit : ∑ w ∈ range (2 ^ 9), eqAtF (segment ++ rx ++ ry) w *
        startDeltaB h I inst output w =
      ∑ m ∈ range 8, eqAtF segment m *
        ∑ y ∈ range 8, eqAtF ry y *
          ∑ x ∈ range 8, eqAtF rx x *
            startDeltaB h I inst output (m + 8 * (x + 8 * y)) := by
    rw [show 2 ^ 9 = 8 * 64 from rfl, sum_range_mulK 8 64]
    have h64 : ∀ y ∈ range 8, ∑ v ∈ range 64,
        eqAtF (segment ++ rx ++ ry) (64 * y + v) * startDeltaB h I inst output (64 * y + v) =
        eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x * ∑ m ∈ range 8,
          eqAtF segment m * startDeltaB h I inst output (m + 8 * (x + 8 * y)) := by
      intro y hy
      have hy' := Finset.mem_range.1 hy
      rw [show (64 : ℕ) = 8 * 8 from rfl, sum_range_mulK 8 8, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.1 hm
      have hw : 64 * y + (8 * x + m) = m + 8 * (x + 8 * y) := by omega
      rw [hw, List.append_assoc, eqAtF_append, hs, eqAtF_mod segment, hs,
          show (2 : ℕ) ^ 3 = 8 from rfl,
          show (m + 8 * (x + 8 * y)) % 8 = m by omega,
          show (m + 8 * (x + 8 * y)) / 8 = x + 8 * y by omega,
          eqAtF_append, hrx, eqAtF_mod rx, hrx,
          show (2 : ℕ) ^ 3 = 8 from rfl,
          show (x + 8 * y) % 8 = x by omega, show (x + 8 * y) / 8 = y by omega]
      ring
    rw [Finset.sum_congr rfl h64]
    have hcomm1 : (∑ y ∈ range 8, eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x *
        ∑ m ∈ range 8, eqAtF segment m * startDeltaB h I inst output (m + 8 * (x + 8 * y))) =
        ∑ y ∈ range 8, ∑ x ∈ range 8, ∑ m ∈ range 8,
          eqAtF segment m * (eqAtF ry y * (eqAtF rx x * startDeltaB h I inst output (m + 8 * (x + 8 * y)))) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcomm1]
    trans (∑ y ∈ range 8, ∑ m ∈ range 8, ∑ x ∈ range 8,
        eqAtF segment m * (eqAtF ry y * (eqAtF rx x * startDeltaB h I inst output (m + 8 * (x + 8 * y)))))
    · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hxy : ∀ m < 8,
      ∑ y ∈ range 8, eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x *
        startDeltaB h I inst output (m + 8 * (x + 8 * y)) =
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) := by
    intro m hm
    rw [show (8 : ℕ) = 5 + 3 from rfl, Finset.sum_range_add]
    have hy0 : ∑ y ∈ range 3, eqAtF ry (5 + y) * ∑ x ∈ range (5 + 3), eqAtF rx x *
        startDeltaB h I inst output (m + 8 * (x + 8 * (5 + y))) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hx0 : ∑ x ∈ range (5 + 3), eqAtF rx x *
          startDeltaB h I inst output (m + 8 * (x + 8 * (5 + y))) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx' := Finset.mem_range.1 hx
          rw [startDeltaB, ite_eq_right (by omega), mul_zero]
      rw [hx0, mul_zero]
    rw [hy0, add_zero, show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    rw [Finset.sum_range_add]
    have hx0 : ∑ x ∈ range 3, eqAtF rx (5 + x) *
        startDeltaB h I inst output (m + 8 * (5 + x + 8 * y)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx' := Finset.mem_range.1 hx
        rw [startDeltaB, ite_eq_right (by omega), mul_zero]
    rw [hx0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [show (5 * y + x) % 5 = x by omega, show (5 * y + x) / 5 = y by omega]
    ring
  have splitLane (m : ℕ) (hm : m < 8) :
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) =
      (∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK h inst (fun w ↦ laneWord (segStateB I m 4 w) l)) +
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * expected h I inst output m l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl := Finset.mem_range.1 hl'
    rw [startDeltaB,
        show (m + 8 * (l % 5 + 8 * (l / 5))) % 8 = m by omega,
        show ((m + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8 = l % 5 by omega,
        show (m + 8 * (l % 5 + 8 * (l / 5))) / 64 = l / 5 by omega,
        show l % 5 + 5 * (l / 5) = l by omega, ite_eq_left (by omega), mul_add]
  rw [hsplit]
  simp_rw [Finset.sum_congr rfl (fun m (hm : m ∈ range 8) ↦
    congrArg (eqAtF segment m * ·) ((hxy m (Finset.mem_range.1 hm)).trans (splitLane m (Finset.mem_range.1 hm))))]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← htrue, ← hopen, CharTwo.add_self_eq_zero]

end StartB
end Lvm6.KBB.Six

end

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Finset

/-- Collect the two pairs of logical segments that read the same physical checkpoint. -/
theorem sum_padded {F : Type} [CommSemiring F] (w v : ℕ → F) :
    ∑ m ∈ range 8, w m * v (segIndexB m) =
      (∑ m ∈ range 4, w m * v m) + (w 4 + w 6) * v 4 + (w 5 + w 7) * v 5 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [segIndexB]
  ring

/-- The expected lane at a physical segment. The last segment reads the output of the permutation. -/
def checkpoint {F : Type} [Field F] [Algebra K F] (h : ℕ)
    (col : ℕ → K) (Y : ℕ → ℕ → K) (inst : List F) (s l : ℕ) : F :=
  if s = 5 then stepMleK h inst (Y l)
  else stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (s + 1) + l)))

def laneMix {F : Type} [Field F] [Algebra K F] (rx ry : List F) (lane : ℕ → F) : F :=
  ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * lane l

/-- Only the five middle states and the output appear in this opening. -/
def midSum {F : Type} [Field F] [Algebra K F] (h : ℕ)
    (col : ℕ → K) (Y : ℕ → ℕ → K) (inst segment rx ry : List F) : F :=
  let v := fun s ↦ laneMix rx ry (checkpoint h col Y inst s)
  let w := eqAtF segment
  (∑ m ∈ range 4, w m * v m) + (w 4 + w 6) * v 4 + (w 5 + w 7) * v 5

theorem openTrue_iff_midSum {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)
    (I : ℕ → ℕ → KeccakState) (col : ℕ → K) (Y : ℕ → ℕ → K)
    (inst segment rx ry output : List F) (committed : F)
    (hI : ∀ s < 5, ∀ x < 2 ^ h, ∀ l < 25,
      laneWord (I (s + 1) x) l = col (x + 2 ^ h * (25 * (s + 1) + l)))
    (hY : ∀ l < 25, output.getD l 0 = stepMleK h inst (Y l)) :
    OpenTrueB h I inst segment rx ry output committed ↔
      committed = midSum h col Y inst segment rx ry := by
  have lane (m l : ℕ) (hl : l < 25) :
      expected h I inst output m l = checkpoint h col Y inst (segIndexB m) l := by
    unfold expected checkpoint
    split
    · exact hY l hl
    · have hlt : segIndexB m < 5 := by have := segIndexB_lt m; omega
      exact Finset.sum_congr rfl fun x hx ↦ by beta_reduce; rw [hI _ hlt x (Finset.mem_range.mp hx) l hl]
  have lanes (m : ℕ) :
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * expected h I inst output m l =
        laneMix rx ry (checkpoint h col Y inst (segIndexB m)) :=
    Finset.sum_congr rfl fun l hl ↦ congrArg (_ * ·) (lane m l (Finset.mem_range.mp hl))
  unfold OpenTrueB midSum
  simp_rw [lanes]
  rw [sum_padded (eqAtF segment) (fun s ↦ laneMix rx ry (checkpoint h col Y inst s))]

/-- Instantiate both data obligations with the physical middle columns and the caller's output vector. -/
theorem openTrue_physical {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)
    (col : ℕ → K) (Y : ℕ → ℕ → K) (inst segment rx ry : List F) (committed : F) :
    OpenTrueB h (LeanVM.Protocol.KeccakGkr.inState h col) inst segment rx ry
      ((List.range 25).map (fun l ↦ stepMleK h inst (Y l))) committed ↔
      committed = midSum h col Y inst segment rx ry := by
  apply openTrue_iff_midSum
  · intro s _ x _ l hl
    exact LeanVM.Protocol.KeccakGkr.laneWord_inState h col (s + 1) x hl
  · intro l hl
    rw [List.getD_eq_getElem _ _ (by simp [hl])]
    simp

end Lvm6.KBB.Six

end

section
-- SixCheckpointLayers
set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

def layerShape (h : ℕ) (cl : KClaim E2) (wire : RideOut) (ao : AccOut) : Prop :=
  ClaimShapeB h cl ∧ wire.xpt.length = 21 ∧ wire.ry.length = 21 ∧
  ao.pt.length = 43 ∧ ao.hosts.length = 41 ∧ ao.zs.length = 7 ∧ ne01 ao.hosts

def riderClaims (rd : Rider β) (ar : E2 → AccRider β) (q : β) (wire : RideOut) (ao : AccOut) : Prop :=
  wire.wfin = rd.W q wire.γ wire.xpt wire.ry ∧
    ao.leafV = Tree.mle ((ar ao.lam).leaf q (ao.hosts.map some ++ [none, none]) ao.pt) 7 ao.zs

open Classical in
noncomputable def layersSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (phi : List E2 → E2) (SA SB : β → E2)
    (hlam : ∀ l, (ar l).lam = l) (hphi : ∀ l, (ar l).phi = phi)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (I : β → ℕ → ℕ → KeccakState) (h : ℕ) (hh : h + 3 = 16) (rx ry : List E2) (hry : ry.length = 3)
    (cl : KClaim E2) (hs : ClaimShapeB h cl) (hw : cl.weights = firstWeightsXYF rx ry)
    (yA yB : E2) (hb : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layers phi h rx ry cl yA yB)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 0) h cl ∧ ZeroOnF (rd.δ q) [] 21 ∧
        yA = SA q ∧ yB = SB q ∧ R q))
      (fun out hist ↦ layerShape h out.1 out.2.1 out.2.2 ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 4) h out.1 ∧
          riderClaims rd ar q out.2.1 out.2.2 ∧ R q) hist) εS 0 T := by
  simp only [layers, layers6MultiA, bind_assoc, pure_bind]
  refine ((layer0ASpec (T := 0) hst hcard R rd ar SA SB hstart (fun q ↦ statesOfB (I q) 1) h hh rx ry hry
      cl hs hw yA yB errG_c4).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, rest⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num : 0 < 4) h cl).mpr hc, rest⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun a ↦ ?_
  by_cases ha : ClaimShapeB h a.1 ∧ a.2.2.2.2.length = 9 ∧ ne01 cl.point ∧ ne01 ry
  swap
  · exact Spec.dead.mono (fun _ hd ↦ ha ⟨hd.1,hd.2.1,hd.2.2.1⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let old := cl.point ++ rhoPowF ++ ry
  let pt25 := a.1.point ++ a.2.2.2.2
  have hp := hs.1.trans hh
  have hp' := ha.1.1.trans hh
  have hold : old.length = 25 := by simp [old, hp, rhoPowF_length, hry]
  have h25 : pt25.length = 25 := by simp [pt25, hp', ha.2.1]
  let lam := a.2.2.2.1
  have stepOne := layerOneSpec (T := 0) hst hcard R rd (ar lam) (fun q ↦ statesOfB (I q) 2) h hh
      a.1 ha.1 old pt25 hold h25 a.2.1 a.2.2.1 errG_c1
  rw [hphi, hlam] at stepOne
  refine (stepOne.mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨hc, hz, hk, hr⟩ ↦ ⟨
      (claimTrueB_round (I q) (by norm_num : 1 < 4) h a.1).mpr hc, hz, by
        simpa only [old, pt25, List.map_append, List.append_assoc] using hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun b ↦ ?_
  by_cases hb1 : ne01 a.1.point ∧ ClaimShapeB h b.1 ∧ b.2.1.1.length = 21 ∧ b.2.1.2.2.length = 4 ∧
      b.2.2.2.2.2.1.length = 5 ∧ b.2.2.2.2.2.2.length = 43
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hb1 ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2.1⟩)
      (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let hosts := old ++ a.1.point
  let leaf := fun q ↦ (ar lam).leaf q (hosts.map some ++ [none, none]) b.2.2.2.2.2.2
  have hhosts : hosts.length = 41 := by simp [hosts, hold, hp']
  have hne : ne01 hosts := ne01_append.mpr ⟨ne01_append.mpr
    ⟨ne01_append.mpr ⟨ha.2.2.1, rhoPowF_ne01⟩, ha.2.2.2⟩, hb1.1⟩
  refine ((layerTwoSpec (T := 0) hst hcard R (fun q ↦ statesOfB (I q) 3) h b.1 hb1.2.1 rd b.2.1.2.1
      b.2.1.1 b.2.1.2.2 hb1.2.2.2.1 leaf b.2.2.2.2.2.1 hb1.2.2.2.2.1
      b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 errG_c4).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2.2.2 fun q ⟨hc, hk, hr⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num : 2 < 4) h b.1).mpr hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
  by_cases hc : ClaimShapeB h c.1 ∧ c.2.1.length = 9 ∧ c.2.2.2.2.2.2.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hc ⟨hd.1,hd.2.1,hd.2.2.2.1⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let y13 := b.2.1.2.2 ++ c.2.1
  have h13 : y13.length = 13 := by simp [y13, hb1.2.2.2.1, hc.2.1]
  refine ((layerThreeSpec (T := T) hst hcard R (fun q ↦ statesOfB (I q) 4) h c.1 hc.1 rd b.2.1.2.1 b.2.1.1
      y13 h13 leaf c.2.2.2.2.2.1 c.2.2.2.2.2.2 hc.2.2 c.2.2.1 (c.2.2.2.1 * b.2.2.2.1)
      c.2.2.2.2.1 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2 fun q ⟨htrue, hk, hr⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num : 3 < 4) h c.1).mpr htrue, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun fin ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦
    ⟨⟨hd.1, hb1.2.2.1, by change (y13 ++ fin.wirePoint).length = 21; simp [h13,hd.2.1],
       hb1.2.2.2.2.2,hhosts,hd.2.2.1,hne⟩,
      Doomed.mono hd.2.2.2 fun q ⟨htrue,hriders,hr⟩ ↦ ⟨htrue,hriders.1,hriders.2,hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Six

end

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

section EndB

variable (h : ℕ)

theorem states_input (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    statesOfB (inState h col) 4 m x j =
      (col (x + 2 ^ h * (25 * (segIndexB m) + j / 64))).toBitVec.getLsbD (j % 64) := by
  show sbit (inState h col (segIndexB m) x) j = _
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

/-- Slice `z` of slot `o` at the instance point `a` (unpacked, `2 ^ h` instances). -/
def sliceMleFB (col : ℕ → K) (a : List E2) (o z : ℕ) : E2 :=
  ∑ x ∈ range (2 ^ h), eqAtF a x * bitF ((col (x + 2 ^ h * o)).toBitVec.getLsbD z)

/-- The unpacked input claim on physical segment `m` and instance `x`. -/
def GinFB (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) : E2 :=
  ∑ j ∈ range 1600, claim.weights.getD j 0 *
    bitF ((col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))

theorem GinFB_eq (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) :
    GinFB h col claim m x = ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitF ((col (x + 2 ^ h * (25 * m + l))).toBitVec.getLsbD z) := by
  rw [GinFB, show 1600 = 25 * 64 from rfl, sum_range_mulK 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

/-- The last two physical segments each receive two independent logical weights. -/
def segmentWeight (p : List E2) (m : ℕ) : E2 :=
  if m < 4 then eqAtF p m else if m < 6 then eqAtF p m + eqAtF p (m + 2) else 0

def slotWtB (rseg w : List E2) (o z : ℕ) : E2 :=
  if o < 150 ∧ z < 64 then segmentWeight rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0

def SlotTrue6 (col : ℕ → K) (a rs w : List E2) (v : E2) : Prop :=
  ∑ z ∈ range 64, ∑ o ∈ range 150, slotWtB rs w o z * sliceMleFB h col a o z = v

theorem weighted_segments (p : List E2) (v : ℕ → E2) :
    ∑ m ∈ range 8, eqAtF p m * v (segIndexB m) = ∑ m ∈ range 6, segmentWeight p m * v m := by
  rw [sum_padded, show 6 = 4 + 2 by decide, Finset.sum_range_add]
  have hfour : ∑ m ∈ range 4, segmentWeight p m * v m = ∑ m ∈ range 4, eqAtF p m * v m :=
    Finset.sum_congr rfl fun m hm ↦ by simp [segmentWeight, Finset.mem_range.mp hm]
  rw [hfour]
  simp [Finset.sum_range_succ, segmentWeight, add_assoc]

theorem slotSum_eq (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim) :
    ∑ z ∈ range 64, ∑ o ∈ range 150, slotWtB (claim.point.drop h) claim.weights o z *
        sliceMleFB h col (claim.point.take h) o z =
      claimSumB (statesOfB (inState h col) 4) h claim.point claim.weights := by
  let v := fun m ↦ ∑ x ∈ range (2 ^ h), eqAtF (claim.point.take h) x * GinFB h col claim m x
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [claimSumB, show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h)]
  have logical : ∀ m ∈ range 8, ∑ x ∈ range (2 ^ h), eqAtF claim.point (2 ^ h * m + x) *
      ∑ j ∈ range 1600, claim.weights.getD j 0 * bitF (statesOfB (inState h col) 4
        ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF (claim.point.drop h) m * v (segIndexB m) := by
    intro m hm
    have hR : ∀ x ∈ range (2 ^ h),
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (statesOfB (inState h col) 4 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
        eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x * GinFB h col claim (segIndexB m) x) := by
      intro x hx
      have hx' := Finset.mem_range.1 hx
      have hd : (2 ^ h * m + x) / 2 ^ h = m := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
      have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
      conv_lhs => rw [← List.take_append_drop h claim.point]
      rw [eqAtF_append, ha, hd, eqAtF_mod (claim.point.take h), ha, hmod]
      have hGin : ∑ j ∈ range 1600, claim.weights.getD j 0 *
          bitF (statesOfB (inState h col) 4 m x j) = GinFB h col claim (segIndexB m) x :=
        Finset.sum_congr rfl fun j hj ↦ by rw [states_input h col m x (Finset.mem_range.1 hj)]
      rw [hGin]
      ring
    exact (Finset.sum_congr rfl hR).trans (Finset.mul_sum ..).symm
  rw [Finset.sum_congr rfl logical, weighted_segments, Finset.sum_comm, show 150 = 6 * 25 by decide,
    sum_range_mulK 6 25]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  symm
  simp only [v, GinFB_eq, sliceMleFB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hml := Finset.mem_range.mp hm
  have hll := Finset.mem_range.mp hl
  have hzl := Finset.mem_range.mp hz
  rw [slotWtB, ite_eq_left (show 25 * m + l < 150 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

end EndB
end Lvm6.KBB.Six
